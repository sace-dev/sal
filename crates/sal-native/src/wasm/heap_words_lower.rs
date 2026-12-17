//! `SAL-MIR` lowering of `SAL-7` multi-word container ops onto the WebAssembly heap: a
//! mechanical translation of the shared [`sal_mir::lower_abi::words`] plan, exactly as
//! `jit/container_words.rs` (Cranelift) and `llvm/container_words.rs` do.
//!
//! A `MirExprKind::Runtime` container op with a [`WordsOpPlan`] calls the heap helper named after
//! its `*_words` target (`heap_words_common.rs`, `heap_words_pool.rs`, `heap_words_keyed.rs`
//! entrypoints): every operand is evaluated first (scalars into locals), staged values go through
//! zeroed 8-aligned `words * 8`-byte frame slots packed by the plan's [`PackPlan`], `ChildKind`
//! tables are zeroed frame slots holding the plan's static bytes or filled by its active-variant
//! [`KindWalk`] (a null `i32` without handles), and reads unpack their out slot per [`ReadPlan`].
//! Plain multi-word `List` elements keep the in-place layout of `heap_list_lower.rs`, so only
//! lists whose elements own child handles take this path.

use crate::wasm::WasmError;
use crate::wasm::encode::ValType;
use crate::wasm::layout::{is_mem, type_name};
use crate::wasm::lower::{MemLoc, WasmEmitter};
use crate::wasm::numeric::{WasmScalar, scalar_of, wasm_val_type};
use sal_mir::lower_abi::{ChildKindPlan, KindStep, KindWalk, PackPlan, PackStep, ReadPlan, StagePlan, Unpack, WordsArg, WordsNew, WordsOpPlan, WordsRet, words_op_plan};
use sal_mir::mir::container_layout::{SlotStorage, elem_slot_layout};
use sal_mir::mir::{MirExpr, MirType, ScalarRepr};

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

/// One evaluated call operand, pushed once every operand is ready.
enum Operand {
    Const(i64),
    Local(u32),
    Addr(MemLoc),
    Null,
}

// @sace-calls elem_slot_layout
/// `true` if `list_ty` is a `List<T>` whose `SAL-7` slots own child handles.
fn list_owns_children(mir: &sal_mir::mir::MirModule, list_ty: &MirType) -> bool {
    match list_ty {
        MirType::Container(family, args) if family == "List" => match args.as_slice() {
            [elem] => elem_slot_layout(mir, elem).is_ok_and(|l| matches!(l.storage, SlotStorage::InlineWords { has_handles: true, .. })),
            _ => false,
        },
        _ => false,
    }
}

impl WasmEmitter<'_> {
    // @sace-calls words_op_plan
    // @sace-calls list_owns_children
    /// The plan of `symbol(args) -> ty` when it lowers through a `*_words` helper: every
    /// multi-word `Map` / `Set` / `Queue` / `Pool` op, and `List` ops whose elements own children.
    pub fn words_plan(&self, symbol: &str, args: &[MirExpr], ty: &MirType) -> Option<WordsOpPlan> {
        let tys: Vec<&MirType> = args.iter().map(|a| &a.ty).collect();
        let plan = words_op_plan(self.mir, symbol, &tys, ty)?;
        let list_ty = args.first().map_or(ty, |a| &a.ty);
        (!symbol.starts_with("sal_rt_list_") || list_owns_children(self.mir, list_ty)).then_some(plan)
    }

    // @sace-calls words_plan
    // @sace-calls emit_words_call
    /// A `*_words` op with a scalar result; `Ok(None)` (nothing emitted) without a plan.
    pub fn emit_words_scalar(&mut self, symbol: &str, args: &[MirExpr], ty: &MirType) -> Result<Option<WasmScalar>, WasmError> {
        let Some(plan) = self.words_plan(symbol, args, ty) else { return Ok(None) };
        if is_mem(ty) {
            return self.fail(format!("multi-word `{symbol}` result `{}` has no destination", type_name(ty)));
        }
        self.emit_words_call(&plan, args, ty, None)
    }

    // @sace-calls words_plan
    // @sace-calls emit_words_call
    /// A `*_words` read whose aggregate result is unpacked into `dst`.
    pub fn emit_words_into(&mut self, symbol: &str, args: &[MirExpr], ty: &MirType, dst: &MemLoc) -> Result<(), WasmError> {
        let Some(plan) = self.words_plan(symbol, args, ty) else {
            return self.fail(format!("`{symbol}` does not produce a WASM aggregate `{}`", type_name(ty)));
        };
        self.emit_words_call(&plan, args, ty, Some(dst)).map(drop)
    }

    // @sace-calls rt_named_helper
    // @sace-calls lead
    // @sace-calls words_stage
    // @sace-calls words_slot
    // @sace-calls push_mem_addr
    // @sace-calls words_unpack
    /// Evaluates and stages every operand, calls the plan's helper, and returns its scalar
    /// result (`None` for an aggregate unpacked into `dst`).
    fn emit_words_call(&mut self, plan: &WordsOpPlan, args: &[MirExpr], ty: &MirType, dst: Option<&MemLoc>) -> Result<Option<WasmScalar>, WasmError> {
        let Some(helper) = super::rt_named_helper(&plan.target) else {
            return self.fail(format!("`{}` has no WebAssembly 1.0 heap helper", plan.target));
        };
        let mut ops: Vec<Operand> = plan.new.iter().flat_map(WordsNew::lead).map(Operand::Const).collect();
        for (a, step) in args.iter().zip(&plan.args) {
            match step {
                WordsArg::Word => {
                    let scalar = self.emit_scalar(a)?;
                    self.widen_word(scalar);
                    let l = self.fresh_local(I64);
                    self.code.local_set(l);
                    ops.push(Operand::Local(l));
                }
                WordsArg::Stage { plan: stage, pass_kinds } => {
                    let (buf, kinds) = self.words_stage(a, stage)?;
                    ops.push(Operand::Addr(buf));
                    if *pass_kinds {
                        ops.push(kinds.map_or(Operand::Null, Operand::Addr));
                    }
                }
            }
        }
        let read = match &plan.ret {
            WordsRet::Read(r) => Some(*r),
            WordsRet::Word => None,
        };
        let direct = dst.filter(|_| read.is_some_and(|r| r.unpack == Unpack::Aggregate { in_place: true }));
        let out = match (read, direct) {
            (_, Some(d)) => Some(d.clone()),
            (Some(r), None) => Some(self.words_slot(r.words.saturating_mul(8))?),
            (None, None) => None,
        };
        ops.extend(out.clone().map(Operand::Addr));
        for op in &ops {
            match op {
                Operand::Const(w) => self.code.i64_const(*w),
                Operand::Local(l) => self.code.local_get(*l),
                Operand::Addr(loc) => self.push_mem_addr(loc),
                Operand::Null => self.code.i32_const(0),
            }
        }
        self.code.call_internal(helper);
        match (read, out) {
            (Some(r), Some(out)) => {
                self.code.drop_();
                self.words_unpack(r, ty, &out, dst, direct.is_some())
            }
            _ => {
                let Some(scalar) = scalar_of(ty) else {
                    return self.fail(format!("`{}` result `{}` is not a scalar", plan.target, type_name(ty)));
                };
                self.narrow_word(scalar);
                Ok(Some(scalar))
            }
        }
    }

    // @sace-calls copy_bytes
    // @sace-calls push_loc_base
    // @sace-calls wasm_load_scalar
    /// Unpacks exactly `byte_size` bytes of the `read` out slot (into `dst` for an aggregate or
    /// a WebAssembly memory value such as `Int128`).
    fn words_unpack(&mut self, read: ReadPlan, ty: &MirType, out: &MemLoc, dst: Option<&MemLoc>, direct: bool) -> Result<Option<WasmScalar>, WasmError> {
        if matches!(read.unpack, Unpack::Aggregate { .. }) || is_mem(ty) {
            match dst {
                Some(d) if !direct => self.copy_bytes(out, d, read.byte_size),
                Some(_) => {}
                None => return self.fail(format!("aggregate `{}` read has no destination", type_name(ty))),
            }
            return Ok(None);
        }
        let Some(scalar) = scalar_of(ty) else {
            return self.fail(format!("multi-word read `{}` is not a scalar", type_name(ty)));
        };
        let off = self.push_loc_base(out, 0);
        if read.unpack == Unpack::Scalar {
            self.wasm_load_scalar(scalar, off);
        } else {
            self.code.load_val(I64, off);
            self.narrow_word(scalar);
        }
        Ok(Some(scalar))
    }

    // @sace-calls reserve_frame
    /// A fresh 8-aligned frame slot of `bytes` (at least 8) bytes.
    fn words_slot(&mut self, bytes: u32) -> Result<MemLoc, WasmError> {
        Ok(MemLoc::Frame(self.reserve_frame(bytes.max(8))?))
    }

    // @sace-calls agg_loc
    // @sace-calls words_slot
    // @sace-calls zero_bytes
    // @sace-calls words_pack
    // @sace-calls wasm_store_scalar
    // @sace-calls words_kinds
    /// Evaluates `value` and stages it per `plan` into a fresh zeroed slot: `(slot, kinds table)`.
    fn words_stage(&mut self, value: &MirExpr, plan: &StagePlan) -> Result<(MemLoc, Option<MemLoc>), WasmError> {
        let StagePlan::Inline { words, pack, kinds } = plan else {
            let scalar = self.emit_scalar(value)?;
            self.widen_word(scalar);
            let l = self.fresh_local(I64);
            self.code.local_set(l);
            let buf = self.words_slot(8)?;
            let off = self.push_loc_base(&buf, 0);
            self.code.local_get(l);
            self.code.store_val(I64, off);
            return Ok((buf, None));
        };
        // Evaluate first: the value may branch or trap before the slot is filled. A `SAL-MIR`
        // scalar that WebAssembly keeps in memory (`Int128` / `UInt128`) is copied like a record.
        let src = if pack.is_some() || is_mem(&value.ty) {
            Ok(self.agg_loc(value)?)
        } else {
            let scalar = self.emit_scalar(value)?;
            let l = self.fresh_local(wasm_val_type(scalar));
            self.code.local_set(l);
            Err((scalar, l))
        };
        let bytes = words.saturating_mul(8);
        let buf = self.words_slot(bytes)?;
        self.zero_bytes(&buf, bytes);
        match (pack, src) {
            (Some(p), Ok(loc)) => self.words_pack(p, &loc, &buf)?,
            (None, Ok(loc)) => self.copy_bytes(&loc, &buf, self.mir.size_of(&value.ty)),
            (_, Err((scalar, l))) => {
                let off = self.push_loc_base(&buf, 0);
                self.code.local_get(l);
                self.wasm_store_scalar(scalar, off);
            }
        }
        let table = match kinds {
            ChildKindPlan::None => None,
            plan => Some(self.words_kinds(plan, &buf, *words)?),
        };
        Ok((buf, table))
    }

    // @sace-calls words_slot
    // @sace-calls zero_bytes
    // @sace-calls push_loc_base
    // @sace-calls wasm_store_mem
    // @sace-calls words_fill_kinds
    /// The `ChildKind` byte table of the staged image at `img`: a zeroed frame slot holding the
    /// plan's static bytes, or filled by its active-variant walk.
    fn words_kinds(&mut self, plan: &ChildKindPlan, img: &MemLoc, words: u32) -> Result<MemLoc, WasmError> {
        let bytes = words.next_multiple_of(8);
        let table = self.words_slot(bytes)?;
        self.zero_bytes(&table, bytes);
        match plan {
            ChildKindPlan::Static(kinds) => {
                for (w, kind) in (0_u32..).zip(kinds.iter()).filter(|(_, k)| **k != 0) {
                    let off = self.push_loc_base(&table, w);
                    self.code.i64_const(i64::from(*kind));
                    self.code.wasm_store_mem(I64, 1, off);
                }
            }
            ChildKindPlan::Walk(walk) => self.words_fill_kinds(walk, img, &table)?,
            ChildKindPlan::None => {}
        }
        Ok(table)
    }

    // @sace-calls copy_bytes
    // @sace-calls words_pack_steps
    // @sace-calls words_array_loop
    // @sace-calls words_choice_tag
    /// Copies the value at `src` into the zeroed image at `dst` as `plan` says.
    fn words_pack(&mut self, plan: &PackPlan, src: &MemLoc, dst: &MemLoc) -> Result<(), WasmError> {
        match plan {
            PackPlan::Memcpy { bytes, .. } => self.copy_bytes(src, dst, *bytes),
            PackPlan::Fields(steps) => self.words_pack_steps(steps, src, dst)?,
            PackPlan::Array { len, stride, elem } => {
                self.words_array_loop(*len, (src, *stride), (dst, *stride), |l, s, d| l.words_pack(elem, s, d))?;
            }
            PackPlan::Choice { ty, tag, variants } => {
                let t = self.words_choice_tag(ty, src, Some((dst, *tag)));
                for (vtag, steps) in variants {
                    self.code.local_get(t);
                    self.code.i64_const(*vtag);
                    self.code.op(0x51); // i64.eq
                    self.code.if_void();
                    self.words_pack_steps(steps, src, dst)?;
                    self.code.end();
                }
            }
            PackPlan::Skip => {}
            PackPlan::Scalar(ty) => self.copy_bytes(src, dst, self.mir.size_of(ty)),
        }
        Ok(())
    }

    // @sace-calls words_pack
    /// Packs every field step at its offset of both images.
    fn words_pack_steps(&mut self, steps: &[PackStep], src: &MemLoc, dst: &MemLoc) -> Result<(), WasmError> {
        for f in steps {
            self.words_pack(&f.plan, &src.add_offset(f.offset), &dst.add_offset(f.offset))?;
        }
        Ok(())
    }

    // @sace-calls push_loc_base
    // @sace-calls wasm_tag_bytes
    /// Loads the tag of choice `ty` at `src` into a fresh `i64` local (and stores it into `dst`
    /// in `repr` width when given); returns the local.
    fn words_choice_tag(&mut self, ty: &MirType, src: &MemLoc, dst: Option<(&MemLoc, ScalarRepr)>) -> u32 {
        let t = self.fresh_local(I64);
        let width = self.wasm_tag_bytes(ty);
        let off = self.push_loc_base(src, 0);
        self.code.wasm_load_mem(I64, width, off);
        self.code.local_set(t);
        if let Some((dst, repr)) = dst {
            let off = self.push_loc_base(dst, 0);
            self.code.local_get(t);
            self.code.wasm_store_mem(I64, repr.bytes(), off);
        }
        t
    }

    // @sace-calls push_mem_addr
    /// Runs `body` over `len` element pairs: `a` / `b` advance by their strides from their bases.
    fn words_array_loop(
        &mut self,
        len: usize,
        (a, a_stride): (&MemLoc, u32),
        (b, b_stride): (&MemLoc, u32),
        mut body: impl FnMut(&mut Self, &MemLoc, &MemLoc) -> Result<(), WasmError>,
    ) -> Result<(), WasmError> {
        let (pa, pb, n) = (self.fresh_local(I32), self.fresh_local(I32), self.fresh_local(I32));
        self.push_mem_addr(a);
        self.code.local_set(pa);
        self.push_mem_addr(b);
        self.code.local_set(pb);
        self.code.i32_const(i32::try_from(len).unwrap_or(i32::MAX));
        self.code.local_set(n);
        self.code.block_void();
        self.code.loop_void();
        self.code.local_get(n);
        self.code.op(0x45);
        self.code.br_if(1);
        body(self, &MemLoc::PtrLocal { idx: pa, offset: 0 }, &MemLoc::PtrLocal { idx: pb, offset: 0 })?;
        for (l, delta) in [(pa, a_stride.cast_signed()), (pb, b_stride.cast_signed()), (n, -1)] {
            self.code.local_get(l);
            self.code.i32_const(delta);
            self.code.op(0x6A);
            self.code.local_set(l);
        }
        self.code.br(0);
        self.code.end();
        self.code.end();
        Ok(())
    }

    // @sace-calls push_loc_base
    // @sace-calls wasm_store_mem
    // @sace-calls words_kind_steps
    // @sace-calls words_array_loop
    // @sace-calls words_choice_tag
    /// Stores the `ChildKind` byte of every child handle `walk` reaches in the canonical image at
    /// `img` into the table at `kinds` (both positioned at the current word).
    fn words_fill_kinds(&mut self, walk: &KindWalk, img: &MemLoc, kinds: &MemLoc) -> Result<(), WasmError> {
        match walk {
            KindWalk::Leaf(kind) => {
                let off = self.push_loc_base(kinds, 0);
                self.code.i64_const(i64::from(*kind));
                self.code.wasm_store_mem(I64, 1, off);
            }
            KindWalk::Fields(steps) => self.words_kind_steps(steps, img, kinds)?,
            KindWalk::Array { len, stride, elem } => {
                self.words_array_loop(*len, (img, *stride), (kinds, *stride / 8), |l, i, k| l.words_fill_kinds(elem, i, k))?;
            }
            KindWalk::Choice { ty, variants } => {
                let t = self.words_choice_tag(ty, img, None);
                for (vtag, steps) in variants {
                    self.code.local_get(t);
                    self.code.i64_const(*vtag);
                    self.code.op(0x51);
                    self.code.if_void();
                    self.words_kind_steps(steps, img, kinds)?;
                    self.code.end();
                }
            }
            KindWalk::Skip => {}
        }
        Ok(())
    }

    // @sace-calls words_fill_kinds
    /// Walks every field step at its offset (word `offset / 8` past the current one).
    fn words_kind_steps(&mut self, steps: &[KindStep], img: &MemLoc, kinds: &MemLoc) -> Result<(), WasmError> {
        for f in steps {
            self.words_fill_kinds(&f.walk, &img.add_offset(f.offset), &kinds.add_offset(f.offset / 8))?;
        }
        Ok(())
    }
}
