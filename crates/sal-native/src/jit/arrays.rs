//! Fixed-size arrays and raw aggregate memory in Cranelift IR: inline element slots (stride
//! `size_of(elem)`), bounds-checked element addresses, array literals, `arraySet`, exact-size
//! copies and zero fills (8-byte words, then 4 / 2 / 1-byte tails), width-aware scalar and
//! choice-tag memory accesses, counted IR loops, and frame-scoped `Decimal128` survival.
//!
//! Indices are `Int64`, `Int32` (sign-extended) or `UInt32` (zero-extended) and widened to
//! `i64`; one unsigned `idx >= len` compare then traps (`TRAP_BOUNDS`) on both negative and
//! too-large indices, exactly like the LLVM backend. An `ArrayBounds` / `SliceBounds` site
//! certified by `--proofs` addresses the element with no index compare (a view's negative
//! length and list-backing guards stay: they defend against malformed foreign views).

use super::JitError;
use super::lower::FnLowerer;
use sal_mir::mir::{MirExpr, MirPlace, MirType, ScalarRepr, TRAP_BOUNDS};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Type, Value, types};
use cranelift_module::Module as ClifModule;

/// Largest copy / fill (in bytes) emitted as straight-line word moves.
const UNROLL_BYTES: u32 = 256;

/// Raw byte copies / fills never trap but assume no alignment: compact aggregates (and their
/// 8-byte chunks) may start at any byte offset.
const CLIF_RAW_FLAGS: MemFlagsData = MemFlagsData::new().with_notrap();

/// Integer Cranelift type of a `bytes`-wide (1 / 2 / 4 / 8) memory access.
const fn clif_int_type(bytes: u32) -> Type {
    match bytes {
        1 => types::I8,
        2 => types::I16,
        4 => types::I32,
        _ => types::I64,
    }
}

/// Array literals with more identical literal / local slots than this (`[v; N]` lowers to one)
/// fill through one counted loop instead of `N` inline stores (`[7; 4000]` stays a few dozen
/// instructions, as in the WASM and LLVM backends).
const CLIF_UNROLL_MAX: usize = 8;

// @sace-calls uniform_fill_slot
/// The one literal or local every slot of `elems` repeats, if the literal is long enough to loop.
fn clif_uniform_slot(elems: &[MirExpr]) -> Option<&MirExpr> {
    crate::plan::uniform_fill_slot(elems, CLIF_UNROLL_MAX + 1)
}

/// In-memory byte width of a scalar of type `ty` (one byte for a `Bool`).
pub(super) fn clif_mem_bytes(ty: &MirType) -> u32 {
    ty.mem_repr().map_or(8, ScalarRepr::bytes)
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// `for i in 0..n { body(i) }` over an `i64` counter `n`.
    pub fn for_each_index(&mut self, n: Value, mut body: impl FnMut(&mut Self, Value) -> Result<(), JitError>) -> Result<(), JitError> {
        let var = self.b.declare_var(types::I64);
        let zero = self.b.ins().iconst(types::I64, 0);
        self.b.def_var(var, zero);
        let (head, step, exit) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().jump(head, &[]);
        self.b.switch_to_block(head);
        let i = self.b.use_var(var);
        let more = self.b.ins().icmp(IntCC::SignedLessThan, i, n);
        self.b.ins().brif(more, step, &[], exit, &[]);
        self.b.switch_to_block(step);
        body(self, i)?;
        let next = self.b.ins().iadd_imm_s(i, 1);
        self.b.def_var(var, next);
        self.b.ins().jump(head, &[]);
        self.b.switch_to_block(exit);
        Ok(())
    }

    /// `base + i * stride`.
    pub fn index_addr(&mut self, base: Value, i: Value, stride: u32) -> Value {
        let off = self.b.ins().imul_imm_s(i, i64::from(stride));
        let off = if self.env.ptr_ty == types::I64 { off } else { self.b.ins().ireduce(self.env.ptr_ty, off) };
        self.b.ins().iadd(base, off)
    }

    // @sace-calls clif_int_type
    /// Copy (or, without `src`, zero) bytes `from..to` at `dst` as straight-line 8 / 4 / 2 /
    /// 1-byte moves, so no access reaches past `to`.
    fn clif_span(&mut self, src: Option<Value>, dst: Value, from: u32, to: u32) {
        let mut off = from;
        while off < to {
            let width = [8, 4, 2, 1].into_iter().find(|w| to - off >= *w).unwrap_or(1);
            let ty = clif_int_type(width);
            let at = i32::try_from(off).unwrap_or(i32::MAX);
            let v = match src {
                Some(s) => self.b.ins().load(ty, CLIF_RAW_FLAGS, s, at),
                None => self.b.ins().iconst(ty, 0),
            };
            self.b.ins().store(CLIF_RAW_FLAGS, v, dst, at);
            off += width;
        }
    }

    // @sace-calls index_addr
    // @sace-calls for_each_index
    // @sace-calls clif_span
    /// Copy (or, without `src`, zero) exactly `size` bytes at `dst`: an IR loop of 8-byte words
    /// for big values, then the remaining bytes straight-line.
    fn clif_bytes(&mut self, src: Option<Value>, dst: Value, size: u32) {
        let words = if size <= UNROLL_BYTES { 0 } else { size / 8 };
        if words > 0 {
            let n = self.b.ins().iconst(types::I64, i64::from(words));
            let _ = self.for_each_index(n, |l, i| {
                let d = l.index_addr(dst, i, 8);
                let w = match src {
                    Some(s) => {
                        let s = l.index_addr(s, i, 8);
                        l.b.ins().load(types::I64, CLIF_RAW_FLAGS, s, 0)
                    }
                    None => l.b.ins().iconst(types::I64, 0),
                };
                l.b.ins().store(CLIF_RAW_FLAGS, w, d, 0);
                Ok(())
            });
        }
        self.clif_span(src, dst, words * 8, size);
    }

    // @sace-calls clif_bytes
    /// Copy exactly `size` bytes from `src` to `dst`.
    pub fn copy_bytes(&mut self, src: Value, dst: Value, size: u32) {
        self.clif_bytes(Some(src), dst, size);
    }

    // @sace-calls clif_bytes
    /// Zero exactly `size` bytes at `dst`.
    pub fn zero_bytes(&mut self, dst: Value, size: u32) {
        self.clif_bytes(None, dst, size);
    }

    /// Load `bytes` (1 / 2 / 4 / 8) at `ptr + off` as a `val`, zero-extending a narrower access.
    pub fn clif_uload(&mut self, val: Type, bytes: u32, ptr: Value, off: i32) -> Value {
        let flags = MemFlagsData::trusted();
        match bytes {
            _ if bytes >= val.bytes() => self.b.ins().load(val, flags, ptr, off),
            1 => self.b.ins().uload8(val, flags, ptr, off),
            2 => self.b.ins().uload16(val, flags, ptr, off),
            _ => self.b.ins().uload32(flags, ptr, off),
        }
    }

    /// Store the low `bytes` (1 / 2 / 4 / 8) of `v` at `ptr + off`.
    pub fn clif_istore(&mut self, bytes: u32, v: Value, ptr: Value, off: i32) {
        let flags = MemFlagsData::trusted();
        match bytes {
            _ if bytes >= self.b.func.dfg.value_type(v).bytes() => self.b.ins().store(flags, v, ptr, off),
            1 => self.b.ins().istore8(flags, v, ptr, off),
            2 => self.b.ins().istore16(flags, v, ptr, off),
            _ => self.b.ins().istore32(flags, v, ptr, off),
        };
    }

    // @sace-calls clif_istore
    // @sace-calls clif_mem_bytes
    /// Store scalar `v` of type `ty` at `ptr` in its in-memory width (a `Bool` is one byte).
    pub fn clif_store_scalar(&mut self, ty: &MirType, v: Value, ptr: Value) {
        self.clif_istore(clif_mem_bytes(ty), v, ptr, 0);
    }

    /// Tag width in bytes of the choice type `ty` (8 for anything else).
    fn clif_tag_bytes(&self, ty: &MirType) -> u32 {
        match ty {
            MirType::Choice(n) => self.mir().choices.get(n).map_or(8, |c| c.tag_repr().bytes()),
            _ => 8,
        }
    }

    // @sace-calls clif_tag_bytes
    // @sace-calls clif_uload
    /// Load the tag of the choice of type `ty` at `addr`, zero-extended to `i64`.
    pub fn clif_load_tag(&mut self, ty: &MirType, addr: Value) -> Value {
        let bytes = self.clif_tag_bytes(ty);
        self.clif_uload(types::I64, bytes, addr, 0)
    }

    // @sace-calls clif_tag_bytes
    // @sace-calls clif_istore
    /// Store variant tag `tag` into the choice of type `ty` at `addr` in its tag width.
    pub fn clif_store_tag(&mut self, ty: &MirType, tag: i64, addr: Value) {
        let bytes = self.clif_tag_bytes(ty);
        let t = self.b.ins().iconst(types::I64, tag);
        self.clif_istore(bytes, t, addr, 0);
    }

    // @sace-calls load
    // @sace-calls clif_store_scalar
    /// Copy one value of type `ty` from address `src` to address `dst`.
    pub fn copy_slot_value(&mut self, ty: &MirType, src: Value, dst: Value) {
        if ty.is_aggregate() {
            self.copy_bytes(src, dst, self.mir().size_of(ty));
        } else {
            let v = self.load(ty, src);
            self.clif_store_scalar(ty, v, dst);
        }
    }

    // @sace-calls err
    // @sace-calls trap_if
    /// Bounds-checked (unless `proved`) address of element `index` (of type `index_ty`) in the
    /// array at `base`.
    pub fn checked_elem_ptr(&mut self, base: Value, arr_ty: &MirType, index: Value, index_ty: &MirType, proved: bool) -> Result<Value, JitError> {
        if let MirType::Slice(elem) = arr_ty {
            let idx = self.widen_i64(index, index_ty);
            let len = self.load_word(base, 8);
            let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, len, 0);
            let bad = if proved {
                neg
            } else {
                let oob = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, idx, len);
                self.b.ins().bor(neg, oob)
            };
            self.trap_if(bad, TRAP_BOUNDS);
            let ptr = self.view_base(base);
            return Ok(self.index_addr(ptr, idx, self.mir().size_of(elem)));
        }
        let MirType::Array(elem, len) = arr_ty else {
            return self.err(format!("element access on non-array {arr_ty:?}"));
        };
        let idx = self.widen_i64(index, index_ty);
        if !proved {
            let len = i64::try_from(*len).unwrap_or(i64::MAX);
            let oob = self.b.ins().icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, idx, len);
            self.trap_if(oob, TRAP_BOUNDS);
        }
        let stride = self.mir().size_of(elem);
        Ok(self.index_addr(base, idx, stride))
    }

    // @sace-calls scalar
    // @sace-calls checked_elem_ptr
    /// Address of `array[index]` (array first, then index, then the bounds check unless `proved`).
    pub fn array_elem_ptr(&mut self, array: &MirExpr, index: &MirExpr, proved: bool) -> Result<Value, JitError> {
        let base = self.agg_ptr(array)?;
        let i = self.scalar(index)?;
        self.checked_elem_ptr(base, &array.ty, i, &index.ty, proved)
    }

    // @sace-calls write_agg
    // @sace-calls at
    // @sace-calls place_addr
    // @sace-calls temp
    // @sace-calls checked_elem_ptr
    // @sace-calls clif_store_scalar
    // @sace-calls elem_scrub
    // @sace-calls clif_elem_store
    /// `arraySet(edit place, index, value)`: index, then value, then bounds check (unless
    /// `proved`) and store.
    pub fn lower_array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, proved: bool) -> Result<(), JitError> {
        let (MirType::Array(elem, _) | MirType::Slice(elem)) = &place.ty else {
            return self.err(format!("`arraySet` on non-array {:?}", place.ty));
        };
        let i = self.scalar(index)?;
        let scrub = sal_mir::mir::secret_scrub::elem_scrub(self.mir(), self.f, place);
        let staged = if elem.is_aggregate() {
            let tmp = self.temp(elem);
            if scrub.is_some() {
                self.zero_bytes(tmp, self.mir().size_of(elem));
            }
            self.write_agg(value, tmp)?;
            tmp
        } else {
            self.scalar(value)?
        };
        let (base, ty) = self.place_addr(place)?;
        let at = self.checked_elem_ptr(base, &ty, i, &index.ty, proved)?;
        if elem.is_aggregate() {
            self.clif_elem_store(scrub.as_ref(), at, staged, elem)?;
        } else {
            self.clif_store_scalar(elem, staged, at);
        }
        Ok(())
    }

    // @sace-calls clif_uniform_slot
    // @sace-calls for_each_index
    // @sace-calls index_addr
    // @sace-calls store_value
    /// Materialize `[e0, e1, ...]` (of type `arr_ty`) element by element into `dst`; a long
    /// `[v; N]` of one literal / local stores it from a counted loop (`v` has no side effects,
    /// so evaluating it per slot equals evaluating it once).
    pub fn write_array_lit(&mut self, elems: &[MirExpr], arr_ty: &MirType, dst: Value) -> Result<(), JitError> {
        let MirType::Array(elem, _) = arr_ty else {
            return self.err(format!("array literal typed as {arr_ty:?}"));
        };
        let stride = self.mir().size_of(elem);
        if let Some(value) = clif_uniform_slot(elems) {
            let n = self.b.ins().iconst(types::I64, i64::try_from(elems.len()).unwrap_or(i64::MAX));
            return self.for_each_index(n, |l, i| {
                let at = l.index_addr(dst, i, stride);
                l.store_value(elem, value, at)
            });
        }
        let mut offset = 0u32;
        for e in elems {
            let at = self.at(dst, offset);
            self.store_value(elem, e, at)?;
            offset = offset.saturating_add(stride);
        }
        Ok(())
    }

    // @sace-calls addr
    // @sace-calls rt
    // @sace-calls for_each_index
    // @sace-calls clif_load_tag
        // @sace-calls walk_decimal_slots
    // @sace-calls for_each_index
    // @sace-calls index_addr
    // @sace-calls clif_load_tag
    /// Mark every `Decimal128` handle stored at `addr` (a `ty` value) as surviving this frame.
    pub fn keep_frame_decimals(&mut self, addr: Value, ty: &MirType) -> Result<(), JitError> {
        use crate::plan::WalkStep;
        fn emit<M: ClifModule>(l: &mut FnLowerer<'_, '_, '_, M>, addr: Value, steps: &[WalkStep]) -> Result<(), JitError> {
            for step in steps {
                match step {
                    WalkStep::Slot { offset } => {
                        let at = l.at(addr, *offset);
                        let h = l.load_word(at, 0);
                        l.rt("sal_rt_dec_keep", &[h])?;
                    }
                    WalkStep::Choice { offset, tag_ty, arms } => {
                        let tag_at = l.at(addr, *offset);
                        let tag = l.clif_load_tag(tag_ty, tag_at);
                        for (vtag, body) in arms {
                            let hit = l.b.ins().icmp_imm_s(IntCC::Equal, tag, *vtag);
                            let (keep, next) = (l.b.create_block(), l.b.create_block());
                            l.b.ins().brif(hit, keep, &[], next, &[]);
                            l.b.switch_to_block(keep);
                            emit(l, addr, body)?;
                            l.b.ins().jump(next, &[]);
                            l.b.switch_to_block(next);
                        }
                    }
                    WalkStep::Array { offset, len, stride, elem } => {
                        let base = l.at(addr, *offset);
                        let n = l.b.ins().iconst(types::I64, i64::try_from(*len).unwrap_or(i64::MAX));
                        l.for_each_index(n, |l, i| {
                            let at = l.index_addr(base, i, *stride);
                            emit(l, at, elem)
                        })?;
                    }
                }
            }
            Ok(())
        }
        let steps = crate::plan::walk_decimal_slots(self.mir(), ty);
        emit(self, addr, &steps)
    }
}
