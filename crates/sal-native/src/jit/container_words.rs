//! `SAL-7` multi-word container slots in Cranelift IR, shared by the JIT and the AOT object
//! backend: a mechanical translation of the shared [`sal_mir::lower_abi::words`] plan (locked
//! contract: `docs/design/SAL_1_1_4_CONTAINERS.md`), exactly as `llvm/container_words.rs` does.
//!
//! A `MirExprKind::Runtime` container op with a [`WordsOpPlan`] calls its `*_words` twin: staged
//! values go through zeroed 8-aligned `words * 8`-byte stack slots packed by the plan's
//! [`PackPlan`], `ChildKind` tables are read-only data or a zeroed stack table filled by the
//! plan's [`KindWalk`] (a null pointer without handles), and reads unpack their out slot per
//! [`ReadPlan`]. Ops without a plan (`Word64` slots) emit nothing here.

use super::JitError;
use super::lower::FnLowerer;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, StackSlotData, StackSlotKind, Type, Value, types};
use cranelift_module::Module as ClifModule;
use sal_mir::lower_abi::{ChildKindPlan, KindStep, KindWalk, PackPlan, PackStep, ReadPlan, StagePlan, Unpack, WordsArg, WordsNew, WordsOpPlan, WordsRet, words_op_plan};
use sal_mir::mir::{MirExpr, MirExprKind, MirType, ScalarRepr};

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls words_op_plan
    // @sace-calls lead
    // @sace-calls clif_words_stage
    // @sace-calls clif_words_read
    // @sace-calls widen_i64
    // @sace-calls narrow_i64
    // @sace-calls rt_typed
    // @sace-calls check_rt_error
    /// Lower `e` through its `*_words` twin when it has a [`WordsOpPlan`]: `Some(scalar result)`
    /// (`i64 0` for an aggregate result, which is unpacked into `dst`), or `None` with nothing
    /// emitted (single-word path).
    pub fn clif_words_runtime(&mut self, e: &MirExpr, dst: Option<Value>) -> Result<Option<Value>, JitError> {
        let MirExprKind::Runtime { symbol, args, check_error } = &e.kind else { return Ok(None) };
        let tys: Vec<&MirType> = args.iter().map(|a| &a.ty).collect();
        let Some(WordsOpPlan { target, new, args: steps, ret }) = words_op_plan(self.mir(), symbol, &tys, &e.ty) else { return Ok(None) };
        let ptr = self.env.ptr_ty;
        let mut vals: Vec<(Type, Value)> = Vec::with_capacity(args.len() + 3);
        for w in new.iter().flat_map(WordsNew::lead) {
            vals.push((types::I64, self.b.ins().iconst(types::I64, w)));
        }
        for (a, step) in args.iter().zip(&steps) {
            match step {
                WordsArg::Stage { plan, pass_kinds } => {
                    let (src, kinds) = self.clif_words_stage(a, plan)?;
                    vals.push((ptr, src));
                    if *pass_kinds {
                        vals.push((ptr, kinds));
                    }
                }
                WordsArg::Word => {
                    let v = self.scalar(a)?;
                    vals.push((types::I64, self.widen_i64(v, &a.ty)));
                }
            }
        }
        let WordsRet::Read(read) = ret else {
            let (params, values): (Vec<Type>, Vec<Value>) = vals.into_iter().unzip();
            let raw = self.rt_typed(&target, &values, &params, types::I64)?;
            if *check_error {
                self.check_rt_error()?;
            }
            return Ok(Some(self.narrow_i64(raw, &e.ty)));
        };
        self.clif_words_read(e, &target, vals, read, *check_error, dst).map(Some)
    }

    // @sace-calls words_op_plan
    // @sace-calls clif_words_buffer
    // @sace-calls clif_words_read
    // @sace-calls rt
    // @sace-calls check_rt_error
    // @sace-calls narrow_i64
    // @sace-calls store
    /// Address of a fresh slot holding element `k` of the `List<e.ty>` handle `list`: read through
    /// the `*_words` reader for a multi-word element, else with `sal_rt_list_get`.
    pub(super) fn clif_list_elem_slot(&mut self, e: &MirExpr, list: Value, k: Value) -> Result<Value, JitError> {
        let list_ty = MirType::Container("List".to_string(), vec![e.ty.clone()]);
        let int = MirType::Int(sal_core::numeric::IntWidth::Int64);
        let Some(WordsOpPlan { target, ret: WordsRet::Read(read), .. }) = words_op_plan(self.mir(), "sal_rt_list_get", &[&list_ty, &int], &e.ty) else {
            let word = self.rt("sal_rt_list_get", &[list, k])?;
            self.check_rt_error()?;
            let v = self.narrow_i64(word, &e.ty);
            let slot = self.clif_words_buffer(8);
            self.store(v, slot, 0);
            return Ok(slot);
        };
        let slot = self.clif_words_buffer(self.mir().size_of(&e.ty).max(read.words.saturating_mul(8)));
        let vals = vec![(types::I64, list), (types::I64, k)];
        if e.ty.is_aggregate() {
            self.clif_words_read(e, &target, vals, read, true, Some(slot))?;
        } else {
            let v = self.clif_words_read(e, &target, vals, read, true, None)?;
            self.store(v, slot, 0);
        }
        Ok(slot)
    }

    // @sace-calls clif_words_buffer
    // @sace-calls rt_typed
    // @sace-calls check_rt_error
    // @sace-calls copy_bytes
    // @sace-calls load
    // @sace-calls narrow_i64
    /// Call reader `target` with the `read` out slot appended to `vals` and unpack exactly
    /// `byte_size` bytes of it (into `dst` for an aggregate `e`, else as a scalar).
    fn clif_words_read(&mut self, e: &MirExpr, target: &str, mut vals: Vec<(Type, Value)>, read: ReadPlan, check: bool, dst: Option<Value>) -> Result<Value, JitError> {
        // An in-place aggregate is written straight into `dst` (the runtime leaves `out`
        // untouched on a trap, and a trap never reaches the code below).
        let direct = dst.filter(|_| read.unpack == Unpack::Aggregate { in_place: true });
        let buf = match direct {
            Some(d) => d,
            None => self.clif_words_buffer(read.words.saturating_mul(8)),
        };
        vals.push((self.env.ptr_ty, buf));
        let (params, values): (Vec<Type>, Vec<Value>) = vals.into_iter().unzip();
        self.rt_typed(target, &values, &params, types::I64)?;
        if check {
            self.check_rt_error()?;
        }
        match read.unpack {
            Unpack::Aggregate { .. } => {
                match (dst, direct) {
                    (Some(d), None) => self.copy_bytes(buf, d, read.byte_size),
                    (None, _) => return self.err(format!("aggregate `{target}` result has no destination")),
                    (Some(_), Some(_)) => {}
                }
                Ok(self.b.ins().iconst(types::I64, 0))
            }
            Unpack::Scalar => Ok(self.load(&e.ty, buf)),
            Unpack::Word => {
                let w = self.load_word(buf, 0);
                Ok(self.narrow_i64(w, &e.ty))
            }
        }
    }

    // @sace-calls zero_bytes
    /// Address of a fresh 8-aligned stack slot of `bytes` bytes, zeroed so padding is always 0.
    fn clif_words_buffer(&mut self, bytes: u32) -> Value {
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, bytes.max(8), 3));
        let addr = self.b.ins().stack_addr(self.env.ptr_ty, slot, 0);
        self.zero_bytes(addr, bytes.max(8));
        addr
    }

    // @sace-calls clif_words_buffer
    // @sace-calls clif_words_pack
    // @sace-calls clif_words_kinds
    // @sace-calls agg_ptr
    // @sace-calls clif_store_scalar
    /// Evaluate `value` into a fresh zeroed staging slot per `plan` (a `Word64` slot is one
    /// extended word) and return `(slot address, kinds pointer)`.
    fn clif_words_stage(&mut self, value: &MirExpr, plan: &StagePlan) -> Result<(Value, Value), JitError> {
        let null = self.b.ins().iconst(self.env.ptr_ty, 0);
        let StagePlan::Inline { words, pack, kinds } = plan else {
            let v = self.scalar(value)?;
            let w = self.widen_i64(v, &value.ty);
            let buf = self.clif_words_buffer(8);
            self.store(w, buf, 0);
            return Ok((buf, null));
        };
        // Evaluate first: the value may branch or trap before the slot is filled.
        let staged = if pack.is_some() { self.agg_ptr(value)? } else { self.scalar(value)? };
        let buf = self.clif_words_buffer(words.saturating_mul(8));
        match pack {
            Some(p) => self.clif_words_pack(p, staged, buf)?,
            None => self.clif_store_scalar(&value.ty, staged, buf),
        }
        let kinds = match kinds {
            ChildKindPlan::None => null,
            plan => self.clif_words_kinds(plan, buf, *words)?,
        };
        Ok((buf, kinds))
    }

    // @sace-calls copy_bytes
    // @sace-calls clif_pack_steps
    // @sace-calls for_each_index
    // @sace-calls index_addr
    // @sace-calls clif_words_pack_choice
    // @sace-calls load
    // @sace-calls clif_store_scalar
    /// Copy the value at `src` into the zeroed image at `dst` as `plan` says.
    fn clif_words_pack(&mut self, plan: &PackPlan, src: Value, dst: Value) -> Result<(), JitError> {
        match plan {
            PackPlan::Memcpy { bytes, .. } => self.copy_bytes(src, dst, *bytes),
            PackPlan::Fields(steps) => return self.clif_pack_steps(steps, src, dst),
            PackPlan::Array { len, stride, elem } => {
                let n = self.b.ins().iconst(types::I64, i64::try_from(*len).unwrap_or(i64::MAX));
                return self.for_each_index(n, |l, i| {
                    let (s, d) = (l.index_addr(src, i, *stride), l.index_addr(dst, i, *stride));
                    l.clif_words_pack(elem, s, d)
                });
            }
            PackPlan::Choice { ty, tag, variants } => return self.clif_words_pack_choice(ty, *tag, variants, src, dst),
            PackPlan::Skip => {}
            PackPlan::Scalar(ty) => {
                let v = self.load(ty, src);
                self.clif_store_scalar(ty, v, dst);
            }
        }
        Ok(())
    }

    // @sace-calls clif_words_pack
    /// Pack every field step at its offset of both images.
    fn clif_pack_steps(&mut self, steps: &[PackStep], src: Value, dst: Value) -> Result<(), JitError> {
        for f in steps {
            let (s, d) = (self.at(src, f.offset), self.at(dst, f.offset));
            self.clif_words_pack(&f.plan, s, d)?;
        }
        Ok(())
    }

    // @sace-calls clif_load_tag
    // @sace-calls clif_istore
    // @sace-calls clif_pack_steps
    // @sace-calls clif_tag_arms
    /// Pack a choice `ty`: its tag (in its `repr` width), then only the active variant's fields.
    fn clif_words_pack_choice(&mut self, ty: &MirType, repr: ScalarRepr, variants: &[(i64, Vec<PackStep>)], src: Value, dst: Value) -> Result<(), JitError> {
        let tag = self.clif_load_tag(ty, src);
        self.clif_istore(repr.bytes(), tag, dst, 0);
        self.clif_tag_arms(tag, variants, |l, steps| l.clif_pack_steps(steps, src, dst))
    }

    /// One block per `(tag, arm)` entered when `tag` matches, each falling through to the next.
    fn clif_tag_arms<T>(&mut self, tag: Value, arms: &[(i64, T)], mut body: impl FnMut(&mut Self, &T) -> Result<(), JitError>) -> Result<(), JitError> {
        for (vtag, arm) in arms {
            let hit = self.b.ins().icmp_imm_s(IntCC::Equal, tag, *vtag);
            let (yes, next) = (self.b.create_block(), self.b.create_block());
            self.b.ins().brif(hit, yes, &[], next, &[]);
            self.b.switch_to_block(yes);
            body(self, arm)?;
            self.b.ins().jump(next, &[]);
            self.b.switch_to_block(next);
        }
        Ok(())
    }

    // @sace-calls bytes_data
    // @sace-calls lower_err
    // @sace-calls clif_words_buffer
    // @sace-calls clif_words_fill_kinds
    /// `ChildKind` byte table of `plan` for the canonical image at `staged`: read-only data, or
    /// a zeroed stack table filled by the plan's active-variant walk.
    fn clif_words_kinds(&mut self, plan: &ChildKindPlan, staged: Value, words: u32) -> Result<Value, JitError> {
        match plan {
            ChildKindPlan::Walk(walk) => {
                let kinds = self.clif_words_buffer(words);
                let zero = self.b.ins().iconst(types::I64, 0);
                self.clif_words_fill_kinds(walk, staged, kinds, zero)?;
                Ok(kinds)
            }
            ChildKindPlan::Static(bytes) => {
                let id = self.cache.bytes_data(self.module, bytes).map_err(|m| self.lower_err(m))?;
                let gv = self.module.declare_data_in_func(id, self.b.func);
                Ok(self.b.ins().symbol_value(self.env.ptr_ty, gv))
            }
            ChildKindPlan::None => Ok(self.b.ins().iconst(self.env.ptr_ty, 0)),
        }
    }

    // @sace-calls clif_kind_steps
    // @sace-calls for_each_index
    // @sace-calls index_addr
    // @sace-calls clif_load_tag
    // @sace-calls clif_tag_arms
    /// Store the `ChildKind` byte of every child handle `walk` reaches in the canonical value at
    /// `addr` (word `word` of the slot) into `kinds`.
    fn clif_words_fill_kinds(&mut self, walk: &KindWalk, addr: Value, kinds: Value, word: Value) -> Result<(), JitError> {
        match walk {
            KindWalk::Leaf(kind) => {
                let at = self.index_addr(kinds, word, 1);
                let kind = self.b.ins().iconst(types::I8, i64::from(*kind));
                self.store(kind, at, 0);
            }
            KindWalk::Fields(steps) => self.clif_kind_steps(steps, addr, kinds, word)?,
            KindWalk::Array { len, stride, elem } => {
                let n = self.b.ins().iconst(types::I64, i64::try_from(*len).unwrap_or(i64::MAX));
                self.for_each_index(n, |l, i| {
                    let at = l.index_addr(addr, i, *stride);
                    let off = l.b.ins().imul_imm_s(i, i64::from(*stride / 8));
                    let w = l.b.ins().iadd(off, word);
                    l.clif_words_fill_kinds(elem, at, kinds, w)
                })?;
            }
            KindWalk::Choice { ty, variants } => {
                let tag = self.clif_load_tag(ty, addr);
                self.clif_tag_arms(tag, variants, |l, steps| l.clif_kind_steps(steps, addr, kinds, word))?;
            }
            KindWalk::Skip => {}
        }
        Ok(())
    }

    // @sace-calls clif_words_fill_kinds
    /// Walk every field step at its offset (word `word + offset / 8`).
    fn clif_kind_steps(&mut self, steps: &[KindStep], addr: Value, kinds: Value, word: Value) -> Result<(), JitError> {
        for f in steps {
            let at = self.at(addr, f.offset);
            let w = self.b.ins().iadd_imm_s(word, i64::from(f.offset / 8));
            self.clif_words_fill_kinds(&f.walk, at, kinds, w)?;
        }
        Ok(())
    }
}
