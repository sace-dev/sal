//! `Own<T>` boxes in Cranelift IR over the `sal_rt_own_*` runtime: packing a value into a fresh
//! box word by word, peeking / consuming `unbox` (a consumed box with child links is first made
//! unique, so a shared box is never detached in place), `O(1)` copy-on-write clones, and `Drop`.
//!
//! A `T` occupies `word_count(T)` 64-bit words (its in-memory layout zero-padded to whole
//! words; scalars are one extended / bit-cast word, `Int128` / `UInt128` two: low, high). Aggregates are staged through a zeroed
//! padded slot, so a box never reads or writes past the value's exact `size_of(T)` bytes. Every inline `Own` slot of a value is visited by
//! [`FnLowerer::walk_own`] — records field by field, arrays element by element, and choices
//! only through the *active* variant — so a box marks exactly the slots holding child handles
//! (zero child handles are skipped by the runtime). `MIR` already made every clone, move and
//! drop explicit, so this module only executes them.

use super::JitError;
use super::lower::{FnLowerer, PlaceRef};
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType, TRAP_OVERFLOW};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, StackSlotData, StackSlotKind, Value, types};
use cranelift_module::Module as ClifModule;

/// What [`FnLowerer::walk_own`] does with each inline `Own` slot.
#[derive(Debug, Clone, Copy)]
enum OwnVisit {
    /// Free the child tree and zero the slot.
    Drop,
    /// Replace the handle by an `O(1)` copy-on-write alias.
    Clone,
    /// Mark the slot's word as a child of the box.
    Mark(Value),
    /// Detach the child from the box into the slot.
    Detach(Value),
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls visit_own_slot
    // @sace-calls for_each_index
        // @sace-calls walk_own_slots
    // @sace-calls visit_own_slot
    // @sace-calls for_each_index
    // @sace-calls clif_load_tag
    /// Apply `op` to every inline `Own` slot of the `ty` value at `addr`, whose first word is
    /// word `word` (an `i64`) of its box.
    fn walk_own(&mut self, ty: &MirType, addr: Value, word: Value, op: OwnVisit) -> Result<(), JitError> {
        use crate::plan::WalkStep;
        fn emit<M: ClifModule>(l: &mut FnLowerer<'_, '_, '_, M>, addr: Value, word: Value, op: OwnVisit, steps: &[WalkStep]) -> Result<(), JitError> {
            for step in steps {
                match step {
                    WalkStep::Slot { offset } => {
                        let at = l.at(addr, *offset);
                        let w = if *offset == 0 { word } else { l.b.ins().iadd_imm_s(word, i64::from(*offset / 8)) };
                        l.visit_own_slot(at, w, op)?;
                    }
                    WalkStep::Choice { offset, tag_ty, arms } => {
                        let tag_at = l.at(addr, *offset);
                        let tag = l.clif_load_tag(tag_ty, tag_at);
                        for (vtag, body) in arms {
                            let hit = l.b.ins().icmp_imm_s(IntCC::Equal, tag, *vtag);
                            let (yes, next) = (l.b.create_block(), l.b.create_block());
                            l.b.ins().brif(hit, yes, &[], next, &[]);
                            l.b.switch_to_block(yes);
                            emit(l, addr, word, op, body)?;
                            l.b.ins().jump(next, &[]);
                            l.b.switch_to_block(next);
                        }
                    }
                    WalkStep::Array { offset, len, stride, elem } => {
                        let base = l.at(addr, *offset);
                        let base_w = if *offset == 0 { word } else { l.b.ins().iadd_imm_s(word, i64::from(*offset / 8)) };
                        let n = l.b.ins().iconst(types::I64, i64::try_from(*len).unwrap_or(i64::MAX));
                        l.for_each_index(n, |l, i| {
                            let at = l.index_addr(base, i, *stride);
                            let off = l.b.ins().imul_imm_s(i, i64::from(*stride / 8));
                            let w = l.b.ins().iadd(off, base_w);
                            emit(l, at, w, op, elem)
                        })?;
                    }
                }
            }
            Ok(())
        }
        let steps = crate::plan::walk_own_slots(self.mir(), ty);
        emit(self, addr, word, op, &steps)
    }

    fn visit_own_slot(&mut self, addr: Value, word: Value, op: OwnVisit) -> Result<(), JitError> {
        match op {
            OwnVisit::Drop => {
                let h = self.load_word(addr, 0);
                self.rt("sal_rt_own_drop", &[h])?;
                let zero = self.b.ins().iconst(types::I64, 0);
                self.store(zero, addr, 0);
            }
            OwnVisit::Clone => {
                let h = self.load_word(addr, 0);
                let copy = self.rt("sal_rt_own_clone", &[h])?;
                self.store(copy, addr, 0);
            }
            OwnVisit::Mark(owner) => {
                self.rt("sal_rt_own_mark_child", &[owner, word])?;
            }
            OwnVisit::Detach(owner) => {
                let child = self.rt("sal_rt_own_take_child", &[owner, word])?;
                self.store(child, addr, 0);
            }
        }
        Ok(())
    }

    // @sace-calls place_ref
    // @sace-calls drop_scrub
    // @sace-calls clif_scrub
    // @sace-calls clif_release
    /// `Drop(place)`: free every box the value at `place` owns (zeroing each slot); a secret
    /// place runs its `sal-mir` scrub steps around that release instead (`super::secret_scrub`).
    pub fn emit_drop(&mut self, place: &MirPlace) -> Result<(), JitError> {
        let (pref, ty) = self.place_ref(place)?;
        match sal_mir::mir::secret_scrub::drop_scrub(self.mir(), &self.f.name, place) {
            Some(plan) => self.clif_scrub(&plan, pref, &ty),
            None => self.clif_release(pref, &ty),
        }
    }

    // @sace-calls walk_own
    /// The ordinary `Own` release of the value of type `ty` at `pref` (every slot zeroed).
    pub(super) fn clif_release(&mut self, pref: PlaceRef, ty: &MirType) -> Result<(), JitError> {
        match (pref, ty) {
            (PlaceRef::Var(var), MirType::Own(_)) => {
                let h = self.b.use_var(var);
                self.rt("sal_rt_own_drop", &[h])?;
                let zero = self.b.ins().iconst(types::I64, 0);
                self.b.def_var(var, zero);
            }
            (PlaceRef::Var(_), _) => {}
            (PlaceRef::Mem(addr), ty) => {
                let zero = self.b.ins().iconst(types::I64, 0);
                self.walk_own(ty, addr, zero, OwnVisit::Drop)?;
            }
        }
        Ok(())
    }

    // @sace-calls zero_bytes
    /// Address of a fresh zeroed 8-aligned stack slot of `words` 64-bit words.
    fn clif_word_buffer(&mut self, words: u32) -> Value {
        let bytes = words.saturating_mul(8);
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, bytes, 3));
        let addr = self.b.ins().stack_addr(self.env.ptr_ty, slot, 0);
        self.zero_bytes(addr, bytes);
        addr
    }

    // @sace-calls for_each_index
    // @sace-calls walk_own
    // @sace-calls clif_word_buffer
    // @sace-calls secret_box_payload
    // @sace-calls clif_scrub_call
    // @sace-calls mir_expr_qual
    // @sace-calls clif_staging_scrub
    /// `own(v)`: evaluate `v`, allocate a `word_count` box (marked secret before any word is
    /// written when `v` holds secret storage), store every word (an `Int128` / `UInt128` as its
    /// low and high words), mark children; a secret's staging buffer is zeroed once the box
    /// holds it.
    fn own_new(&mut self, inner: &MirExpr) -> Result<Value, JitError> {
        let ty = &inner.ty;
        let words = i64::from(self.mir().word_count(ty));
        let staged = if ty.is_aggregate() {
            let tmp = self.clif_word_buffer(self.mir().word_count(ty));
            self.write_agg(inner, tmp)?;
            tmp
        } else {
            let v = self.scalar(inner)?;
            self.widen_i64(v, ty)
        };
        let n = self.b.ins().iconst(types::I64, words);
        let h = self.rt("sal_rt_own_new", &[n])?;
        let failed = self.b.ins().icmp_imm_s(IntCC::Equal, h, 0);
        self.trap_if(failed, TRAP_OVERFLOW);
        if sal_mir::mir::secret_scrub::secret_box_payload(self.mir(), &self.f.name, inner) {
            self.clif_scrub_call("sal_rt_own_scrub", h)?;
        }
        let zero = self.b.ins().iconst(types::I64, 0);
        if ty.is_aggregate() {
            self.for_each_index(n, |l, i| {
                let at = l.index_addr(staged, i, 8);
                let w = l.load_word(at, 0);
                l.rt("sal_rt_own_set_word", &[h, i, w]).map(drop)
            })?;
            self.walk_own(ty, staged, zero, OwnVisit::Mark(h))?;
            let qual = sal_mir::mir::secret_scrub::mir_expr_qual(self.mir(), &self.f.name, inner);
            self.clif_staging_scrub(staged, ty, &qual)?;
        } else if !ty.fits_word64() {
            let (lo, hi) = self.b.ins().isplit(staged);
            let one = self.b.ins().iconst(types::I64, 1);
            self.rt("sal_rt_own_set_word", &[h, zero, lo])?;
            self.rt("sal_rt_own_set_word", &[h, one, hi])?;
        } else {
            self.rt("sal_rt_own_set_word", &[h, zero, staged])?;
            if matches!(ty, MirType::Own(_)) {
                self.rt("sal_rt_own_mark_child", &[h, zero])?;
            }
        }
        self.check_rt_error()?;
        Ok(h)
    }

    // @sace-calls for_each_index
    // @sace-calls walk_own
    // @sace-calls clif_word_buffer
    // @sace-calls clif_take_box
    // @sace-calls mir_expr_qual
    // @sace-calls project_elem
    // @sace-calls clif_staging_scrub
    /// `unbox(b)` into `dst` (aggregate `T`): copy every word (through a padded slot, zeroed
    /// after the copy when it held a secret, unless `T`
    /// is whole 8-aligned words); a consumed box (`take`) hands its children over to `dst` and
    /// is freed (scrubbed first when it holds a secret).
    fn unbox_into(&mut self, boxed: &MirExpr, take: bool, ty: &MirType, dst: Value) -> Result<(), JitError> {
        let h = self.scalar(boxed)?;
        let h = if take && self.mir().needs_drop(ty) { self.rt("sal_rt_own_make_unique", &[h])? } else { h };
        let mir = self.mir();
        let (words, size) = (mir.word_count(ty), mir.size_of(ty));
        let direct = size == words * 8 && mir.align_of(ty) == 8;
        let buf = if direct { dst } else { self.clif_word_buffer(words) };
        let n = self.b.ins().iconst(types::I64, i64::from(words));
        self.for_each_index(n, |l, i| {
            let w = l.rt("sal_rt_own_get_word", &[h, i])?;
            let at = l.index_addr(buf, i, 8);
            l.store(w, at, 0);
            Ok(())
        })?;
        self.check_rt_error()?;
        if !direct {
            self.copy_bytes(buf, dst, size);
            let qual = sal_mir::mir::secret_scrub::mir_expr_qual(mir, &self.f.name, boxed).project_elem(0);
            self.clif_staging_scrub(buf, ty, &qual)?;
        }
        if take {
            let zero = self.b.ins().iconst(types::I64, 0);
            self.walk_own(ty, dst, zero, OwnVisit::Detach(h))?;
            self.check_rt_error()?;
            self.clif_take_box(boxed, h)?;
        }
        Ok(())
    }

    // @sace-calls secret_own_box
    // @sace-calls clif_scrub_call
    /// Free the consumed box `h` of `unbox(take boxed)` once its value was copied out; a box
    /// holding a secret is `sal_rt_own_scrub`bed first, so its payload words are zeroed.
    fn clif_take_box(&mut self, boxed: &MirExpr, h: Value) -> Result<(), JitError> {
        if sal_mir::mir::secret_scrub::secret_own_box(self.mir(), &self.f.name, boxed) {
            self.clif_scrub_call("sal_rt_own_scrub", h)?;
        }
        self.rt("sal_rt_own_drop", &[h]).map(drop)
    }

    // @sace-calls own_new
    // @sace-calls clif_take_box
    /// Scalar `own` / `unbox` / deep clone (of an `Own<..>` handle).
    pub fn own_scalar(&mut self, e: &MirExpr) -> Result<Value, JitError> {
        match &e.kind {
            MirExprKind::OwnNew(inner) => self.own_new(inner),
            MirExprKind::Unbox { boxed, take } => {
                let detach = *take && matches!(e.ty, MirType::Own(_));
                let h = self.scalar(boxed)?;
                let h = if detach { self.rt("sal_rt_own_make_unique", &[h])? } else { h };
                let zero = self.b.ins().iconst(types::I64, 0);
                let symbol = if detach { "sal_rt_own_take_child" } else { "sal_rt_own_get_word" };
                let w = self.rt(symbol, &[h, zero])?;
                let w = if e.ty.fits_word64() {
                    w
                } else {
                    let one = self.b.ins().iconst(types::I64, 1);
                    let hi = self.rt("sal_rt_own_get_word", &[h, one])?;
                    self.b.ins().iconcat(w, hi)
                };
                self.check_rt_error()?;
                if *take {
                    self.clif_take_box(boxed, h)?;
                }
                Ok(self.narrow_i64(w, &e.ty))
            }
            MirExprKind::DeepClone(inner) => {
                let h = self.scalar(inner)?;
                let copy = self.rt("sal_rt_own_clone", &[h])?;
                self.check_rt_error()?;
                Ok(copy)
            }
            _ => self.err("expected an `Own` operation"),
        }
    }

    // @sace-calls unbox_into
    // @sace-calls walk_own
    /// Aggregate `unbox` / deep clone into `dst`.
    pub fn own_agg_into(&mut self, e: &MirExpr, dst: Value) -> Result<(), JitError> {
        match &e.kind {
            MirExprKind::Unbox { boxed, take } => self.unbox_into(boxed, *take, &e.ty, dst),
            MirExprKind::DeepClone(inner) => {
                self.write_agg(inner, dst)?;
                let zero = self.b.ins().iconst(types::I64, 0);
                self.walk_own(&e.ty, dst, zero, OwnVisit::Clone)?;
                self.check_rt_error()
            }
            _ => self.err("expected an aggregate `Own` operation"),
        }
    }
}
