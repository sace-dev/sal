//! `Own<T>` boxes in LLVM IR over the `sal_rt_own_*` runtime: packing a value into a fresh box
//! word by word, peeking / consuming `unbox` (a consumed box with child links is first made
//! unique, so a shared box is never detached in place), `O(1)` copy-on-write clones, and drops.
//!
//! A `T` occupies `word_count(T)` 64-bit words (its in-memory layout zero-padded to whole
//! words; scalars are one extended / bit-cast word, `Int128` / `UInt128` two: low, high). Aggregates are staged through a zeroed
//! padded buffer, so a box never reads or writes past the value's exact `size_of(T)` bytes. Every inline `Own` slot of a value is visited by
//! [`FnEmitter::walk_own`] — records field by field, arrays element by element, and choices
//! only through the *active* variant — so a box marks exactly the slots holding child handles
//! (a `None` payload is never marked; zero child handles are skipped by the runtime).

use super::LlvmError;
use super::func::FnEmitter;
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType, TRAP_OVERFLOW};
use sal_core::numeric::IntWidth;

const I64: MirType = MirType::Int(IntWidth::Int64);

/// What [`FnEmitter::walk_own`] does with each inline `Own` slot.
#[derive(Debug, Clone, Copy)]
enum OwnVisit<'h> {
    /// Free the child tree and zero the slot.
    Drop,
    /// Replace the handle by an `O(1)` copy-on-write alias.
    Clone,
    /// Mark the slot's word as a child of box `0`.
    Mark(&'h str),
    /// Detach the child from box `0` into the slot.
    Detach(&'h str),
}

/// `word + k` as an `i64` operand text (folded when `word` is a constant).
fn word_plus(e: &mut FnEmitter<'_>, word: &str, k: u32) -> String {
    match word.parse::<i64>() {
        Ok(w) => (w + i64::from(k)).to_string(),
        Err(_) if k == 0 => word.to_string(),
        Err(_) => e.assign(&format!("add i64 {word}, {k}")),
    }
}

impl FnEmitter<'_> {
    /// `for i in 0..n { body(i) }` over an `i64` counter (`n` is an operand text).
    pub(super) fn counted_loop(&mut self, n: &str, mut body: impl FnMut(&mut Self, &str)) {
        let slot = self.alloca(&I64);
        self.store(&I64, "0", &slot);
        let (head, step, exit) = (self.label("loop_head"), self.label("loop_body"), self.label("loop_exit"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(&I64, &slot);
        let more = self.assign(&format!("icmp slt i64 {i}, {n}"));
        self.emit(&format!("br i1 {more}, label %{step}, label %{exit}"));
        self.start_block(&step);
        body(self, &i);
        let next = self.assign(&format!("add nsw i64 {i}, 1"));
        self.store(&I64, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
    }

    // @sace-calls word_plus
    // @sace-calls visit_own_slot
    // @sace-calls counted_loop
    // @sace-calls ll_load_tag
        // @sace-calls walk_own_slots
    // @sace-calls word_plus
    // @sace-calls visit_own_slot
    // @sace-calls counted_loop
    // @sace-calls ll_load_tag
    /// Apply `op` to every inline `Own` slot of the `ty` value at `addr`, whose first word is
    /// word `word` of its box.
    fn walk_own(&mut self, ty: &MirType, addr: &str, word: &str, op: OwnVisit<'_>) {
        use crate::plan::WalkStep;
        fn emit(e: &mut FnEmitter<'_>, addr: &str, word: &str, op: OwnVisit<'_>, steps: &[WalkStep]) {
            for step in steps {
                match step {
                    WalkStep::Slot { offset } => {
                        let at = e.gep(addr, *offset);
                        let w = word_plus(e, word, *offset / 8);
                        e.visit_own_slot(&at, &w, op);
                    }
                    WalkStep::Choice { offset, tag_ty, arms } => {
                        let tag_at = e.gep(addr, *offset);
                        let tag = e.ll_load_tag(tag_ty, &tag_at);
                        for (vtag, body) in arms {
                            let hit = e.assign(&format!("icmp eq i64 {tag}, {vtag}"));
                            let (yes, next) = (e.label("own_arm"), e.label("own_next"));
                            e.emit(&format!("br i1 {hit}, label %{yes}, label %{next}"));
                            e.start_block(&yes);
                            emit(e, addr, word, op, body);
                            e.emit(&format!("br label %{next}"));
                            e.start_block(&next);
                        }
                    }
                    WalkStep::Array { offset, len, stride, elem } => {
                        let base = e.gep(addr, *offset);
                        let base_w = word_plus(e, word, *offset / 8);
                        let step_w = *stride / 8;
                        e.counted_loop(&len.to_string(), |e, i| {
                            let at = e.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {base}, i64 {i}"));
                            let off = e.assign(&format!("mul i64 {i}, {step_w}"));
                            let w = e.assign(&format!("add i64 {off}, {base_w}"));
                            emit(e, &at, &w, op, elem);
                        });
                    }
                }
            }
        }
        let steps = crate::plan::walk_own_slots(self.mir, ty);
        emit(self, addr, word, op, &steps);
    }

    fn visit_own_slot(&mut self, addr: &str, word: &str, op: OwnVisit<'_>) {
        match op {
            OwnVisit::Drop => {
                let h = self.load(&I64, addr);
                self.rt("sal_rt_own_drop", &[h]);
                self.store(&I64, "0", addr);
            }
            OwnVisit::Clone => {
                let h = self.load(&I64, addr);
                let copy = self.rt("sal_rt_own_clone", &[h]);
                self.store(&I64, &copy, addr);
            }
            OwnVisit::Mark(owner) => {
                self.rt("sal_rt_own_mark_child", &[owner.to_string(), word.to_string()]);
            }
            OwnVisit::Detach(owner) => {
                let child = self.rt("sal_rt_own_take_child", &[owner.to_string(), word.to_string()]);
                self.store(&I64, &child, addr);
            }
        }
    }

    // @sace-calls walk_own
    // @sace-calls drop_scrub
    // @sace-calls ll_scrub
    /// `Drop(place)`: free every box the value at `place` owns (zeroing each slot); a secret
    /// place runs its `sal-mir` scrub steps around that release instead (`secret_scrub`).
    pub(super) fn emit_drop(&mut self, place: &MirPlace) -> Result<(), LlvmError> {
        let (addr, ty) = self.place_addr(place)?;
        match sal_mir::mir::secret_scrub::drop_scrub(self.mir, &self.f.name, place) {
            Some(plan) => self.ll_scrub(&plan, &addr, &ty),
            None => self.walk_own(&ty, &addr, "0", OwnVisit::Drop),
        }
        Ok(())
    }

    // @sace-calls counted_loop
    // @sace-calls walk_own
    // @sace-calls ll_byte_slot
    // @sace-calls ll_zero_bytes
    // @sace-calls secret_box_payload
    // @sace-calls mir_expr_qual
    // @sace-calls ll_staging_scrub
    // @sace-calls ll_own_set_wide
    /// `own(v)`: evaluate `v`, allocate a `word_count` box (marked secret before any word is
    /// written when `v` holds secret storage), store every word (an `Int128` / `UInt128` as its
    /// low and high words), mark children; a secret's staging buffer is zeroed once the box
    /// holds it.
    pub(super) fn own_new(&mut self, inner: &MirExpr) -> Result<String, LlvmError> {
        let mir = self.mir;
        let ty = &inner.ty;
        let words = mir.word_count(ty);
        let staged = if ty.is_aggregate() {
            let tmp = self.ll_byte_slot(words * 8);
            self.ll_zero_bytes(&tmp, words * 8, 8);
            self.agg_into(inner, &tmp)?;
            tmp
        } else {
            let v = self.scalar(inner)?;
            self.widen_i64(&v, ty)
        };
        let h = self.rt("sal_rt_own_new", &[words.to_string()]);
        let failed = self.assign(&format!("icmp eq i64 {h}, 0"));
        self.trap_if(&failed, TRAP_OVERFLOW);
        if sal_mir::mir::secret_scrub::secret_box_payload(mir, &self.f.name, inner) {
            self.rt("sal_rt_own_scrub", std::slice::from_ref(&h));
        }
        if ty.is_aggregate() {
            self.counted_loop(&words.to_string(), |e, i| {
                let at = e.assign(&format!("getelementptr inbounds [8 x i8], ptr {staged}, i64 {i}"));
                let w = e.load(&I64, &at);
                e.rt("sal_rt_own_set_word", &[h.clone(), i.to_string(), w]);
            });
            self.walk_own(ty, &staged, "0", OwnVisit::Mark(&h));
            let qual = sal_mir::mir::secret_scrub::mir_expr_qual(mir, &self.f.name, inner);
            self.ll_staging_scrub(&staged, ty, &qual);
        } else if !ty.fits_word64() {
            self.ll_own_set_wide(&h, &staged);
        } else {
            self.rt("sal_rt_own_set_word", &[h.clone(), "0".to_string(), staged]);
            if matches!(ty, MirType::Own(_)) {
                self.rt("sal_rt_own_mark_child", &[h.clone(), "0".to_string()]);
            }
        }
        self.check_rt_error();
        Ok(h)
    }

    // @sace-calls counted_loop
    // @sace-calls walk_own
    // @sace-calls ll_byte_slot
    // @sace-calls ll_memcpy_bytes
    // @sace-calls ll_take_box
    // @sace-calls mir_expr_qual
    // @sace-calls project_elem
    // @sace-calls ll_staging_scrub
    // @sace-calls is_unique
    /// `unbox(b)` into `dst` (aggregate `T`): copy every word (through a padded buffer, zeroed
    /// after the copy when it held a secret, unless
    /// `T` is whole 8-aligned words); a consumed box (`take`) hands its children over to `dst`
    /// and is freed (scrubbed first when it holds a secret).
    fn unbox_into(&mut self, boxed: &MirExpr, take: bool, ty: &MirType, dst: &str) -> Result<(), LlvmError> {
        let h = self.scalar(boxed)?;
        let shared = take && self.mir.needs_drop(ty) && !self.mir.excl_cow.is_unique(&self.f.name, boxed);
        let h = if shared { self.rt("sal_rt_own_make_unique", &[h]) } else { h };
        let mir = self.mir;
        let (words, size, align) = (mir.word_count(ty), mir.size_of(ty), mir.align_of(ty));
        let direct = size == words * 8 && align == 8;
        let buf = if direct { dst.to_string() } else { self.ll_byte_slot(words * 8) };
        self.counted_loop(&words.to_string(), |e, i| {
            let w = e.rt("sal_rt_own_get_word", &[h.clone(), i.to_string()]);
            let at = e.assign(&format!("getelementptr inbounds [8 x i8], ptr {buf}, i64 {i}"));
            e.store(&I64, &w, &at);
        });
        self.check_rt_error();
        if !direct {
            self.ll_memcpy_bytes(dst, &buf, size, align);
            let qual = sal_mir::mir::secret_scrub::mir_expr_qual(mir, &self.f.name, boxed).project_elem(0);
            self.ll_staging_scrub(&buf, ty, &qual);
        }
        if take {
            self.walk_own(ty, dst, "0", OwnVisit::Detach(&h));
            self.check_rt_error();
            self.ll_take_box(boxed, h);
        }
        Ok(())
    }

    // @sace-calls rt
    /// Store the 128-bit integer `v` as words 0 (low) and 1 (high) of box `h`.
    fn ll_own_set_wide(&mut self, h: &str, v: &str) {
        let lo = self.assign(&format!("trunc i128 {v} to i64"));
        let high = self.assign(&format!("lshr i128 {v}, 64"));
        let hi = self.assign(&format!("trunc i128 {high} to i64"));
        self.rt("sal_rt_own_set_word", &[h.to_string(), "0".to_string(), lo]);
        self.rt("sal_rt_own_set_word", &[h.to_string(), "1".to_string(), hi]);
    }

    // @sace-calls rt
    /// The 128-bit integer held as words 0 (low) and 1 (high) of box `h`.
    fn ll_own_get_wide(&mut self, h: &str) -> String {
        let lo = self.rt("sal_rt_own_get_word", &[h.to_string(), "0".to_string()]);
        let hi = self.rt("sal_rt_own_get_word", &[h.to_string(), "1".to_string()]);
        let lo = self.assign(&format!("zext i64 {lo} to i128"));
        let hi = self.assign(&format!("zext i64 {hi} to i128"));
        let hi = self.assign(&format!("shl i128 {hi}, 64"));
        self.assign(&format!("or i128 {hi}, {lo}"))
    }

    // @sace-calls secret_own_box
    // @sace-calls rt
    /// Free the consumed box `h` of `unbox(take boxed)` once its value was copied out; a box
    /// holding a secret is `sal_rt_own_scrub`bed first, so its payload words are zeroed.
    fn ll_take_box(&mut self, boxed: &MirExpr, h: String) {
        if sal_mir::mir::secret_scrub::secret_own_box(self.mir, &self.f.name, boxed) {
            self.rt("sal_rt_own_scrub", std::slice::from_ref(&h));
        }
        self.rt("sal_rt_own_drop", &[h]);
    }

    // @sace-calls ll_take_box
    // @sace-calls ll_own_get_wide
    // @sace-calls is_unique
    /// Scalar `own` / `unbox` / deep clone of an `Own<Own<..>>`.
    pub(super) fn own_scalar(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        match &e.kind {
            MirExprKind::OwnNew(inner) => self.own_new(inner),
            MirExprKind::Unbox { boxed, take } => {
                let child = *take && matches!(e.ty, MirType::Own(_));
                let h = self.scalar(boxed)?;
                let h = if child && !self.mir.excl_cow.is_unique(&self.f.name, boxed) { self.rt("sal_rt_own_make_unique", &[h]) } else { h };
                let w = if !e.ty.fits_word64() {
                    self.ll_own_get_wide(&h)
                } else if child {
                    self.rt("sal_rt_own_take_child", &[h.clone(), "0".to_string()])
                } else {
                    self.rt("sal_rt_own_get_word", &[h.clone(), "0".to_string()])
                };
                self.check_rt_error();
                if *take {
                    self.ll_take_box(boxed, h);
                }
                Ok(self.narrow_i64(&w, &e.ty))
            }
            MirExprKind::DeepClone(inner) => {
                let h = self.scalar(inner)?;
                let copy = self.rt("sal_rt_own_clone", &[h]);
                self.check_rt_error();
                Ok(copy)
            }
            _ => self.err("expected an `Own` operation"),
        }
    }

    // @sace-calls unbox_into
    // @sace-calls walk_own
    /// Aggregate `unbox` / deep clone into `dst`.
    pub(super) fn own_agg_into(&mut self, e: &MirExpr, dst: &str) -> Result<(), LlvmError> {
        match &e.kind {
            MirExprKind::Unbox { boxed, take } => self.unbox_into(boxed, *take, &e.ty, dst),
            MirExprKind::DeepClone(inner) => {
                self.agg_into(inner, dst)?;
                self.walk_own(&e.ty, dst, "0", OwnVisit::Clone);
                self.check_rt_error();
                Ok(())
            }
            _ => self.err("expected an aggregate `Own` operation"),
        }
    }
}

#[path = "secret_scrub.rs"]
mod secret_scrub;
