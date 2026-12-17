//! `Own<T>` boxes in WebAssembly 1.0 over the linear-memory heap (`heap/heap_own.rs`), mirroring
//! the Cranelift JIT (`jit/own.rs`): a box handle is an `i64`, `own(v)` packs `v` word by word
//! (aggregates through a zeroed padded frame slot), `unbox` peeks or consumes (a consumed box
//! with child links is first made unique), `O(1)` copy-on-write clones and `Drop` walk every
//! inline `Own` slot of a value ([`crate::plan::walk_own_slots`]: records field
//! by field, arrays element by element, choices only through the active variant). A secret
//! `Drop` runs its `sal-mir` `ScrubOpPlan` (`sal_rt_own_scrub` behind its guards, the release,
//! then the zeroing); `String` / `Bytes` scrubs fail closed until those families land here.
//! Heap helpers trap at once, so no sticky-flag check follows a call.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::heap::heap_own::{OWN_CLONE, OWN_DROP, OWN_GET_WORD, OWN_MAKE_UNIQUE, OWN_MARK_CHILD, OWN_NEW, OWN_SCRUB, OWN_SET_WORD, OWN_TAKE_CHILD};
use super::layout::{heap_note, is_mem, type_name, wasm_supports};
use super::lower::{MemLoc, WasmEmitter};
use super::lower_ctrl::PlaceRef;
use super::numeric::{WasmScalar, scalar_of};
use super::WasmError;
use crate::plan::{WalkStep, walk_own_slots};
use sal_mir::mir::secret_scrub::{drop_scrub, mir_expr_qual, secret_box_payload, secret_own_box};
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType};

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

/// `true` if a function of `mir` allocates an `Own` box, read off the `Debug` image of its body
/// (its `sal_rt_live_allocations` result then adds the linear-memory heap's live boxes).
pub(crate) fn module_uses_own(mir: &sal_mir::mir::MirModule) -> bool {
    mir.functions.iter().any(|f| format!("{:?}", f.body).contains("OwnNew("))
}

/// What [`WasmEmitter::own_walk`] does with each inline `Own` slot.
#[derive(Debug, Clone, Copy)]
enum OwnVisit {
    /// Free the child tree and zero the slot.
    Drop,
    /// Replace the handle by an `O(1)` copy-on-write alias.
    Clone,
    /// Mark the slot's word as a child of the box in this `i64` local.
    Mark(u32),
    /// Detach the child from the box in this `i64` local into the slot.
    Detach(u32),
}

/// Where a dying value lives: linear memory, or a box handle in an `i64` local.
#[derive(Debug, Clone)]
enum OwnAt {
    Mem(MemLoc),
    Word(u32),
}

impl WasmEmitter<'_> {
    /// A fresh `i32` local holding the address of `loc`.
    fn own_addr(&mut self, loc: &MemLoc) -> u32 {
        let addr = self.fresh_local(I32);
        self.push_mem_addr(loc);
        self.code.local_set(addr);
        addr
    }

    /// A fresh `i64` local holding the box handle `e` evaluates to.
    fn own_handle(&mut self, e: &MirExpr) -> Result<u32, WasmError> {
        self.emit_scalar(e)?;
        let h = self.fresh_local(I64);
        self.code.local_set(h);
        Ok(h)
    }

    // @sace-calls own_addr
    // @sace-calls own_walk_steps
    /// Applies `op` to every inline `Own` slot of the `ty` value at `loc` (word 0 = its start).
    fn own_walk(&mut self, ty: &MirType, loc: &MemLoc, op: OwnVisit) {
        let steps = walk_own_slots(self.mir, ty);
        if steps.is_empty() {
            return;
        }
        let addr = self.own_addr(loc);
        let word = self.fresh_local(I64);
        self.code.i64_const(0);
        self.code.local_set(word);
        self.own_walk_steps(&steps, addr, word, 0, op);
    }

    // @sace-calls own_visit
    // @sace-calls wasm_tag_bytes
    /// `steps` relative to address `addr + off` (`i32` local) whose box word is `word + off / 8`.
    fn own_walk_steps(&mut self, steps: &[WalkStep], addr: u32, word: u32, off: u32, op: OwnVisit) {
        for step in steps {
            match step {
                WalkStep::Slot { offset } => self.own_visit(addr, word, off + offset, op),
                WalkStep::Choice { offset, tag_ty, arms } => {
                    let bytes = self.wasm_tag_bytes(tag_ty);
                    for (vtag, body) in arms {
                        self.code.local_get(addr);
                        self.code.wasm_load_mem(I64, bytes, off + offset);
                        self.code.i64_const(*vtag);
                        self.code.op(0x51);
                        self.code.if_void();
                        self.own_walk_steps(body, addr, word, off, op);
                        self.code.end();
                    }
                }
                WalkStep::Array { offset, len, stride, elem } => {
                    let (i, at, w) = (self.fresh_local(I32), self.fresh_local(I32), self.fresh_local(I64));
                    self.code.i32_const(0);
                    self.code.local_set(i);
                    self.code.block_void();
                    self.code.loop_void();
                    self.code.local_get(i);
                    self.code.i32_const(i32::try_from(*len).unwrap_or(i32::MAX));
                    self.code.op(0x4F); // i32.ge_u
                    self.code.br_if(1);
                    self.code.local_get(addr);
                    self.code.local_get(i);
                    self.code.i32_const(stride.cast_signed());
                    self.code.op(0x6C);
                    self.code.op(0x6A);
                    self.code.local_set(at);
                    self.code.local_get(word);
                    self.code.local_get(i);
                    self.code.op(0xAD);
                    self.code.i64_const(i64::from(stride / 8));
                    self.code.op(0x7E);
                    self.code.op(0x7C);
                    self.code.local_set(w);
                    self.own_walk_steps(elem, at, w, off + offset, op);
                    self.code.local_get(i);
                    self.code.i32_const(1);
                    self.code.op(0x6A);
                    self.code.local_set(i);
                    self.code.br(0);
                    self.code.end();
                    self.code.end();
                }
            }
        }
    }

    /// Pushes box word index `word + off / 8` (`i64` local `word`).
    fn own_word_index(&mut self, word: u32, off: u32) {
        self.code.local_get(word);
        if off >= 8 {
            self.code.i64_const(i64::from(off / 8));
            self.code.op(0x7C);
        }
    }

    // @sace-calls own_word_index
    /// One `Own` slot at `addr + off`.
    fn own_visit(&mut self, addr: u32, word: u32, off: u32, op: OwnVisit) {
        self.code.local_get(addr);
        match op {
            OwnVisit::Drop => {
                self.code.load_val(I64, off);
                self.code.call_internal(OWN_DROP);
                self.code.drop_();
                self.code.local_get(addr);
                self.code.i64_const(0);
            }
            OwnVisit::Clone => {
                self.code.local_get(addr);
                self.code.load_val(I64, off);
                self.code.call_internal(OWN_CLONE);
            }
            OwnVisit::Mark(owner) => {
                self.code.drop_();
                self.code.local_get(owner);
                self.own_word_index(word, off);
                self.code.call_internal(OWN_MARK_CHILD);
                self.code.drop_();
                return;
            }
            OwnVisit::Detach(owner) => {
                self.code.local_get(owner);
                self.own_word_index(word, off);
                self.code.call_internal(OWN_TAKE_CHILD);
            }
        }
        self.code.store_val(I64, off);
    }

    /// `for i in 0..words` over box `h` and the 8-aligned buffer at `addr`: copy buffer words
    /// into the box (`into_box`) or box words into the buffer.
    fn own_copy_words(&mut self, words: u32, addr: u32, h: u32, into_box: bool) {
        let i = self.fresh_local(I64);
        self.code.i64_const(0);
        self.code.local_set(i);
        self.code.block_void();
        self.code.loop_void();
        self.code.local_get(i);
        self.code.i64_const(i64::from(words));
        self.code.op(0x5A); // i64.ge_u
        self.code.br_if(1);
        let push_at = |c: &mut super::encode::CodeBuf| {
            c.local_get(addr);
            c.local_get(i);
            c.op(0xA7);
            c.i32_const(3);
            c.op(0x74);
            c.op(0x6A);
        };
        if into_box {
            self.code.local_get(h);
            self.code.local_get(i);
            push_at(&mut self.code);
            self.code.load_val(I64, 0);
            self.code.call_internal(OWN_SET_WORD);
            self.code.drop_();
        } else {
            push_at(&mut self.code);
            self.code.local_get(h);
            self.code.local_get(i);
            self.code.call_internal(OWN_GET_WORD);
            self.code.store_val(I64, 0);
        }
        self.code.local_get(i);
        self.code.i64_const(1);
        self.code.op(0x7C);
        self.code.local_set(i);
        self.code.br(0);
        self.code.end();
        self.code.end();
    }

    // @sace-calls agg_into
    // @sace-calls widen_word
    // @sace-calls own_copy_words
    // @sace-calls own_walk
    // @sace-calls own_staging_scrub
    // @sace-calls secret_box_payload
    // @sace-calls mir_expr_qual
    /// `own(v)`: evaluate `v`, allocate a `word_count` box (marked secret before any word is
    /// written when `v` holds secret storage), store every word, mark children; a secret's
    /// staging slot is zeroed once the box holds it.
    fn own_new(&mut self, inner: &MirExpr) -> Result<WasmScalar, WasmError> {
        let ty = &inner.ty;
        let words = self.mir.word_count(ty);
        let staged = if is_mem(ty) {
            let loc = MemLoc::Frame(self.reserve_frame(words.saturating_mul(8))?);
            self.zero_bytes(&loc, words.saturating_mul(8));
            self.agg_into(inner, &loc)?;
            OwnAt::Mem(loc)
        } else {
            let scalar = self.emit_scalar(inner)?;
            self.widen_word(scalar);
            let v = self.fresh_local(I64);
            self.code.local_set(v);
            OwnAt::Word(v)
        };
        let h = self.fresh_local(I64);
        self.code.i64_const(i64::from(words));
        self.code.call_internal(OWN_NEW);
        self.code.local_set(h);
        self.code.local_get(h);
        self.code.op(0x50);
        let exit = self.trap_exit();
        trap_if_top(&mut self.code, exit);
        if secret_box_payload(self.mir, &self.f.name, inner) {
            self.code.local_get(h);
            self.code.call_internal(OWN_SCRUB);
        }
        match staged {
            OwnAt::Mem(loc) => {
                let addr = self.own_addr(&loc);
                self.own_copy_words(words, addr, h, true);
                self.own_walk(ty, &loc, OwnVisit::Mark(h));
                let qual = mir_expr_qual(self.mir, &self.f.name, inner);
                self.own_staging_scrub(&loc, ty, &qual)?;
            }
            OwnAt::Word(v) => {
                self.code.local_get(h);
                self.code.i64_const(0);
                self.code.local_get(v);
                self.code.call_internal(OWN_SET_WORD);
                self.code.drop_();
                if matches!(ty, MirType::Own(_)) {
                    self.code.local_get(h);
                    self.code.i64_const(0);
                    self.code.call_internal(OWN_MARK_CHILD);
                    self.code.drop_();
                }
            }
        }
        self.code.local_get(h);
        Ok(WasmScalar::Int(sal_core::numeric::IntWidth::Int64))
    }

    /// `h = make_unique(h)` (`i64` local): the consumed box of an `unbox(take ..)` whose children
    /// are detached is unshared first, so a shared box is never written in place.
    fn own_make_unique(&mut self, h: u32) {
        self.code.local_get(h);
        self.code.call_internal(OWN_MAKE_UNIQUE);
        self.code.local_set(h);
    }

    // @sace-calls secret_own_box
    /// Frees the consumed box `h` of `unbox(take boxed)` once its value was copied out; a box
    /// holding a secret is `sal_rt_own_scrub`bed first, so its payload words are zeroed.
    fn own_take_box(&mut self, boxed: &MirExpr, h: u32) {
        if secret_own_box(self.mir, &self.f.name, boxed) {
            self.code.local_get(h);
            self.code.call_internal(OWN_SCRUB);
        }
        self.code.local_get(h);
        self.code.call_internal(OWN_DROP);
        self.code.drop_();
    }

    // @sace-calls own_new
    // @sace-calls own_handle
    // @sace-calls own_make_unique
    // @sace-calls own_take_box
    // @sace-calls narrow_word
    // @sace-calls is_unique
    /// Scalar `own` / `unbox` / deep clone (of an `Own<..>` handle).
    pub fn own_scalar(&mut self, e: &MirExpr) -> Result<WasmScalar, WasmError> {
        match &e.kind {
            MirExprKind::OwnNew(inner) => self.own_new(inner),
            MirExprKind::Unbox { boxed, take } => {
                let Some(scalar) = scalar_of(&e.ty) else {
                    return self.fail(format!("unsupported WASM `unbox` of `{}`", type_name(&e.ty)));
                };
                let detach = *take && matches!(e.ty, MirType::Own(_));
                let h = self.own_handle(boxed)?;
                if detach && !self.mir.excl_cow.is_unique(&self.f.name, boxed) {
                    self.own_make_unique(h);
                }
                self.code.local_get(h);
                self.code.i64_const(0);
                self.code.call_internal(if detach { OWN_TAKE_CHILD } else { OWN_GET_WORD });
                let w = self.fresh_local(I64);
                self.code.local_set(w);
                if *take {
                    self.own_take_box(boxed, h);
                }
                self.code.local_get(w);
                self.narrow_word(scalar);
                Ok(scalar)
            }
            MirExprKind::DeepClone(inner) => {
                self.emit_scalar(inner)?;
                self.code.call_internal(OWN_CLONE);
                Ok(WasmScalar::Int(sal_core::numeric::IntWidth::Int64))
            }
            _ => self.fail("expected an `Own` operation"),
        }
    }

    // @sace-calls own_handle
    // @sace-calls own_addr
    // @sace-calls own_copy_words
    // @sace-calls copy_bytes
    // @sace-calls own_staging_scrub
    // @sace-calls own_walk
    // @sace-calls own_take_box
    // @sace-calls own_make_unique
    // @sace-calls agg_into
    // @sace-calls is_unique
    /// Aggregate `unbox` (through a padded slot unless `T` is whole 8-aligned words; a consumed
    /// box hands its children over to `dst` and is freed) / deep clone into `dst`.
    pub fn own_agg_into(&mut self, e: &MirExpr, dst: &MemLoc) -> Result<(), WasmError> {
        let ty = &e.ty;
        let (boxed, take) = match &e.kind {
            MirExprKind::Unbox { boxed, take } => (boxed, *take),
            MirExprKind::DeepClone(inner) => {
                self.agg_into(inner, dst)?;
                self.own_walk(ty, dst, OwnVisit::Clone);
                return Ok(());
            }
            _ => return self.fail("expected an aggregate `Own` operation"),
        };
        let h = self.own_handle(boxed)?;
        if take && self.mir.needs_drop(ty) && !self.mir.excl_cow.is_unique(&self.f.name, boxed) {
            self.own_make_unique(h);
        }
        let (words, size) = (self.mir.word_count(ty), self.mir.size_of(ty));
        let direct = size == words.saturating_mul(8) && self.mir.align_of(ty) == 8;
        let buf = if direct { dst.clone() } else { MemLoc::Frame(self.reserve_frame(words.saturating_mul(8))?) };
        let addr = self.own_addr(&buf);
        self.own_copy_words(words, addr, h, false);
        if !direct {
            self.copy_bytes(&buf, dst, size);
            let qual = mir_expr_qual(self.mir, &self.f.name, boxed).project_elem(0);
            self.own_staging_scrub(&buf, ty, &qual)?;
        }
        if take {
            self.own_walk(ty, dst, OwnVisit::Detach(h));
            self.own_take_box(boxed, h);
        }
        Ok(())
    }

    // @sace-calls place_ref
    // @sace-calls drop_scrub
    // @sace-calls own_scrub
    // @sace-calls own_release
    /// `Drop(place)` of a value owning `Own` boxes: free every box (zeroing each slot); a secret
    /// place runs its `sal-mir` scrub plan around that release instead.
    pub fn wasm_drop_own(&mut self, place: &MirPlace) -> Result<(), WasmError> {
        if !wasm_supports(self.mir, &place.ty) {
            return self.fail(format!("unsupported WASM drop of `{}`{}", type_name(&place.ty), heap_note(&place.ty)));
        }
        let at = match self.place_ref(place)? {
            PlaceRef::Local { idx, .. } => OwnAt::Word(idx),
            PlaceRef::Mem { loc, .. } => OwnAt::Mem(loc),
        };
        match drop_scrub(self.mir, &self.f.name, place) {
            Some(plan) => self.own_scrub(&plan, &at, &place.ty),
            None => {
                self.own_release(&at, &place.ty);
                Ok(())
            }
        }
    }

    /// The ordinary `Own` release of the `ty` value at `at` (every slot zeroed).
    fn own_release(&mut self, at: &OwnAt, ty: &MirType) {
        match at {
            OwnAt::Word(idx) if matches!(ty, MirType::Own(_)) => {
                self.code.local_get(*idx);
                self.code.call_internal(OWN_DROP);
                self.code.drop_();
                self.code.i64_const(0);
                self.code.local_set(*idx);
            }
            OwnAt::Word(_) => {}
            OwnAt::Mem(loc) => self.own_walk(ty, loc, OwnVisit::Drop),
        }
    }
}

#[path = "own_scrub.rs"]
mod own_scrub;
