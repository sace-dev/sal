//! `Secret<T>` scrubs in LLVM IR (SAL 1.1.4 §1.5): a mechanical loop over the [`ScrubOpPlan`]
//! `sal-mir` orders for a secret `Drop` (runtime scrubs, `Own` release, zeroing). A runtime
//! scrub reads its handle with a load (box payload words through `sal_rt_own_get_word`) behind
//! one branch per guard; each zeroing step is one volatile `call void @llvm.memset.p0.i64(..,
//! i1 true)`, and a zeroing plan ends with `call void asm sideeffect "", "r,~{memory}"(ptr %slot)`.
//!
//! Every local lives in an entry `alloca`; the barrier escapes it, so SROA / mem2reg never
//! promote a secret into SSA registers, and the volatile flag keeps `-O3` / `-Oz` dead-store
//! elimination from deleting the zeroing. A module without secrets emits no scrub code. The
//! same zeroing covers backend copies `SAL-MIR` cannot name: a returned secret local after the
//! result copy, `own` / `unbox` staging buffers and `arraySet` element slots (Stress Wave 3).

use super::super::func::FnEmitter;
use super::OwnVisit;
use sal_mir::mir::secret_scrub::{ScrubGuard, ScrubOp, ScrubOpPlan, SecretQual, place_value_qual, return_scrub, zeroing_scrub};
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType};

impl FnEmitter<'_> {
    // @sace-calls is_secret_local
    /// `true` if `name` is a secret local of this function (`sal-mir`'s one rule).
    pub(in crate::llvm) fn ll_secret_local(&self, name: &str) -> bool {
        sal_mir::mir::secret_scrub::is_secret_local(self.mir, self.f, name)
    }

    // @sace-calls ll_scrub_ops
    /// Run `plan` for the dead value of type `ty` at `addr`.
    pub(in crate::llvm) fn ll_scrub(&mut self, plan: &ScrubOpPlan, addr: &str, ty: &MirType) {
        self.ll_scrub_ops(plan, addr, ty);
        if plan.zeroes_storage() {
            self.emit(&format!("call void asm sideeffect \"\", \"r,~{{memory}}\"(ptr {addr})"));
        }
    }

    // @sace-calls ll_guarded
    // @sace-calls ll_word
    // @sace-calls rt
    // @sace-calls walk_own
    // @sace-calls gep
    /// The steps of `plan` for the value at `addr`, without the closing barrier.
    fn ll_scrub_ops(&mut self, plan: &ScrubOpPlan, addr: &str, ty: &MirType) {
        for op in &plan.ops {
            match op {
                ScrubOp::RuntimeScrub { symbol, at, guards } => self.ll_guarded(addr, guards, |e| {
                    let h = e.ll_word(addr, at);
                    e.rt(symbol, &[h]);
                }),
                ScrubOp::OwnDrop => self.walk_own(ty, addr, "0", OwnVisit::Drop),
                ScrubOp::VolatileZero { offset, bytes, align } => {
                    self.st.declare("llvm.memset.p0.i64", "void", "ptr, i8, i64, i1");
                    let at = self.gep(addr, *offset);
                    self.emit(&format!("call void @\"llvm.memset.p0.i64\"(ptr align {align} {at}, i8 0, i64 {bytes}, i1 true)"));
                }
            }
        }
    }

    // @sace-calls return_scrub
    // @sace-calls ll_scrub_copy
    /// `Return(value)` just copied an aggregate secret local into the result slot `sret`: zero
    /// it (Stress P0-09: a `$ret` / `result` copy never outlives the frame). The barrier also
    /// takes `sret`, so once inlined (`sret` a caller alloca) the copy's stores cannot sink past
    /// it while the loaded key bytes wait in spill slots.
    pub(in crate::llvm) fn ll_return_scrub(&mut self, value: &MirExpr, sret: &str) {
        let Some(plan) = return_scrub(self.mir, &self.f.name, value) else { return };
        if let MirExprKind::Local(n) = &value.kind
            && let Some((addr, _)) = self.locals.get(n).cloned()
        {
            self.ll_scrub_copy(&plan, &addr, sret, &value.ty);
        }
    }

    // @sace-calls ll_scrub_ops
    /// Zero the dead copy source `src` of a `ty` value just copied to `dst` by `plan`, then one
    /// barrier taking both addresses: the copy's stores to `dst` (a not-yet-escaped alloca
    /// once inlined) cannot sink past it while the loaded secret waits in spill slots.
    fn ll_scrub_copy(&mut self, plan: &ScrubOpPlan, src: &str, dst: &str, ty: &MirType) {
        self.ll_scrub_ops(plan, src, ty);
        self.emit(&format!("call void asm sideeffect \"\", \"r,r,~{{memory}}\"(ptr {src}, ptr {dst})"));
    }

    // @sace-calls copy_aggregate
    // @sace-calls place_value_qual
    // @sace-calls zeroing_scrub
    // @sace-calls ll_scrub_copy
    /// An aggregate `Assign` to `place` staged its value at `tmp`: copy it to `addr`, then zero
    /// the staged copy when the place holds a secret (Stress P0-09).
    pub(in crate::llvm) fn ll_assign_copy(&mut self, place: &MirPlace, addr: &str, tmp: &str, ty: &MirType) {
        self.copy_aggregate(addr, tmp, ty, true);
        if let Some(plan) = zeroing_scrub(self.mir, ty, &place_value_qual(self.mir, self.f, place)) {
            self.ll_scrub_copy(&plan, tmp, addr, ty);
        }
    }

    // @sace-calls zeroing_scrub
    // @sace-calls ll_scrub
    /// A backend staging buffer at `addr` that held a `ty` value qualified `qual` is dead: zero
    /// its secret bytes (`own` / `unbox` word buffers).
    pub(in crate::llvm) fn ll_staging_scrub(&mut self, addr: &str, ty: &MirType, qual: &SecretQual) {
        if let Some(plan) = zeroing_scrub(self.mir, ty, qual) {
            self.ll_scrub(&plan, addr, ty);
        }
    }

    // @sace-calls ll_scrub
    // @sace-calls copy_aggregate
    // @sace-calls ll_scrub_copy
    /// `arraySet` of aggregate `elem` from `staged` into the slot at `at`: a secret element
    /// (`plan`, [`sal_mir::mir::secret_scrub::elem_scrub`]) has its old slot volatile-zeroed
    /// before the copy (a shorter variant such as `Revoked` stores only its tag, Stress P0-10)
    /// and the staged copy zeroed after it.
    pub(in crate::llvm) fn ll_elem_store(&mut self, plan: Option<&ScrubOpPlan>, at: &str, staged: &str, elem: &MirType) {
        if let Some(plan) = plan {
            self.ll_scrub(plan, at, elem);
        }
        self.copy_aggregate(at, staged, elem, true);
        if let Some(plan) = plan {
            self.ll_scrub_copy(plan, staged, at, elem);
        }
    }

    // @sace-calls gep
    // @sace-calls load
    // @sace-calls rt
    /// The `i64` word at `path` of the value at `addr` (box payload words through
    /// `sal_rt_own_get_word`).
    fn ll_word(&mut self, addr: &str, path: &[u32]) -> String {
        let (first, boxed) = path.split_first().map_or((0, &[][..]), |(f, rest)| (*f, rest));
        let p = self.gep(addr, first);
        let mut word = self.load(&MirType::Int(sal_core::numeric::IntWidth::Int64), &p);
        for off in boxed {
            word = self.rt("sal_rt_own_get_word", &[word, (off / 8).to_string()]);
        }
        word
    }

    // @sace-calls ll_word
    // @sace-calls gep
    /// `i1` "`guard` holds" for the value at `addr`.
    fn ll_guard(&mut self, addr: &str, guard: &ScrubGuard) -> String {
        let (at, bits, tag) = match guard {
            ScrubGuard::Live(path) => {
                let h = self.ll_word(addr, path);
                return self.assign(&format!("icmp ne i64 {h}, 0"));
            }
            ScrubGuard::Tag { at, bytes, tag } => (at, bytes * 8, tag),
        };
        let value = if let [off] = at.as_slice() {
            let p = self.gep(addr, *off);
            self.assign(&format!("load i{bits}, ptr {p}, align 1"))
        } else {
            let off = at.last().copied().unwrap_or(0);
            let word_at: Vec<u32> = at.iter().take(at.len().saturating_sub(1)).copied().chain([off & !7]).collect();
            let word = self.ll_word(addr, &word_at);
            let low = self.assign(&format!("lshr i64 {word}, {}", (off % 8) * 8));
            if bits >= 64 { low } else { self.assign(&format!("trunc i64 {low} to i{bits}")) }
        };
        self.assign(&format!("icmp eq i{bits} {value}, {tag}"))
    }

    // @sace-calls ll_guard
    /// Emit `body` behind one branch per guard, in order (a later guard reads only once the
    /// earlier ones hold).
    fn ll_guarded(&mut self, addr: &str, guards: &[ScrubGuard], body: impl FnOnce(&mut Self)) {
        if guards.is_empty() {
            return body(self);
        }
        let next = self.label("scrubbed");
        for guard in guards {
            let hold = self.ll_guard(addr, guard);
            let yes = self.label("scrub");
            self.emit(&format!("br i1 {hold}, label %{yes}, label %{next}"));
            self.start_block(&yes);
        }
        body(self);
        self.emit(&format!("br label %{next}"));
        self.start_block(&next);
    }
}
