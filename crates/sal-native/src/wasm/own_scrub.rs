//! Secret `Drop` of values owning `Own` boxes in WebAssembly 1.0: a mechanical loop over the
//! `sal-mir` `ScrubOpPlan` (like `jit/secret_scrub.rs`): `sal_rt_own_scrub` behind one `if`
//! per guard, the `Own` release, then the zeroing of the dead value's secret bytes.

use super::{I64, OwnAt};
use crate::wasm::WasmError;
use crate::wasm::heap::heap_own::{OWN_GET_WORD, OWN_SCRUB};
use crate::wasm::heap::rt_named_helper;
use crate::wasm::lower::{MemLoc, WasmEmitter};
use sal_mir::mir::MirType;
use sal_mir::mir::secret_scrub::{ScrubGuard, ScrubOp, ScrubOpPlan, SecretQual, zeroing_scrub};

impl WasmEmitter<'_> {
    // @sace-calls own_guarded
    // @sace-calls own_scrub_ops
    /// Runs `plan` for the dead `ty` value at `at`. A dead `Own` handle that is already null
    /// (moved out by `unbox(take ..)`) skips the whole plan.
    pub(super) fn own_scrub(&mut self, plan: &ScrubOpPlan, at: &OwnAt, ty: &MirType) -> Result<(), WasmError> {
        if matches!(ty, MirType::Own(_)) && plan.calls_runtime() {
            return self.own_guarded(at, &[ScrubGuard::Live(vec![0])], |l| l.own_scrub_ops(plan, at, ty));
        }
        self.own_scrub_ops(plan, at, ty)
    }

    // @sace-calls own_guarded
    // @sace-calls own_word
    // @sace-calls own_release
    // @sace-calls rt_named_helper
    // @sace-calls zero_bytes
    /// The steps of `plan` in order over the value at `at`.
    fn own_scrub_ops(&mut self, plan: &ScrubOpPlan, at: &OwnAt, ty: &MirType) -> Result<(), WasmError> {
        for op in &plan.ops {
            match op {
                ScrubOp::RuntimeScrub { symbol, at: path, guards } => {
                    // `sal_rt_own_scrub` is `void`; the handle-buffer marks return `0`.
                    let (helper, marks) = match rt_named_helper(symbol) {
                        _ if *symbol == "sal_rt_own_scrub" => (OWN_SCRUB, false),
                        Some(helper) => (helper, true),
                        None => return self.fail(format!("`{symbol}` scrubs a heap buffer WebAssembly 1.0 does not lower yet")),
                    };
                    self.own_guarded(at, guards, |l| {
                        l.own_word(at, path);
                        l.code.call_internal(helper);
                        if marks {
                            l.code.drop_();
                        }
                        Ok(())
                    })?;
                }
                ScrubOp::OwnDrop => self.own_release(at, ty),
                ScrubOp::VolatileZero { offset, bytes, .. } => {
                    if let OwnAt::Mem(loc) = at {
                        self.zero_bytes(&loc.add_offset(*offset), *bytes);
                    }
                }
            }
        }
        Ok(())
    }

    // @sace-calls zeroing_scrub
    // @sace-calls own_scrub
    /// The dead staging slot at `loc` held a `ty` value qualified `qual`: zero its secret bytes.
    pub(super) fn own_staging_scrub(&mut self, loc: &MemLoc, ty: &MirType, qual: &SecretQual) -> Result<(), WasmError> {
        match zeroing_scrub(self.mir, ty, qual) {
            Some(plan) => self.own_scrub(&plan, &OwnAt::Mem(loc.clone()), ty),
            None => Ok(()),
        }
    }

    // @sace-calls push_loc_base
    /// Pushes the `i64` word at `path` of the value at `at` (box payload words through
    /// `sal_rt_own_get_word`).
    fn own_word(&mut self, at: &OwnAt, path: &[u32]) {
        let (first, boxed) = path.split_first().map_or((0, &[][..]), |(f, rest)| (*f, rest));
        match at {
            OwnAt::Mem(loc) => {
                let off = self.push_loc_base(loc, first);
                self.code.load_val(I64, off);
            }
            OwnAt::Word(h) => self.code.local_get(*h),
        }
        for off in boxed {
            self.code.i64_const(i64::from(off / 8));
            self.code.call_internal(OWN_GET_WORD);
        }
    }

    // @sace-calls own_word
    // @sace-calls push_loc_base
    /// Pushes the `i32` flag "`guard` holds" for the value at `at`.
    fn own_guard(&mut self, at: &OwnAt, guard: &ScrubGuard) {
        let (path, bytes, tag) = match guard {
            ScrubGuard::Live(path) => {
                self.own_word(at, path);
                self.code.op(0x50);
                self.code.op(0x45);
                return;
            }
            ScrubGuard::Tag { at: path, bytes, tag } => (path, *bytes, *tag),
        };
        if let (OwnAt::Mem(loc), [off]) = (at, path.as_slice()) {
            let base = self.push_loc_base(loc, *off);
            self.code.wasm_load_mem(I64, bytes, base);
        } else {
            let off = path.last().copied().unwrap_or(0);
            let word_at: Vec<u32> = path.iter().take(path.len().saturating_sub(1)).copied().chain([off & !7]).collect();
            self.own_word(at, &word_at);
            self.code.i64_const(i64::from((off % 8) * 8));
            self.code.op(0x88); // i64.shr_u
            self.code.i64_const(if bytes >= 8 { -1 } else { (1_i64 << (bytes * 8)) - 1 });
            self.code.op(0x83); // i64.and
        }
        self.code.i64_const(tag);
        self.code.op(0x51);
    }

    // @sace-calls own_guard
    /// Runs `body` inside one `if` per guard, in order (a later guard reads only once the
    /// earlier ones hold).
    fn own_guarded(&mut self, at: &OwnAt, guards: &[ScrubGuard], body: impl FnOnce(&mut Self) -> Result<(), WasmError>) -> Result<(), WasmError> {
        for guard in guards {
            self.own_guard(at, guard);
            self.code.if_void();
        }
        body(self)?;
        for _ in guards {
            self.code.end();
        }
        Ok(())
    }
}
