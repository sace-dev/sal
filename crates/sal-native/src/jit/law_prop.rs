//! Native `law` property harnesses used by `sal test`: every law is lowered by
//! [`sal_mir::mir::props::lower_law_harnesses_to_mir`] into one
//! `__sal_law_prop_<law>(words: Array<Int, N>) returns Int` function, JIT-compiled once, and
//! then called per generated input with the runtime reset in between. A trap inside the law
//! (overflow, division by zero, a callee contract, ...) is reported with its `TRAP_*` code.

use super::driver::mir_error;
use super::{JitBuildState, JitError, WordCall};
use super::CompiledModule;
use sal_core::ast::Module;
use sal_mir::mir::props::{
    LAW_PROP_DISCARD, LAW_PROP_FAIL_BASE, LAW_PROP_PASS, LawHarness, LawHarnessEntry, lower_law_harnesses_to_mir,
};
use std::time::Instant;

/// Result of one law harness call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LawCallOutcome {
    /// Every `ensures` clause held.
    Pass,
    /// A `requires` clause was false.
    Discard,
    /// `ensures` clause `i` (declaration order, from `0`) was false.
    EnsuresFalse(u32),
    /// Evaluating the law trapped with this `TRAP_*` code.
    Trapped(u8),
    /// The case consumed its loop iteration budget; no verdict was reached.
    BudgetExceeded,
}

/// JIT-compiled harnesses of every law of a module.
pub struct LawHarnessModule {
    compiled: Option<CompiledModule>,
    entries: Vec<LawHarnessEntry>,
    compile_micros: u128,
}

// @sace-calls lower_law_harnesses_to_mir
// @sace-calls mir_error
// @sace-calls prepare
// @sace-calls finish
/// Lower and JIT-compile the property harness of every `law` in `sal_mod` (declaration order).
///
/// # Errors
/// Returns [`JitError`] if lowering or native compilation fails.
pub fn compile_law_harnesses_native(sal_mod: &Module) -> Result<LawHarnessModule, JitError> {
    let start = Instant::now();
    let (mir, entries) = lower_law_harnesses_to_mir(sal_mod).map_err(mir_error)?;
    let compiled = if mir.functions.is_empty() {
        None
    } else {
        use cranelift_codegen::ir::{AbiParam, types};
        use cranelift_module::{Linkage, Module as _};
        let mut build = JitBuildState::prepare(mir)?;
        // Only property modules declare this import. Ordinary JIT and AOT loops are unchanged.
        let mut sig = build.jit_module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(types::I64));
        build.jit_module.declare_function("$sal_law_step", Linkage::Import, &sig)
            .map_err(|e| JitError::Module(e.to_string()))?;
        Some(build.finish(start)?)
    };
    Ok(LawHarnessModule { compiled, entries, compile_micros: start.elapsed().as_micros() })
}

impl LawHarnessModule {
    /// One entry per law, in declaration order.
    #[must_use]
    pub fn entries(&self) -> &[LawHarnessEntry] {
        &self.entries
    }

    /// The harness of the law with qualified name `law`.
    #[must_use]
    pub fn harness(&self, law: &str) -> Option<&LawHarness> {
        self.entries.iter().find_map(|e| match e {
            LawHarnessEntry::Ready(h) if h.law == law => Some(h),
            _ => None,
        })
    }

    /// Lowering + native compilation time.
    #[must_use]
    pub const fn compile_micros(&self) -> u128 {
        self.compile_micros
    }

    // @sace-calls reset_runtime_state
    // @sace-calls call_word_array
    // @sace-calls word_array_len
    /// Run `harness` on one input of exactly `harness.words` words, on a freshly reset runtime.
    ///
    /// # Errors
    /// Returns [`JitError`] for a wrong word count, a missing harness, or an unexpected result.
    pub fn run(&self, harness: &LawHarness, words: &[i64]) -> Result<LawCallOutcome, JitError> {
        if words.len() != harness.words {
            return Err(JitError::ArityMismatch { name: harness.law.clone(), expected: harness.words, actual: words.len() });
        }
        let compiled = self.compiled.as_ref().ok_or_else(|| JitError::FunctionNotFound(harness.function.clone()))?;
        crate::runtime::reset_runtime_state();
        let padded = [0i64];
        let words = if words.is_empty() { &padded[..] } else { words };
        if words.len() != harness.word_array_len() {
            let (expected, actual) = (harness.word_array_len(), words.len());
            return Err(JitError::ArityMismatch { name: harness.law.clone(), expected, actual });
        }
        law_step(100_000);
        match compiled.call_word_array(&harness.function, words)? {
            WordCall::Trapped(u8::MAX) => Ok(LawCallOutcome::BudgetExceeded),
            WordCall::Trapped(code) => Ok(LawCallOutcome::Trapped(code)),
            WordCall::Returned(LAW_PROP_PASS) => Ok(LawCallOutcome::Pass),
            WordCall::Returned(LAW_PROP_DISCARD) => Ok(LawCallOutcome::Discard),
            WordCall::Returned(n) if n >= LAW_PROP_FAIL_BASE => {
                Ok(LawCallOutcome::EnsuresFalse(u32::try_from(n - LAW_PROP_FAIL_BASE).unwrap_or(u32::MAX)))
            }
            WordCall::Returned(n) => Err(JitError::RuntimeTrap {
                name: harness.law.clone(),
                message: format!("law harness returned unexpected code {n}"),
            }),
        }
    }
}

/// Shared across nested loops and callees on the thread executing a single case.
/// A positive argument refills the budget; a zero argument consumes a step.
pub(super) extern "C" fn law_step(refill: i64) -> i64 {
    thread_local! {
        static REMAINING: std::cell::Cell<i64> = const { std::cell::Cell::new(0) };
    }
    REMAINING.with(|left| {
        if refill > 0 {
            left.set(refill);
        } else if left.get() == 0 {
            return 1;
        } else {
            left.set(left.get() - 1);
        }
        0
    })
}
