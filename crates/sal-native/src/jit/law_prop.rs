//! Native `law` property harnesses used by `sal test`: every law is lowered by
//! [`sal_mir::mir::props::lower_law_harnesses_to_mir`] into one
//! `__sal_law_prop_<law>(words: Array<Int, N>) returns Int` function, JIT-compiled once, and
//! then called per generated input with the runtime reset in between. A trap inside the law
//! (overflow, division by zero, a callee contract, ...) is reported with its `TRAP_*` code.

use super::driver::mir_error;
use super::{JitBuildState, JitError, WordCall};
use super::CompiledModule;
use sal_core::ast::{BinOp, Expr, Item, LawClause, LawDecl, Module, UnaryOp, qualify};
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
    /// `(qualified law, bounded parameters)` for every law with simple `requires` bounds.
    bounds: Vec<(String, Vec<(String, RequiresBounds)>)>,
    compile_micros: u128,
}

/// Inclusive integer bounds that a law's `requires` clauses put on one parameter (`x >= lo`,
/// `x < hi`, `lo <= x`, `x == c`, `x != c`, joined by `and`), used to steer generation.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RequiresBounds {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
    /// Values a `x != c` clause rules out.
    pub excluded: Vec<i128>,
}

/// An integer literal, possibly negated or cast.
fn law_const_int(e: &Expr) -> Option<i128> {
    match e {
        Expr::IntLit(v, _) => Some(*v),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => law_const_int(expr)?.checked_neg(),
        Expr::Cast { expr, .. } => law_const_int(expr),
        _ => None,
    }
}

/// `c <op> x` as `x <op'> c`.
const fn law_flip_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

// @sace-calls law_const_int
// @sace-calls law_flip_cmp
/// Records the bound of every `param <op> const` / `const <op> param` conjunct of `e`.
fn law_bound_conjuncts(expr: &Expr, params: &[String], out: &mut Vec<(String, RequiresBounds)>) {
    let Expr::Binary { op, lhs, rhs, .. } = expr else { return };
    if *op == BinOp::And {
        law_bound_conjuncts(lhs, params, out);
        law_bound_conjuncts(rhs, params, out);
        return;
    }
    let (name, value, op) = match (&**lhs, &**rhs) {
        (Expr::Var(var, _), other) if law_const_int(other).is_some() => (var, law_const_int(other), *op),
        (other, Expr::Var(var, _)) => (var, law_const_int(other), law_flip_cmp(*op)),
        _ => return,
    };
    let (Some(value), true) = (value, params.contains(name)) else { return };
    let (lo, hi) = match op {
        BinOp::Ge => (Some(value), None),
        BinOp::Gt => (value.checked_add(1), None),
        BinOp::Le => (None, Some(value)),
        BinOp::Lt => (None, value.checked_sub(1)),
        BinOp::Eq => (Some(value), Some(value)),
        BinOp::Ne => (None, None),
        _ => return,
    };
    let at = out.iter().position(|(known, _)| known == name).unwrap_or_else(|| {
        out.push((name.clone(), RequiresBounds::default()));
        out.len() - 1
    });
    let Some((_, bound)) = out.get_mut(at) else { return };
    bound.lo = bound.lo.max(lo);
    bound.hi = match (bound.hi, hi) {
        (Some(old), Some(new)) => Some(old.min(new)),
        (old, new) => old.or(new),
    };
    if op == BinOp::Ne {
        bound.excluded.push(value);
    }
}

// @sace-calls law_bound_conjuncts
/// The `requires` bounds of `law`'s parameters (a parameter shadowed by a `let` is dropped).
fn law_requires_bounds(law: &LawDecl) -> Vec<(String, RequiresBounds)> {
    let mut visible: Vec<String> = law.params.iter().map(|p| p.name.clone()).collect();
    let mut out = Vec::new();
    for clause in &law.clauses {
        match clause {
            LawClause::Requires(e, _) => law_bound_conjuncts(e, &visible, &mut out),
            LawClause::Let { name, .. } => visible.retain(|p| p != name),
            LawClause::Ensures(..) => {}
        }
    }
    out
}

// @sace-calls lower_law_harnesses_to_mir
// @sace-calls law_requires_bounds
// @sace-calls mir_error
// @sace-calls prepare
// @sace-calls finish
/// Lower and JIT-compile the property harness of every `law` in `sal_mod` (declaration order).
///
/// # Errors
/// Returns [`JitError`] if lowering or native compilation fails.
pub fn compile_law_harnesses_native(sal_mod: &Module) -> Result<LawHarnessModule, JitError> {
    let start = Instant::now();
    let sal_mod = sal_core::resolve_module_for_target_cow(sal_mod, sal_core::TargetId::Native);
    let (mir, entries) = lower_law_harnesses_to_mir(&sal_mod).map_err(mir_error)?;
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
    let bounds = sal_mod.items.iter().filter_map(|item| match item {
        Item::Law(l) => Some((qualify(&l.namespace, &l.name), law_requires_bounds(l))),
        _ => None,
    });
    let bounds = bounds.filter(|(_, b)| !b.is_empty()).collect();
    Ok(LawHarnessModule { compiled, entries, bounds, compile_micros: start.elapsed().as_micros() })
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

    /// The simple `requires` bounds of law `law` (qualified name), one entry per bounded parameter.
    #[must_use]
    pub fn requires_bounds(&self, law: &str) -> &[(String, RequiresBounds)] {
        self.bounds.iter().find(|(n, _)| n == law).map_or(&[], |(_, b)| b.as_slice())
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
