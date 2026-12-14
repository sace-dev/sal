//! The 5 ms fast-fail pre-filter: before any solver runs, every `law` is property-tested for
//! a few hundred inputs ([`sal_prop::run_prefilter`]) through a [`CaseExecutor`] (the
//! Cranelift JIT in `sal prove`). A failure is shrunk to a minimal SAL counterexample and
//! refutes the obligation it trips, so broken laws fail in milliseconds with no proof attempt.
//! A false `ensures` clause is reported exactly by the harness; a trap only by fault kind (it
//! may be inside a called helper), so a trap refutes a law site only when replaying the
//! counterexample on the `FIR` interpreter traps at that very site of the law.

use crate::interp::FirVal;
use crate::obligation::{Obligation, ObligationVerdict, OwnerKind};
use crate::replay::replay_fir;
use sal_mir::fir::{FaultKind, FirModule, SiteKind, SitePart};
use sal_prop::{CaseExecutor, Counterexample, ExecOutcome, PrefilterOutcome, PropLaw, PropShape, PropValue, format_sal_literal};
use std::collections::BTreeMap;
use std::time::Duration;

/// Default pre-filter case budget.
pub const PREFILTER_CASES: u32 = 256;

/// Default pre-filter wall-clock budget per law.
pub const PREFILTER_BUDGET: Duration = Duration::from_millis(5);

/// A law the pre-filter can run: its name and generatable parameter shapes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrefilterLaw {
    pub name: String,
    pub params: Vec<(String, PropShape)>,
}

/// What the pre-filter learned about one law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrefilterFinding {
    /// No counterexample (`exhausted`: the whole domain was checked).
    Clean { cases: u64, exhausted: bool },
    /// A shrunk counterexample.
    Failed(Box<Counterexample>),
}

/// Counterexample text: `a = 1, b = Rights(builtin: 0, custom: 0)`.
#[must_use]
pub fn prefilter_cx_text(cx: &Counterexample) -> String {
    cx.values.iter().map(|(n, v)| format!("{n} = {}", format_sal_literal(v))).collect::<Vec<_>>().join(", ")
}

/// Runs the pre-filter on every law in `laws`.
// @sace-calls run_prefilter
pub fn run_prefilter_laws(exec: &mut dyn CaseExecutor, laws: &[PrefilterLaw], cases: u32, budget: Duration) -> BTreeMap<String, PrefilterFinding> {
    let mut out = BTreeMap::new();
    for law in laws {
        let prop = PropLaw { name: &law.name, params: &law.params };
        let finding = match sal_prop::run_prefilter(exec, &prop, cases, budget) {
            PrefilterOutcome::Counterexample(cx) => PrefilterFinding::Failed(cx),
            PrefilterOutcome::NoCounterexample { cases, exhausted, .. } => PrefilterFinding::Clean { cases, exhausted },
        };
        out.insert(law.name.clone(), finding);
    }
    out
}

/// The fault a law harness trap code stands for.
fn prefilter_fault(code: u8) -> Option<FaultKind> {
    [FaultKind::Overflow, FaultKind::DivZero, FaultKind::Cast, FaultKind::Bounds, FaultKind::Contract, FaultKind::Assert]
        .into_iter()
        .find(|f| f.trap_code() == code)
}

/// The `FIR` value of a counterexample value (fields in declaration order).
fn prefilter_fir_val(v: &PropValue) -> FirVal {
    match v {
        PropValue::Unit => FirVal::Unit,
        PropValue::Bool(b) => FirVal::Bool(*b),
        PropValue::Int(x, w) => FirVal::Int(*x, *w),
        PropValue::Record(n, fs) => FirVal::Rec(n.clone(), fs.iter().map(|(_, v)| prefilter_fir_val(v)).collect()),
        PropValue::Choice(n, _, tag, fs) => FirVal::Choice(n.clone(), *tag, fs.iter().map(|(_, v)| prefilter_fir_val(v)).collect()),
        PropValue::Array(vs) | PropValue::Slice(vs) => FirVal::Array(vs.iter().map(prefilter_fir_val).collect()),
    }
}

// @sace-calls prefilter_cx_text
// @sace-calls prefilter_fault
/// How a law failed, for the report: the counterexample, plus the trap when the harness could
/// not pin it to an `ensures` clause.
#[must_use]
pub fn prefilter_failure_text(cx: &Counterexample) -> String {
    let text = prefilter_cx_text(cx);
    match cx.outcome {
        ExecOutcome::Fail { trap_code: Some(code), site_id: None } => {
            let fault = prefilter_fault(code).map_or_else(|| format!("trap code {code}"), |f| format!("{f:?}"));
            format!("{text} (traps: {fault}, not at a site of the law itself, e.g. inside a called helper)")
        }
        _ => text,
    }
}

// @sace-calls prefilter_cx_text
// @sace-calls prefilter_fault
// @sace-calls prefilter_fir_val
// @sace-calls replay_fir
/// Verdicts the pre-filter findings imply for `obligations` (by obligation id): a false
/// `ensures` clause refutes that clause's obligation; a trap refutes only the law site of that
/// fault kind the `FIR` replay of the counterexample traps at (owner and site checked). A trap
/// no replay pins to the law's own sites (one inside a callee) refutes nothing: its sites stay
/// open for Tier 0 / SMT / Lean, and the law failure is reported on its own.
#[must_use]
pub fn prefilter_verdicts(fir: &FirModule, obligations: &[Obligation], findings: &BTreeMap<String, PrefilterFinding>) -> BTreeMap<String, ObligationVerdict> {
    let mut out = BTreeMap::new();
    for (law, finding) in findings {
        let PrefilterFinding::Failed(cx) = finding else { continue };
        let mine = obligations.iter().filter(|o| o.kind == OwnerKind::Law && &o.owner == law);
        let refuted = ObligationVerdict::Refuted { counterexample: prefilter_cx_text(cx), replay_verified: true };
        let ExecOutcome::Fail { trap_code, site_id } = cx.outcome else { continue };
        match (trap_code.and_then(prefilter_fault), site_id) {
            (Some(FaultKind::Contract), Some(i)) => {
                let ens: Vec<&Obligation> = mine.filter(|o| o.site.kind == SiteKind::Ensures && o.site.part == SitePart::Ensures(i)).collect();
                if let [one] = ens.as_slice() {
                    out.insert(one.id(), refuted);
                }
            }
            (Some(f), None) => {
                let args: Vec<FirVal> = cx.values.iter().map(|(_, v)| prefilter_fir_val(v)).collect();
                for o in mine.filter(|o| o.site.kind != SiteKind::Ensures && o.fault() == f) {
                    if replay_fir(fir, law, &o.site, &args) == Some(true) {
                        out.insert(o.id(), refuted.clone());
                    }
                }
            }
            _ => {}
        }
    }
    out
}
