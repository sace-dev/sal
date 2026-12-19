//! The `sal prove` pipeline over one `FIR` module: the property pre-filter refutes broken laws
//! first, Tier 0 discharges what intervals can, the SMT stage (when solvers are configured)
//! takes the rest, and every remaining obligation is unknown. A site the pre-filter saw trap
//! but an engine claims proved is an internal soundness error.

use crate::obligation::{Obligation, ObligationVerdict, OwnerKind, enumerate_obligations};
use crate::prefilter::{PREFILTER_BUDGET, PREFILTER_CASES, PrefilterFinding, PrefilterLaw, prefilter_verdicts, run_prefilter_laws};
use crate::report::{ObligationResult, ProveReport};
use crate::smt_stage::{SmtConfig, smt_stage};
use crate::tier0::{tier0_fn, tier0_law};
use crate::TrustLevel;
use sal_mir::fir::{FirModule, SiteId};
use sal_prop::CaseExecutor;
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

/// Tuning of one prove run.
#[derive(Debug, Clone)]
pub struct ProveOptions {
    pub prefilter_cases: u32,
    pub prefilter_budget: Duration,
    /// The SMT stage (`None`: Tier 0 and the pre-filter only).
    pub smt: Option<SmtConfig>,
}

impl Default for ProveOptions {
    fn default() -> Self {
        Self { prefilter_cases: PREFILTER_CASES, prefilter_budget: PREFILTER_BUDGET, smt: None }
    }
}

/// What to prove: a `FIR` module, what could not be lowered, and the pre-filter laws.
#[derive(Debug, Clone, Copy)]
pub struct ProveInput<'a> {
    pub fir: &'a FirModule,
    pub skipped: &'a [(String, String)],
    pub laws: &'a [PrefilterLaw],
}

/// Sites of every function and law Tier 0 proves, by owner.
#[must_use]
pub fn tier0_module(fir: &FirModule) -> BTreeMap<String, BTreeSet<SiteId>> {
    let fns = fir.functions.iter().map(|f| (f.name.clone(), tier0_fn(fir, f)));
    let laws = fir.laws.iter().map(|l| (l.name.clone(), tier0_law(fir, l)));
    fns.chain(laws).collect()
}

/// Verdicts so far, by obligation id (`None`: still open).
/// Verdicts by obligation id.
pub type Verdicts = BTreeMap<String, ObligationVerdict>;

/// Fills open obligations with Tier 0 proofs.
pub(crate) fn engine_apply_tier0(obligations: &[Obligation], tier0: &BTreeMap<String, BTreeSet<SiteId>>, verdicts: &mut Verdicts) {
    for o in obligations {
        if !verdicts.contains_key(&o.id()) && tier0.get(&o.owner).is_some_and(|s| s.contains(&o.site.id)) {
            verdicts.insert(o.id(), ObligationVerdict::Proved(TrustLevel::Tier0));
        }
    }
}

/// Soundness tripwire: a site some engine proved that a concrete pre-filter run trapped.
pub(crate) fn engine_tripwire(pre: &Verdicts, verdicts: &Verdicts, report: &mut ProveReport) {
    for (id, v) in pre {
        if let (ObligationVerdict::Refuted { .. }, Some(ObligationVerdict::Proved(t))) = (v, verdicts.get(id)) {
            report.soundness_errors.push(format!("`{id}` was proved ({}) but the pre-filter trapped it", t.as_str()));
        }
    }
}

// @sace-calls prefilter_failure_text
/// Law failures the pre-filter found that refute none of the law's own obligations (and a
/// note for every law whose harness could not run: that is never a counterexample).
pub(crate) fn engine_law_failures(obligations: &[Obligation], findings: &BTreeMap<String, PrefilterFinding>, pre: &Verdicts, report: &mut ProveReport) {
    for (law, finding) in findings {
        if let PrefilterFinding::Unavailable(e) = finding {
            report.notes.push(format!("law `{law}` was not pre-filtered (harness error: {e})"));
        }
        let PrefilterFinding::Failed(cx) = finding else { continue };
        let pinned = obligations.iter().any(|o| o.kind == OwnerKind::Law && &o.owner == law && pre.get(&o.id()).is_some_and(ObligationVerdict::is_refuted));
        if !pinned {
            report.failures.push(format!("law `{law}` fails: {}", crate::prefilter::prefilter_failure_text(cx)));
        }
    }
}

/// The report rows of `obligations` (open ones are unknown with `why`).
pub(crate) fn engine_results(obligations: Vec<Obligation>, mut verdicts: Verdicts, cached: &BTreeSet<String>, why: &str) -> Vec<ObligationResult> {
    obligations
        .into_iter()
        .map(|o| {
            let id = o.id();
            let verdict = verdicts.remove(&id).unwrap_or_else(|| ObligationVerdict::Unknown(why.to_string()));
            ObligationResult { cached: cached.contains(&id), obligation: o, verdict }
        })
        .collect()
}

// @sace-calls prove_module_cached
/// Pre-filter (when `exec` is given), Tier 0, then the SMT stage over every obligation of
/// `input`.
#[must_use]
pub fn prove_module(input: ProveInput<'_>, exec: Option<&mut dyn CaseExecutor>, opts: &ProveOptions) -> ProveReport {
    prove_module_cached(input, &Verdicts::new(), exec, opts)
}

// @sace-calls run_prefilter_laws
// @sace-calls prefilter_verdicts
// @sace-calls tier0_module
// @sace-calls engine_apply_tier0
// @sace-calls smt_stage
// @sace-calls engine_tripwire
// @sace-calls engine_law_failures
// @sace-calls engine_results
// @sace-calls annotate_report
/// [`prove_module`] reusing `known` verdicts (from the proof cache): their obligations are not
/// proved again, and laws whose obligations are all known are not pre-filtered. A known
/// proof the pre-filter contradicts is still a soundness error.
#[must_use]
pub fn prove_module_cached(input: ProveInput<'_>, known: &Verdicts, mut exec: Option<&mut dyn CaseExecutor>, opts: &ProveOptions) -> ProveReport {
    // A JIT case cannot be interrupted by the between-case budget. Even one
    // sampled UInt64 bound can require 2^64 iterations. Leave these laws to proof.
    fn iterates(e: &sal_mir::fir::FirExpr) -> bool {
        use sal_mir::fir::FirExpr as E;
        match e {
            E::While { .. } | E::Forall { .. } | E::Exists { .. } => true,
            E::ForRange { start, end, init, invariants, body, .. } =>
                !invariants.is_empty() || iterates(start) || iterates(end) || init.iter().any(iterates) || iterates(body),
            E::Let { value: a, body: b, .. } | E::With { base: a, value: b, .. } | E::Check { cond: a, then: b, .. } =>
                iterates(a) || iterates(b),
            E::Ite { cond, then_e, else_e } => iterates(cond) || iterates(then_e) || iterates(else_e),
            E::Match { scrutinee, arms } => iterates(scrutinee) || arms.iter().any(|a| iterates(&a.body)),
            E::Ctor { fields, .. } => fields.iter().any(|(_, x)| iterates(x)),
            E::Field { base, .. } | E::Ret(base) => iterates(base),
            E::Tuple(xs) | E::Array(xs) | E::Prim { args: xs, .. } | E::Call { args: xs, .. } | E::Requires { args: xs, .. } =>
                xs.iter().any(iterates),
            E::Lit(_) | E::Var(_) | E::Default(_) => false,
        }
    }
    let bounded_case = |l: &&PrefilterLaw| {
        let Some(law) = input.fir.laws.iter().find(|law| law.name == l.name) else { return false };
        let mut seen = BTreeSet::new();
        let mut calls = Vec::new();
        for c in law.requires.iter().chain(&law.ensures) {
            if iterates(&c.body) { return false; }
            sal_mir::facts::fir_callees(&c.body, &mut calls);
        }
        while let Some(name) = calls.pop() {
            if !seen.insert(name.clone()) { continue; }
            if let Some(f) = input.fir.function(&name) {
                for e in std::iter::once(&f.body).chain(f.requires.iter().chain(&f.ensures).map(|c| &c.body)) {
                    if iterates(e) { return false; }
                    sal_mir::facts::fir_callees(e, &mut calls);
                }
            }
        }
        true
    };
    let start = Instant::now();
    let obligations = enumerate_obligations(input.fir);
    let open_law = |l: &&PrefilterLaw| obligations.iter().any(|o| o.owner == l.name && !known.contains_key(&o.id()));
    let laws: Vec<PrefilterLaw> = input.laws.iter().filter(open_law).filter(bounded_case).cloned().collect();
    let findings = exec.as_deref_mut().map(|e| run_prefilter_laws(e, &laws, opts.prefilter_cases, opts.prefilter_budget)).unwrap_or_default();
    let pre = prefilter_verdicts(input.fir, &obligations, &findings);
    let mut report = ProveReport { skipped: input.skipped.to_vec(), ..ProveReport::default() };
    engine_law_failures(&obligations, &findings, &pre, &mut report);
    let mut verdicts = known.clone();
    engine_apply_tier0(&obligations, &tier0_module(input.fir), &mut verdicts);
    let mut why = "not proved by tier0 (no SMT solver run)";
    if let Some(cfg) = opts.smt.as_ref().filter(|c| !c.engines.is_empty()) {
        let open: Vec<&Obligation> = obligations.iter().filter(|o| !verdicts.contains_key(&o.id())).collect();
        for (id, v) in smt_stage(input.fir, &open, cfg, input.laws, exec.as_mut().map(|e| &mut **e as &mut dyn CaseExecutor), &mut report) {
            verdicts.entry(id).or_insert(v);
        }
        why = "no SMT verdict";
    }
    engine_tripwire(&pre, &verdicts, &mut report);
    let mut cached: BTreeSet<String> = known.keys().cloned().collect();
    for (id, v) in pre {
        if v.is_refuted() || verdicts.get(&id).is_none_or(|x| x.proved_at().is_none()) {
            cached.remove(&id);
            verdicts.insert(id, v);
        }
    }
    report.results = engine_results(obligations, verdicts, &cached, why);
    crate::hints::annotate_report(input.fir, opts.smt.as_ref().is_some_and(|c| !c.engines.is_empty()), &mut report);
    report.micros = start.elapsed().as_micros();
    report
}
