//! `sal prove --lean`: kernel-checks a module's obligations with per-theorem isolation. Every
//! round extracts the (pruned) `FIR` to one Lean file and runs `lean` once; a theorem counts
//! only when [`lean_check_run`] accepts it: no Lean error in its lines or outside every theorem,
//! present in the kernel environment as a theorem, and depending on nothing outside `propext`,
//! `Classical.choice` and `Quot.sound`. So a failing theorem never hides the others and never
//! counts, and neither does a timed-out one or a user `def` of the same name. Round 1 checks the
//! whole-function obligations, `requires` well-definedness and the loop goals; later rounds
//! give loop-free functions whose `noFault` failed per-site goals and retry loops whose
//! candidate invariant lost conjuncts (Houdini: a site under a loop counts only from a round
//! in which every kept conjunct's base and step theorem was proved too).

use crate::lean_check::lean_check_run;
use crate::lean_cmd::{LEAN_STD_AXIOMS, lean_namespace};
use sal_codegen::emit::{LeanEmitOptions, LeanGoalPlan, emit_lean_goals, lean_proof_name};
use sal_mir::facts::fir_callees;
use sal_mir::fir::{FirModule, SiteId, SiteKind, SitePart};
use std::collections::{BTreeMap, BTreeSet};

/// Lean runs per `sal prove --lean` (one extraction each).
const LEAN_MAX_ROUNDS: usize = 4;

/// What the Lean rounds proved.
#[derive(Debug, Default)]
pub(crate) struct LeanProveOutcome {
    /// Whole-function theorems proved (relative to the namespace).
    pub theorems: Vec<String>,
    /// Sites proved by per-site goals.
    pub sites: BTreeSet<(String, SiteId)>,
    pub bytes: BTreeSet<(String, SiteId)>,
    /// Functions and laws the Lean extraction rejects (left unproved).
    pub unsupported: Vec<String>,
    pub rounds: usize,
    pub ms: u128,
}

/// `fir` without the functions and laws that reach a function it lacks (one `FIR` v1 cannot
/// lower): those cannot be extracted, but everything else still can.
pub(crate) fn lean_prune_fir(fir: &FirModule) -> FirModule {
    let mut out = fir.clone();
    loop {
        let names: BTreeSet<String> = out.functions.iter().map(|f| f.name.clone()).collect();
        let complete = |exprs: &mut dyn Iterator<Item = &sal_mir::fir::FirExpr>| {
            let mut callees = Vec::new();
            exprs.for_each(|e| fir_callees(e, &mut callees));
            callees.iter().all(|c| names.contains(c) || c.starts_with("__sal_eq_"))
        };
        let before = out.functions.len() + out.laws.len();
        out.functions.retain(|f| complete(&mut std::iter::once(&f.body).chain(f.requires.iter().chain(&f.ensures).map(|c| &c.body))));
        out.laws.retain(|l| complete(&mut l.requires.iter().chain(&l.ensures).map(|c| &c.body)));
        if out.functions.len() + out.laws.len() == before {
            return out;
        }
    }
}

/// `fir` restricted to the functions `todo` names and every function they reach, with no laws.
fn lean_closure(fir: &FirModule, mut todo: Vec<String>) -> FirModule {
    let mut keep = BTreeSet::new();
    while let Some(name) = todo.pop() {
        if let Some(f) = fir.function(&name)
            && keep.insert(name)
        {
            std::iter::once(&f.body).chain(f.requires.iter().chain(&f.ensures).map(|c| &c.body)).for_each(|e| fir_callees(e, &mut todo));
        }
    }
    FirModule { functions: fir.functions.iter().filter(|f| keep.contains(&f.name)).cloned().collect(), laws: Vec::new(), ..fir.clone() }
}

// @sace-calls lean_prune_fir
// @sace-calls lean_closure
// @sace-calls emit_lean_goals
/// `fir` (pruned, see [`lean_prune_fir`]) without the functions and laws the Lean extraction
/// rejects (each probed with what it reaches), and their names: one unsupported function
/// never keeps the rest of the module from being proved.
fn lean_prune_unsupported(fir: &FirModule, opts: &LeanEmitOptions) -> (FirModule, Vec<String>) {
    let plan = LeanGoalPlan { standard: true, ..LeanGoalPlan::default() };
    let fir = lean_prune_fir(fir);
    if emit_lean_goals(&fir, opts, &plan).is_ok() {
        return (fir, Vec::new());
    }
    let rejects = |m: &FirModule| emit_lean_goals(m, opts, &plan).is_err();
    let mut bad: BTreeSet<String> = BTreeSet::new();
    for f in &fir.functions {
        if rejects(&lean_closure(&fir, vec![f.name.clone()])) {
            bad.insert(f.name.clone());
        }
    }
    for l in &fir.laws {
        let mut roots = Vec::new();
        l.requires.iter().chain(&l.ensures).for_each(|c| fir_callees(&c.body, &mut roots));
        let mut m = lean_closure(&fir, roots);
        m.laws.push(l.clone());
        if rejects(&m) {
            bad.insert(l.name.clone());
        }
    }
    let mut out = fir.clone();
    out.functions.retain(|f| !bad.contains(&f.name));
    out.laws.retain(|l| !bad.contains(&l.name));
    (lean_prune_fir(&out), bad.into_iter().collect())
}

// @sace-calls lean_isolate_next
// @sace-calls lean_prune_unsupported
// @sace-calls lean_namespace
// @sace-calls lean_check_run
// @sace-calls emit_lean_goals
/// Proves what the Lean kernel can of `fir` (see the module docs).
pub(crate) fn lean_prove_isolated(fir: &FirModule, input: &str, timeout: Option<std::time::Duration>) -> Result<LeanProveOutcome, String> {
    let ns = lean_namespace(input);
    let opts = LeanEmitOptions { namespace: ns.clone(), source: input.to_string(), ..LeanEmitOptions::default() };
    let (fir, unsupported) = lean_prune_unsupported(fir, &opts);
    let mut plan = LeanGoalPlan { standard: true, requires_wf: true, ..LeanGoalPlan::default() };
    let mut out = LeanProveOutcome { unsupported, ..LeanProveOutcome::default() };
    for _ in 0..LEAN_MAX_ROUNDS {
        // A goal the extraction rejects costs only the goals: round 1 falls back to the
        // whole-function obligations, a later round ends the search.
        let (emitted, set) = match emit_lean_goals(&fir, &opts, &plan) {
            Ok(x) => x,
            Err(_) if plan.standard => emit_lean_goals(&fir, &opts, &LeanGoalPlan { standard: true, ..LeanGoalPlan::default() }).map_err(|e| e.to_string())?,
            Err(_) => break,
        };
        let run = lean_check_run(&emitted, "prove-lean", &LEAN_STD_AXIOMS, timeout)?;
        let proved: BTreeSet<String> = run.accepted.into_keys().collect();
        out.rounds += 1;
        out.ms += run.ms;
        let mut unstable = BTreeSet::new();
        for l in &set.loops {
            let failed: Vec<usize> = l.conjuncts.iter().filter(|(_, ts)| !ts.iter().all(|t| proved.contains(t))).map(|(k, _)| *k).collect();
            if !failed.is_empty() {
                plan.dropped.entry(l.key.clone()).or_default().extend(failed);
                unstable.insert(l.key.clone());
            }
        }
        for g in &set.byte_goals {
            if g.loop_key.as_ref().is_some_and(|k| !unstable.contains(k)) && g.theorems.iter().all(|t| proved.contains(t)) {
                out.bytes.extend(g.sites.iter().map(|s| (g.owner.clone(), *s)));
            }
        }
        for g in &set.goals {
            let stable = g.loop_key.as_ref().is_none_or(|k| !unstable.contains(k));
            if stable && g.theorems.iter().all(|t| proved.contains(t)) {
                out.sites.extend(g.sites.iter().map(|s| (g.owner.clone(), *s)));
            }
        }
        let isolate: BTreeSet<String> = if plan.standard {
            out.theorems = emitted.theorems.iter().filter(|t| proved.contains(*t) && !set.goals.iter().any(|g| g.theorems.contains(t))).cloned().collect();
            lean_isolate_next(&fir, &emitted.theorems, &proved, &out.sites)
        } else {
            BTreeSet::new()
        };
        if unstable.is_empty() && isolate.is_empty() {
            break;
        }
        plan = LeanGoalPlan { standard: false, requires_wf: false, isolate, loops: Some(unstable), dropped: plan.dropped };
    }
    Ok(out)
}

/// Functions whose `noFault` theorem failed and that still have unproved bounds or `requires`
/// call sites: they get isolated per-site goals next round.
// @sace-calls lean_proof_name
fn lean_isolate_next(fir: &FirModule, emitted: &[String], proved: &BTreeSet<String>, sites: &BTreeSet<(String, SiteId)>) -> BTreeSet<String> {
    // Retry only an actual failed noFault theorem. Total loop proofs must
    // remain atomic even if the loop contains individually safe stores.
    let owners: BTreeMap<_, _> = fir.functions.iter().map(|f| (lean_proof_name(&f.name, "noFault"), f)).collect();
    emitted.iter()
        .filter(|name| !proved.contains(*name))
        .filter_map(|name| owners.get(name))
        .filter(|f| f.sites.iter().any(|s| {
            matches!(s.kind, SiteKind::Requires | SiteKind::SliceBounds)
                && s.part == SitePart::Body && !sites.contains(&(f.name.clone(), s.id))
        }))
        .map(|f| f.name.clone())
        .collect()
}
