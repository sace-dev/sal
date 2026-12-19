//! `sal prove --lean`: kernel-checks a module's obligations with per-theorem isolation. Every
//! round extracts the (pruned) `FIR` to one Lean file and runs `lean` once; a theorem counts
//! only when [`lean_check_run`] accepts it: no Lean error in its lines or outside every theorem,
//! present in the kernel environment as a theorem, and depending on nothing outside `propext`,
//! `Classical.choice` and `Quot.sound`. So a failing theorem never hides the others and never
//! counts, and neither does a timed-out one or a user `def` of the same name. Round 1 checks the
//! whole-function obligations, `requires` well-definedness and the loop goals; later rounds
//! give loop-free functions whose `noFault` failed per-site goals and retry loops whose
//! candidate invariant lost conjuncts (Houdini: a site under a loop counts only from a round
//! in which every kept conjunct's base and step theorem was proved too). A module whose first
//! Lean run fails (a timeout) is halved by roots and each half proved on its own, and a later
//! failed round keeps what earlier rounds proved.

use crate::lean_check::lean_check_run;
use crate::lean_cmd::{LEAN_STD_AXIOMS, lean_namespace};
use sal_codegen::emit::{LeanEmitOptions, LeanGoalPlan, LeanTheoremTarget, emit_lean_goals, lean_proof_name};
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
    /// What the proved theorems discharge (as the emitter recorded it, see [`LeanTheoremTarget`]).
    pub targets: BTreeSet<LeanTheoremTarget>,
    /// Sites proved by per-site goals.
    pub sites: BTreeSet<(String, SiteId)>,
    pub bytes: BTreeSet<(String, SiteId)>,
    /// Functions and laws the Lean extraction rejects (left unproved).
    pub unsupported: Vec<String>,
    /// Theorems Lean rejected (and no later round accepted), mapped to SAL (see [`crate::lean_diag`]).
    pub failures: BTreeMap<String, crate::lean_diag::LeanFailure>,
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
pub(crate) fn lean_prune_unsupported(fir: &FirModule, opts: &LeanEmitOptions) -> (FirModule, Vec<String>) {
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

/// Times `sal prove --lean` may halve a module whose Lean run fails (times out).
const LEAN_SPLIT_DEPTH: u32 = 2;

/// Proves what the Lean kernel can of `fir` (see the module docs).
// @sace-calls lean_prove_split
pub(crate) fn lean_prove_isolated(fir: &FirModule, input: &str, timeout: Option<std::time::Duration>) -> Result<LeanProveOutcome, String> {
    lean_prove_split(fir, input, timeout, LEAN_SPLIT_DEPTH)
}

// @sace-calls lean_prove_rounds
// @sace-calls lean_closure
/// [`lean_prove_rounds`]; when its first Lean run fails (a timeout), each half of the module's
/// roots (functions nothing calls, and laws) is proved on its own with what it reaches, so
/// one slow theorem never discards the kernel results of independent ones.
fn lean_prove_split(fir: &FirModule, input: &str, timeout: Option<std::time::Duration>, depth: u32) -> Result<LeanProveOutcome, String> {
    let err = match lean_prove_rounds(fir, input, timeout) {
        Ok(o) => return Ok(o),
        Err(e) => e,
    };
    let mut called = Vec::new();
    for f in &fir.functions {
        std::iter::once(&f.body).chain(f.requires.iter().chain(&f.ensures).map(|c| &c.body)).for_each(|e| fir_callees(e, &mut called));
    }
    let roots: Vec<(bool, &str)> = fir.functions.iter().filter(|f| !called.contains(&f.name)).map(|f| (false, f.name.as_str()))
        .chain(fir.laws.iter().map(|l| (true, l.name.as_str()))).collect();
    if depth == 0 || roots.len() < 2 {
        return Err(err);
    }
    let half = |part: &[(bool, &str)]| {
        let (mut todo, mut laws) = (Vec::new(), Vec::new());
        for (law, name) in part {
            match fir.law(name) {
                Some(l) if *law => {
                    l.requires.iter().chain(&l.ensures).for_each(|c| fir_callees(&c.body, &mut todo));
                    laws.push(l.clone());
                }
                _ => todo.push((*name).to_string()),
            }
        }
        FirModule { laws, ..lean_closure(fir, todo) }
    };
    let (mut out, mut any) = (LeanProveOutcome::default(), false);
    for part in [&roots[..roots.len() / 2], &roots[roots.len() / 2..]] {
        let Ok(o) = lean_prove_split(&half(part), input, timeout, depth - 1) else { continue };
        any = true;
        out.theorems.extend(o.theorems);
        out.targets.extend(o.targets);
        out.sites.extend(o.sites);
        out.bytes.extend(o.bytes);
        out.unsupported.extend(o.unsupported);
        out.failures.extend(o.failures);
        out.rounds += o.rounds;
        out.ms += o.ms;
    }
    out.theorems.sort();
    out.theorems.dedup();
    out.unsupported.sort();
    out.unsupported.dedup();
    if any { Ok(out) } else { Err(err) }
}

/// The Lean rounds of [`lean_prove_isolated`] over the whole of `fir`: a failed later round
/// keeps what earlier rounds proved.
// @sace-calls lean_isolate_next
// @sace-calls lean_prune_unsupported
// @sace-calls lean_namespace
// @sace-calls lean_check_run
// @sace-calls emit_lean_goals
// @sace-calls lean_partial_skip
// @sace-calls lean_diag_collect
fn lean_prove_rounds(fir: &FirModule, input: &str, timeout: Option<std::time::Duration>) -> Result<LeanProveOutcome, String> {
    let ns = lean_namespace(input);
    let opts = LeanEmitOptions { namespace: ns.clone(), source: input.to_string(), ..LeanEmitOptions::default() };
    let (fir, unsupported) = lean_prune_unsupported(fir, &opts);
    let mut plan = LeanGoalPlan { standard: true, requires_wf: true, ..LeanGoalPlan::default() };
    let mut out = LeanProveOutcome { unsupported, ..LeanProveOutcome::default() };
    let mut accepted_std = BTreeSet::new();
    let mut targets: BTreeMap<String, LeanTheoremTarget> = BTreeMap::new();
    let mut skip_theorems = BTreeSet::new();
    for _ in 0..LEAN_MAX_ROUNDS {
        // A goal the extraction rejects costs only the goals: round 1 falls back to the
        // whole-function obligations, a later round ends the search.
        let (emitted, set) = match emit_lean_goals(&fir, &opts, &plan) {
            Ok(x) => x,
            Err(_) if plan.standard => emit_lean_goals(&fir, &opts, &LeanGoalPlan { standard: true, skip_theorems: skip_theorems.clone(), ..LeanGoalPlan::default() }).map_err(|e| e.to_string())?,
            Err(_) => break,
        };
        let run = match lean_check_run(&emitted, "prove-lean", &LEAN_STD_AXIOMS, timeout) {
            Ok(run) => run,
            Err(e) if out.rounds == 0 => return Err(e),
            Err(_) => break,
        };
        crate::lean_diag::lean_diag_collect(&emitted, &set, &fir, &run, &mut out.failures);
        let proved: BTreeSet<String> = run.accepted.into_keys().collect();
        targets.extend(emitted.targets.iter().filter(|(t, _)| proved.contains(*t)).map(|(t, x)| (t.clone(), x.clone())));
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
        let (retry_callers, isolate) = if plan.standard {
            let goal_thms: BTreeSet<&str> = set.goals.iter().chain(&set.byte_goals).flat_map(|g| g.theorems.iter().map(String::as_str)).collect();
            let std_emitted: Vec<String> = emitted.theorems.iter().filter(|t| !goal_thms.contains(t.as_str())).cloned().collect();
            accepted_std.extend(std_emitted.iter().filter(|t| proved.contains(*t)).cloned());
            out.theorems = accepted_std.iter().cloned().collect();
            out.targets = accepted_std.iter().filter_map(|t| targets.get(t)).cloned().collect();
            let callers = lean_partial_skip(&fir, &std_emitted, &accepted_std, &mut skip_theorems);
            let iso = lean_isolate_next(&fir, &emitted.theorems, &proved, &out.sites);
            (callers, iso)
        } else {
            (BTreeSet::new(), BTreeSet::new())
        };
        let retry_std = !retry_callers.is_empty();
        if !retry_std && unstable.is_empty() && isolate.is_empty() {
            break;
        }
        let mut retry_loops = unstable;
        for l in &set.loops {
            if let Some((owner, _)) = l.key.split_once("#loop") && retry_callers.contains(owner) {
                plan.dropped.remove(&l.key);
                retry_loops.insert(l.key.clone());
            }
        }
        plan = LeanGoalPlan { standard: retry_std, requires_wf: false, isolate, loops: Some(retry_loops), dropped: plan.dropped, skip_theorems: skip_theorems.clone() };
    }
    Ok(out)
}

/// Identifies bottom-most partial callees (functions that proved at least one standard theorem
/// and failed at least one) so transitive callers can retry without inheriting `sorryAx`,
/// while skipping unrelated failed theorems to avoid re-running them.
// @sace-calls lean_proof_name
fn lean_partial_skip(fir: &FirModule, std_emitted: &[String], accepted: &BTreeSet<String>, skip: &mut BTreeSet<String>) -> BTreeSet<String> {
    let mut partial: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for f in &fir.functions {
        let prefix = format!("{}.", lean_proof_name(&f.name, ""));
        let (mut any_ok, mut failed) = (false, Vec::new());
        for t in std_emitted {
            if t.starts_with(&prefix) {
                if accepted.contains(t) { any_ok = true; } else { failed.push(t.clone()); }
            }
        }
        if any_ok && !failed.is_empty() {
            partial.insert(f.name.as_str(), failed);
        }
    }
    if partial.is_empty() { return BTreeSet::new(); }
    let mut added = BTreeSet::new();
    for (fname, failed) in &partial {
        let Some(f) = fir.function(fname) else { continue };
        let mut callees = Vec::new();
        fir_callees(&f.body, &mut callees);
        if callees.iter().all(|c| !partial.contains_key(c.as_str())) {
            skip.extend(failed.iter().cloned());
            added.insert((*fname).to_string());
        }
    }
    if added.is_empty() { return BTreeSet::new(); }
    let mut callers = BTreeSet::new();
    let mut frontier = added;
    while !frontier.is_empty() {
        let mut next = BTreeSet::new();
        for f in &fir.functions {
            if callers.contains(&f.name) { continue; }
            let mut callees = Vec::new();
            fir_callees(&f.body, &mut callees);
            if callees.iter().any(|c| frontier.contains(c)) {
                callers.insert(f.name.clone());
                next.insert(f.name.clone());
            }
        }
        frontier = next;
    }
    let has_retry = fir.functions.iter().any(|f| {
        if !callers.contains(&f.name) { return false; }
        let prefix = format!("{}.", lean_proof_name(&f.name, ""));
        std_emitted.iter().any(|t| t.starts_with(&prefix) && !accepted.contains(t) && !skip.contains(t))
    });
    if !has_retry { return BTreeSet::new(); }
    for f in &fir.functions {
        if callers.contains(&f.name) { continue; }
        let prefix = format!("{}.", lean_proof_name(&f.name, ""));
        for t in std_emitted {
            if t.starts_with(&prefix) && !accepted.contains(t) {
                skip.insert(t.clone());
            }
        }
    }
    callers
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
