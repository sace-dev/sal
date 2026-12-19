//! SAL-level diagnostics for Lean tactic failures (`sal prove --lean`, `sal emit lean --prove`).
//!
//! `lean --json` reports in `SalCheck.lean` lines and tactic names. [`lean_diag_collect`] maps
//! every theorem Lean rejected back to the SAL owner and clause it proves: first from the
//! structured [`LeanTheoremTarget`] and per-site / loop goal sets the emitter records, then from
//! the theorem's name. [`lean_diag_render`] names the owner, the failing clause, its SAL
//! `line:col` and an actionable hint in SAL terms, and keeps the raw tactic error on a compact
//! secondary `lean:` line so nothing is lost.

use crate::lean_check::LeanRun;
use sal_codegen::emit::{LeanEmitted, LeanGoalSet, LeanTheoremTarget, lean_proof_name};
use sal_mir::fir::{FirModule, ObligationSite, SiteId, SitePart};
use sal_prove::{ObligationVerdict, ProveReport, TrustLevel};
use std::collections::{BTreeMap, BTreeSet};

/// Most Lean diagnostics one `sal prove --lean` report lists.
const LEAN_DIAG_MAX: usize = 20;

/// What a rejected Lean theorem proves, in SAL terms.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum LeanClause {
    /// The function's body checks (`noFault`).
    Body,
    /// Well-definedness of own `requires` clause `i`.
    Requires(u32),
    /// Own `ensures` clause `i` (of a function or a `law`).
    Ensures(u32),
    /// Conjunct `k` of a loop's invariant (`key`: `<owner>#loop<n>`).
    LoopInvariant(String, usize),
    /// Total correctness of a function with annotated loops (invariants, then `ensures`).
    Total,
    /// Per-site goals of these body sites.
    Sites(Vec<SiteId>),
    /// A helper lemma of the owner.
    Helper,
}

impl LeanClause {
    /// Human description (`ensures clause 0`, `loop invariant (conjunct 1)`, ...).
    pub(crate) fn describe(&self) -> String {
        match self {
            Self::Body => "body checks (noFault)".to_string(),
            Self::Requires(i) => format!("requires clause {i}"),
            Self::Ensures(i) => format!("ensures clause {i}"),
            Self::LoopInvariant(_, k) => format!("loop invariant (conjunct {k})"),
            Self::Total => "loop invariants and ensures (total correctness)".to_string(),
            Self::Sites(s) => format!("body checks {}", s.iter().map(|x| format!("s{}", x.0)).collect::<Vec<_>>().join(", ")),
            Self::Helper => "helper lemma".to_string(),
        }
    }
}

/// One theorem Lean rejected, mapped back to SAL.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LeanFailure {
    /// The theorem (relative to the Lean namespace).
    pub theorem: String,
    /// The SAL function or `law` it belongs to (`None`: not attributable).
    pub owner: Option<String>,
    pub clause: LeanClause,
    /// The raw rejection (`line <n>: <first line of the Lean error>`, or a kernel-check reason).
    pub raw: String,
}

/// The clause index after `tag` in a theorem name (`ensures_3_holds` -> 3).
fn lean_diag_index(theorem: &str, tag: &str) -> Option<u32> {
    let rest = &theorem[theorem.find(tag)? + tag.len()..];
    rest.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

// @sace-calls lean_diag_index
/// The owner and clause of `theorem`: from the emitter's structured target, then the goal set
/// of its round, then its name (`fir` resolves the owner).
pub(crate) fn lean_diag_classify(emitted: &LeanEmitted, set: Option<&LeanGoalSet>, fir: Option<&FirModule>, theorem: &str) -> (Option<String>, LeanClause) {
    if let Some(t) = emitted.targets.get(theorem) {
        let clause = match t {
            LeanTheoremTarget::FnTotal(_) => LeanClause::Total,
            LeanTheoremTarget::FnNoFault(_) => LeanClause::Body,
            LeanTheoremTarget::FnEnsures(_, i) | LeanTheoremTarget::LawEnsures(_, i) => LeanClause::Ensures(*i),
        };
        return (Some(t.owner().to_string()), clause);
    }
    if let Some(set) = set {
        if let Some(g) = set.goals.iter().chain(&set.byte_goals).find(|g| g.theorems.iter().any(|t| t == theorem)) {
            return (Some(g.owner.clone()), LeanClause::Sites(g.sites.clone()));
        }
        for l in &set.loops {
            if let Some((k, _)) = l.conjuncts.iter().find(|(_, ts)| ts.iter().any(|t| t == theorem)) {
                let owner = l.key.split_once("#loop").map(|(o, _)| o.to_string());
                return (owner, LeanClause::LoopInvariant(l.key.clone(), *k));
            }
        }
    }
    let owners = fir.into_iter().flat_map(|m| m.functions.iter().map(|f| f.name.as_str()).chain(m.laws.iter().map(|l| l.name.as_str())));
    let owner = owners.filter(|o| theorem.starts_with(&format!("{}.", lean_proof_name(o, "")))).max_by_key(|o| o.len()).map(str::to_string);
    let clause = if let Some(i) = lean_diag_index(theorem, "ensures_") {
        LeanClause::Ensures(i)
    } else if let Some(i) = lean_diag_index(theorem, "requires_") {
        LeanClause::Requires(i)
    } else if theorem.ends_with(".noFault") {
        LeanClause::Body
    } else if theorem.contains("$total") {
        LeanClause::Total
    } else {
        LeanClause::Helper
    };
    (owner, clause)
}

// @sace-calls lean_diag_classify
/// Records the theorems of one checked round: each rejected one (mapped to SAL), and each
/// accepted one clears an earlier rejection of the same theorem.
pub(crate) fn lean_diag_collect(emitted: &LeanEmitted, set: &LeanGoalSet, fir: &FirModule, run: &LeanRun, out: &mut BTreeMap<String, LeanFailure>) {
    for t in run.accepted.keys() {
        out.remove(t);
    }
    for (t, why) in &run.rejected {
        let (owner, clause) = lean_diag_classify(emitted, Some(set), Some(fir), t);
        out.insert(t.clone(), LeanFailure { theorem: t.clone(), owner, clause, raw: why.clone() });
    }
}

/// The tactic that failed in `raw`, and the SAL hint for it.
pub(crate) fn lean_diag_tactic(raw: &str) -> (&'static str, &'static str) {
    let lower = raw.to_ascii_lowercase();
    if lower.contains("omega") {
        ("omega could not prove the goal", "`omega` only decides linear integer arithmetic: add a `requires` bound on the inputs, avoid non-linear terms (`x * y`, `/` or `%` by a variable), or state a loop invariant that bounds the loop state")
    } else if lower.contains("heartbeat") || lower.contains("deterministic timeout") {
        ("the proof ran out of heartbeats", "split the function into smaller helpers with their own `ensures` contracts so each proof stays small")
    } else if lower.contains("simp") {
        ("`simp` failed", "the expression did not simplify under the current lemmas and specs: move it into a helper function with an `ensures` contract, or state the missing fact as a `requires` clause or loop invariant")
    } else if lower.contains("unsolved goals") {
        ("unsolved goals", "the clause may not hold for every input: add a `requires` bound, a loop invariant, or an `ensures` contract on the helpers it calls (`sal prove` with SMT can search for a counterexample)")
    } else if lower.contains("failed to synthesize") {
        ("failed to synthesize an instance", "the clause uses a type or operation the Lean extraction cannot decide: simplify its types or move it into a helper function")
    } else if lower.contains("timed out") {
        ("Lean timed out", "raise `--timeout-ms`, or split the function into smaller helpers with `ensures` contracts")
    } else {
        ("Lean could not prove it", "add `requires` bounds, loop invariants or helper `ensures` contracts; `sal prove` with SMT can search for a counterexample")
    }
}

/// `raw` as a compact `SalCheck.lean` reference (`line 12: msg` -> `SalCheck.lean:12: msg`).
fn lean_diag_raw(raw: &str) -> String {
    match raw.strip_prefix("line ").and_then(|r| r.split_once(": ")) {
        Some((n, msg)) if n.chars().all(|c| c.is_ascii_digit()) => format!("SalCheck.lean:{n}: {}", msg.trim_end_matches(':')),
        _ => raw.trim_end_matches(':').to_string(),
    }
}

// @sace-calls lean_diag_tactic
// @sace-calls lean_diag_raw
// @sace-calls describe
/// The SAL diagnostic of `f` (`at`: its SAL `file:line:col`, when known): one headline naming
/// the owner, clause, location and failed tactic, the SAL hint, and the raw `lean:` line.
pub(crate) fn lean_diag_render(f: &LeanFailure, at: Option<&str>) -> String {
    let (tactic, hint) = lean_diag_tactic(&f.raw);
    let owner = f.owner.as_deref().map_or_else(|| format!("theorem `{}`", f.theorem), |o| format!("`{o}`"));
    let at = at.map_or_else(String::new, |a| format!(" at {a}"));
    format!("LEAN FAILED   {owner} {}{at}: {tactic}\n    hint: {hint}\n    lean: {} (theorem `{}`)", f.clause.describe(), lean_diag_raw(&f.raw), f.theorem)
}

// @sace-calls lean_diag_classify
// @sace-calls lean_diag_tactic
// @sace-calls describe
/// The SAL lines under a `theorem `t`: <why>` rejection of `sal emit lean --prove`.
pub(crate) fn lean_diag_brief(emitted: &LeanEmitted, theorem: &str, raw: &str) -> String {
    let (owner, clause) = lean_diag_classify(emitted, None, None, theorem);
    let (tactic, hint) = lean_diag_tactic(raw);
    let owner = owner.map_or_else(String::new, |o| format!("`{o}` "));
    format!("    sal: {owner}{}: {tactic}\n    hint: {hint}", clause.describe())
}

/// `true` when some obligation `clause` of `owner` proves is still open in `report` (anything
/// but a kernel proof: `--lean` was asked for).
fn lean_diag_open(fir: &FirModule, report: &ProveReport, owner: &str, clause: &LeanClause) -> bool {
    let covers = |s: &ObligationSite| match clause {
        LeanClause::Body => s.part == SitePart::Body,
        LeanClause::Requires(i) => s.part == SitePart::Requires(*i),
        LeanClause::Ensures(i) => s.part == SitePart::Ensures(*i),
        LeanClause::Sites(ids) => ids.contains(&s.id),
        LeanClause::LoopInvariant(..) | LeanClause::Total => true,
        LeanClause::Helper => false,
    };
    let sites = fir.function(owner).map(|f| &f.sites).or_else(|| fir.law(owner).map(|l| &l.sites));
    let open: BTreeSet<String> = sites.into_iter().flatten().filter(|s| covers(s)).map(|s| format!("{owner}#s{}", s.id.0)).collect();
    report.results.iter().any(|r| open.contains(&r.obligation.id()) && r.verdict != ObligationVerdict::Proved(TrustLevel::Kernel))
}

// @sace-calls lean_diag_open
// @sace-calls lean_diag_render
// @sace-calls describe
/// The diagnostics of `failures` whose obligations `report` still has open, one per owner and
/// clause and at most [`LEAN_DIAG_MAX`]; `locate(owner, clause)` is the SAL `file:line:col`.
pub(crate) fn lean_diag_report(fir: &FirModule, failures: &BTreeMap<String, LeanFailure>, report: &ProveReport, locate: &dyn Fn(&str, &LeanClause) -> Option<String>) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for f in failures.values() {
        let Some(owner) = f.owner.as_deref() else { continue };
        if out.len() == LEAN_DIAG_MAX || !lean_diag_open(fir, report, owner, &f.clause) || !seen.insert((owner.to_string(), f.clause.describe())) {
            continue;
        }
        out.push(lean_diag_render(f, locate(owner, &f.clause).as_deref()));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn emitted() -> LeanEmitted {
        let mut e = LeanEmitted::default();
        e.targets.insert("«$SalProof».bump.ensures_0_holds".into(), LeanTheoremTarget::FnEnsures("bump".into(), 0));
        e.targets.insert("«$SalProof».bump.noFault".into(), LeanTheoremTarget::FnNoFault("bump".into()));
        e
    }

    #[test]
    fn omega_failure_names_the_ensures_clause_and_a_bounds_hint() {
        let (owner, clause) = lean_diag_classify(&emitted(), None, None, "«$SalProof».bump.ensures_0_holds");
        assert_eq!((owner.as_deref(), &clause), (Some("bump"), &LeanClause::Ensures(0)));
        let f = LeanFailure { theorem: "«$SalProof».bump.ensures_0_holds".into(), owner, clause, raw: "line 1264: omega could not prove the goal:".into() };
        let text = lean_diag_render(&f, Some("demo.sal:3:3"));
        assert!(text.starts_with("LEAN FAILED   `bump` ensures clause 0 at demo.sal:3:3: omega could not prove the goal"), "{text}");
        assert!(text.contains("hint: `omega` only decides linear integer arithmetic: add a `requires` bound"), "{text}");
        assert!(text.contains("lean: SalCheck.lean:1264: omega could not prove the goal (theorem"), "{text}");
    }

    #[test]
    fn simp_failure_names_the_body_and_a_simplification_hint() {
        let (owner, clause) = lean_diag_classify(&emitted(), None, None, "«$SalProof».bump.noFault");
        let f = LeanFailure { theorem: "«$SalProof».bump.noFault".into(), owner, clause, raw: "line 77: Tactic 'simp' failed".into() };
        let text = lean_diag_render(&f, Some("demo.sal:1:1"));
        assert!(text.starts_with("LEAN FAILED   `bump` body checks (noFault) at demo.sal:1:1: `simp` failed"), "{text}");
        assert!(text.contains("hint: the expression did not simplify"), "{text}");
        assert!(text.contains("lean: SalCheck.lean:77: Tactic 'simp' failed"), "{text}");
    }

    #[test]
    fn names_fall_back_to_clause_indices_and_heartbeat_hints() {
        let (owner, clause) = lean_diag_classify(&LeanEmitted::default(), None, None, "«$SalProof».f.requires_2_wf");
        assert_eq!((owner, clause), (None, LeanClause::Requires(2)));
        assert_eq!(lean_diag_tactic("line 9: (deterministic) timeout, maximum number of heartbeats (400000)").0, "the proof ran out of heartbeats");
        assert_eq!(lean_diag_tactic("line 9: unsolved goals").0, "unsolved goals");
        assert_eq!(lean_diag_tactic("line 9: failed to synthesize Decidable").0, "failed to synthesize an instance");
        let brief = lean_diag_brief(&emitted(), "«$SalProof».bump.ensures_0_holds", "line 3: omega could not prove the goal:");
        assert_eq!(brief.lines().next(), Some("    sal: `bump` ensures clause 0: omega could not prove the goal"));
    }
}
