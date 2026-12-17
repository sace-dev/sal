//! Per-site goals of `sal prove --lean`: obligations narrower than a whole-function `noFault`,
//! so one unprovable check never hides the provable ones (every goal is its own theorem, and
//! a goal counts only when all of its theorems are kernel-checked):
//!
//! Every goal function is synthesized as `$SalProof::f::$sal_..` (the `$` keeps it apart from a
//! user function `f::sal_..` and its theorems) and every theorem is named by
//! [`lean_proof_name`], so nothing here can collide with (or be shadowed by) a user name.
//!
//! * `f.requires_<i>_wf` — `requires` clause `i` never faults, given clauses `0..i`;
//! * `f::sal_site<s>` — `f` with every check but the `requires` call site `s` removed never
//!   faults (every run of `f` reaching `s` is a run of it), for functions without loops;
//! * for a `requires` call site, or an arithmetic, cast, shift, rotate or bounds check, `s`
//!   inside a spine `for` loop of `f`, over a candidate invariant
//!   `I(i, state, init)` (conjuncts: callee `requires` clauses on loop-carried values, and
//!   `leaf <= leaf_init + (i - start)` counter bounds): **base** `f::sal_loop<n>_base<k>`
//!   (conjunct `k` holds on entry), **step** `f::sal_loop<n>_step` ensures `k` (one iteration
//!   from `I` re-establishes conjunct `k` for `i + 1`), and **site** `f::sal_loop<n>_site<s>`
//!   (one isolated iteration from `I` never faults). `s` is proved only when the site theorem
//!   and the base and step theorems of every kept conjunct are proved in the same run; the
//!   prover drops conjuncts whose base or step fails and retries (Houdini), never weakening a
//!   goal below that rule.

#![forbid(unsafe_code)]

#[path = "lean_fir.rs"]
pub(in crate::emit::lean) mod lean_fir;

#[path = "lean_goal_loop.rs"]
mod lean_goal_loop;

use super::super::{EmitError, LeanEmitted, lean_fn_defs};
use super::{LeanObligation, lean_binders, lean_fn_obligations, lean_push_theorem, lean_unfold_set};
use crate::emit::lean::lean_expr::lean_callees;
use crate::emit::lean::lean_names::{LEAN_PROOF_NS, LeanFir, lean_proof_name, lean_ref};
use lean_fir::{fir_binders, fir_cut_after, fir_has_loop, fir_isolate, fir_slice, fir_spine_loops};
use lean_goal_loop::lean_loop_goals;
use sal_mir::fir::{FirBind, FirClause, FirCmp, FirExpr, FirFn, FirPrim, FirType, FirVar, SiteId, SiteKind, SitePart};
use std::collections::{BTreeMap, BTreeSet};

/// What one `sal prove --lean` round emits.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanGoalPlan {
    /// Also emit the whole-function obligations of [`super::lean_obligations`].
    pub standard: bool,
    /// Emit the `requires` well-definedness goals.
    pub requires_wf: bool,
    /// Functions whose `requires` call sites outside loops get isolated goals.
    pub isolate: BTreeSet<String>,
    /// Loops (`"<fn>#loop<n>"`) to emit; `None`: every loop with a site a loop goal covers.
    pub loops: Option<BTreeSet<String>>,
    /// Candidate conjuncts dropped so far, per loop.
    pub dropped: BTreeMap<String, BTreeSet<usize>>,
    /// Standard theorems known to have failed in an earlier round (omitted so callers avoid sorryAx).
    pub skip_theorems: BTreeSet<String>,
}

/// One goal: every site in `sites` of `owner` is proved when every theorem is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanGoal {
    pub owner: String,
    pub sites: Vec<SiteId>,
    pub theorems: Vec<String>,
    /// The loop whose invariant the goal assumes (its conjuncts must all be proved too).
    pub loop_key: Option<String>,
}

/// The base and step theorems of each kept conjunct of a loop's candidate invariant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanLoopCandidates {
    pub key: String,
    pub conjuncts: Vec<(usize, Vec<String>)>,
}

/// The goals of one round.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanGoalSet {
    pub goals: Vec<LeanGoal>,
    /// Optional, independent proofs of membership in 0..=255.
    pub byte_goals: Vec<LeanGoal>,
    pub loops: Vec<LeanLoopCandidates>,
}

/// A synthesized function and the theorem suffixes of it to emit.
struct Synth {
    f: FirFn,
    keep: Vec<String>,
}

/// Fresh variables above every variable of a function.
struct Fresh(u32);

impl Fresh {
    fn bind(&mut self, ty: &FirType, hint: String) -> FirBind {
        self.0 += 1;
        FirBind { var: FirVar(self.0), ty: ty.clone(), hint }
    }
}

// @sace-calls fir_spine_loops
// @sace-calls lean_requires_wf
// @sace-calls lean_isolated_sites
// @sace-calls lean_loop_goals
// @sace-calls lean_fn_defs
// @sace-calls lean_fn_obligations
// @sace-calls lean_push_theorem
// @sace-calls lean_proof_name
/// Appends the goals `plan` selects for `fns` to `out`, recording theorems and goals.
pub(in crate::emit::lean) fn lean_goal_items(fir: &LeanFir<'_>, fns: &[&FirFn], plan: &LeanGoalPlan, out: &mut String, emitted: &mut LeanEmitted) -> Result<LeanGoalSet, EmitError> {
    let mut set = LeanGoalSet::default();
    let mut synth = Vec::new();
    out.push_str("-- ── per-site goals (`sal prove --lean`) ──\n\n");
    for f in fns {
        if fir.fn_has_target_overrides(&f.name) {
            let _ = std::fmt::Write::write_fmt(out, format_args!("attribute [local irreducible] {}\n\n", lean_ref(fir, &f.name)));
        }
    }
    for f in fns {
        if plan.requires_wf {
            for (o, sites) in lean_requires_wf(fir, f)? {
                lean_push_theorem(&o, out, emitted);
                set.goals.push(LeanGoal { owner: f.name.clone(), sites, theorems: vec![o.name], loop_key: None });
            }
        }
        if super::super::lean_expr::lean_loop::exiting(&f.body) {
            continue;
        }
        if plan.isolate.contains(&f.name) {
            lean_isolated_sites(f, &mut synth, &mut set);
        }
        for (n, (lp, scope)) in fir_spine_loops(&f.body).into_iter().enumerate() {
            let key = format!("{}#loop{n}", f.name);
            if plan.loops.as_ref().is_none_or(|l| l.contains(&key)) {
                let dropped = plan.dropped.get(&key).cloned().unwrap_or_default();
                lean_loop_goals(fir, f, (n, &key), (lp, &scope), &dropped, &mut synth, &mut set);
            }
        }
    }
    let mut fir2 = fir.fir.clone();
    fir2.functions.extend(synth.iter().map(|s| s.f.clone()));
    let fir2 = LeanFir { fir: &fir2, ns: fir.ns };
    for s in &synth {
        lean_fn_defs(&fir2, &s.f, out)?;
    }
    for s in &synth {
        for o in lean_fn_obligations(&fir2, &s.f, true, false)? {
            if s.keep.iter().any(|k| o.name == lean_proof_name(&s.f.name, k)) {
                lean_push_theorem(&o, out, emitted);
            }
        }
    }
    Ok(set)
}

// @sace-calls bind
// @sace-calls lean_binders
// @sace-calls lean_callees
// @sace-calls lean_ref
// @sace-calls lean_proof_name
// @sace-calls lean_unfold_set
// @sace-calls closure_quantified
// @sace-calls expr_quantified
/// `f.requires_<i>_wf` for every clause with sites of its own, and the sites it covers.
fn lean_requires_wf(fir: &LeanFir<'_>, f: &FirFn) -> Result<Vec<(LeanObligation, Vec<SiteId>)>, EmitError> {
    let params: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    let (binders, args, cases) = lean_binders(fir, &params)?;
    let name = lean_ref(fir, &f.name);
    let mut out = Vec::new();
    for c in &f.requires {
        let sites: Vec<SiteId> = f.sites.iter().filter(|s| s.part == SitePart::Requires(c.index)).map(|s| s.id).collect();
        if sites.is_empty() {
            continue;
        }
        let before: Vec<&FirClause> = f.requires.iter().filter(|d| d.index < c.index).collect();
        let hyps = before.iter().map(|d| format!("{name}.requires_{} {args}", d.index)).collect();
        let mut roots = BTreeSet::new();
        before.iter().for_each(|d| lean_callees(&d.body, &mut roots));
        lean_callees(&c.body, &mut roots);
        let extra: Vec<String> = before.iter().chain(std::iter::once(&c)).map(|d| format!("{name}.requires_{}", d.index)).collect();
        let call = format!("{name}.requires_{}{}", c.index, if args.is_empty() { String::new() } else { format!(" {args}") });
        let quantified = super::closure_quantified(fir, &roots)
            || before.iter().chain(std::iter::once(&c)).any(|d| super::expr_quantified(&d.body));
        let (unfold, opaque_override) = lean_unfold_set(fir, None, roots, &extra);
        let o = LeanObligation {
            name: lean_proof_name(&f.name, &format!("requires_{}_wf", c.index)),
            binders: binders.clone(),
            hyps,
            stmt: format!("∀ «$e», {call} ≠ .error «$e»"),
            intro: "intro «$e»; ",
            cases: cases.clone(),
            calls: Vec::new(),
            range_index: None,
            loop_index: None,
            quantified,
            partial_loop: false,
            opaque_override,
            induct: None,
            target: None,
            unfold,
        };
        out.push((o, sites));
    }
    Ok(out)
}

// @sace-calls fir_has_loop
// @sace-calls fir_isolate
// @sace-calls fir_cut_after
// @sace-calls fir_slice
// @sace-calls fir_binders
// @sace-calls lean_proof_name
/// `f::sal_site<s>` for each slice access or `requires` site `s` in the body of `f`: the body cut after
/// `s` and sliced to what `s` reads, when that leaves no loop (loop sites get loop goals).
fn lean_isolated_sites(f: &FirFn, synth: &mut Vec<Synth>, set: &mut LeanGoalSet) {
    let mut spine = Vec::new();
    fir_binders(&f.body, &mut spine);
    let spine: BTreeSet<FirVar> = spine.into_iter().collect();
    // The cutoff must still return the full edit ABI, even though only
    // noFault (not the dummy result) is used by the certificate.
    let mut result = vec![FirExpr::Default(f.ret.clone())];
    result.extend(f.params.iter().filter(|p| p.edit).map(|p| FirExpr::Var(p.bind.var)));
    let dummy = if result.len() == 1 { result.remove(0) } else { FirExpr::Tuple(result) };
    for s in f.sites.iter().filter(|s| matches!(s.kind, SiteKind::Requires | SiteKind::SliceBounds) && s.part == SitePart::Body) {
        let cut = fir_cut_after(&fir_isolate(&f.body, s.id), s.id, &dummy);
        let (body, _) = fir_slice(&cut, Some(s.id), &spine);
        if fir_has_loop(&body) {
            continue;
        }
        let g = FirFn { name: format!("{LEAN_PROOF_NS}::{}::$sal_site{}", f.name, s.id.0), ensures: Vec::new(), body, sites: Vec::new(), ..f.clone() };
        let theorem = lean_proof_name(&g.name, "noFault");
        synth.push(Synth { f: g, keep: vec!["noFault".to_string()] });
        set.goals.push(LeanGoal { owner: f.name.clone(), sites: vec![s.id], theorems: vec![theorem], loop_key: None });
    }
}

/// `a op b` at width `w`.
fn lean_cmp(op: FirCmp, w: sal_core::numeric::IntWidth, a: FirExpr, b: FirExpr) -> FirExpr {
    FirExpr::Prim { op: FirPrim::Cmp(op, Some(w)), args: vec![a, b] }
}

/// A clause of the synthesized function with parameters `params`.
fn lean_clause(index: u32, params: &[FirBind], body: FirExpr) -> FirClause {
    FirClause { index, site: None, params: params.to_vec(), body }
}
