//! Loop goals of [`super`]: candidate invariants of a spine `for` loop and the base, step and
//! site functions whose theorems certify a `requires` call site, or an arithmetic, cast,
//! shift, rotate or bounds check, inside it.

#![forbid(unsafe_code)]

#[path = "lean_goal_fns.rs"]
mod lean_goal_fns;

use super::lean_fir::{fir_free_vars, fir_has_loop, fir_has_site, fir_inline_defs, fir_is_pure, fir_binders, fir_cut_after, fir_isolate, fir_max_var, fir_pure_defs, fir_slice};
use super::{Fresh, LeanGoal, LeanGoalSet, LeanLoopCandidates, Synth, lean_cmp};
use lean_goal_fns::lean_loop_fns;
use crate::emit::lean::lean_names::{LEAN_PROOF_NS, lean_proof_name};
use sal_mir::fir::{FirBind, FirCmp, FirExpr, FirFn, FirModule, FirPrim, FirType, FirVar, SiteKind, SitePart};
use std::collections::{BTreeMap, BTreeSet};

/// The parts of a `for` loop.
struct LeanLoop<'a> {
    var: &'a FirBind,
    start: &'a FirExpr,
    end: &'a FirExpr,
    state: &'a [FirBind],
    init: &'a [FirExpr],
    body: &'a FirExpr,
}

/// Every `requires` check (`callee`, clause, arguments) in `e`, outside nested loops.
fn lean_requires_nodes<'a>(e: &'a FirExpr, out: &mut Vec<(&'a str, u32, &'a [FirExpr])>) {
    match e {
        FirExpr::Requires { callee, clause, args } => out.push((callee, *clause, args)),
        FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } | FirExpr::ForRange { .. } => {}
        FirExpr::Let { value: a, body: b, .. } | FirExpr::Check { cond: a, then: b, .. } => {
            lean_requires_nodes(a, out);
            lean_requires_nodes(b, out);
        }
        FirExpr::Ite { cond, then_e, else_e } => [cond, then_e, else_e].into_iter().for_each(|x| lean_requires_nodes(x, out)),
        FirExpr::Match { scrutinee, arms } => {
            lean_requires_nodes(scrutinee, out);
            arms.iter().for_each(|a| lean_requires_nodes(&a.body, out));
        }
        FirExpr::Ret(x) => lean_requires_nodes(x, out),
        _ => {}
    }
}

// @sace-calls bind
// @sace-calls cand_pure_args
// @sace-calls lean_requires_nodes
// @sace-calls fir_pure_defs
// @sace-calls fir_inline_defs
// @sace-calls fir_free_vars
// @sace-calls fir_is_pure
// @sace-calls lean_cmp
/// Candidate conjuncts over the loop variable, state, initial state `s0` and `allowed` outer
/// variables: each callee `requires` clause checked in the body whose used arguments are pure
/// in those variables, then `leaf <= i - start` and `leaf <= leaf0 + (i - start)` for every
/// integer leaf of a state variable such a clause reads.
fn lean_loop_candidates(fir: &FirModule, lp: &LeanLoop<'_>, s0: &[FirBind], allowed: &BTreeSet<FirVar>) -> Vec<FirExpr> {
    let mut defs = BTreeMap::new();
    fir_pure_defs(lp.body, &mut defs);
    let mut nodes = Vec::new();
    lean_requires_nodes(lp.body, &mut nodes);
    let mut out: Vec<FirExpr> = Vec::new();
    let mut read = BTreeSet::new();
    for (callee, clause, args) in nodes {
        let Some(g) = fir.function(callee) else { continue };
        let Some(c) = g.requires.iter().find(|c| c.index == clause) else { continue };
        let mut used = BTreeSet::new();
        fir_free_vars(&c.body, &mut used);
        let args: Vec<FirExpr> = args
            .iter()
            .zip(c.params.iter().zip(&g.params))
            .map(|(a, (cp, gp))| if used.contains(&cp.var) { fir_inline_defs(a, &defs, 8) } else { FirExpr::Default(gp.bind.ty.clone()) })
            .collect();
        let mut fv = BTreeSet::new();
        args.iter().for_each(|a| fir_free_vars(a, &mut fv));
        let cand = FirExpr::Requires { callee: callee.to_string(), clause, args };
        if fv.is_subset(allowed) && cand_pure_args(&cand) && !out.contains(&cand) {
            read.extend(fv);
            out.push(cand);
        }
    }
    let FirType::Int(iw) = lp.var.ty else { return out };
    if !fir_is_pure(lp.start) {
        return out;
    }
    // `i - 0` is spelled `i`: simp rewrites it by a definitional step the kernel cannot replay.
    let delta = match lp.start {
        FirExpr::Lit(sal_mir::fir::FirLit::Int(0, _)) => FirExpr::Var(lp.var.var),
        start => FirExpr::Prim { op: FirPrim::Sub(iw), args: vec![FirExpr::Var(lp.var.var), start.clone()] },
    };
    for (b, b0) in lp.state.iter().zip(s0).filter(|(b, _)| read.contains(&b.var)) {
        let mut leaves: Vec<(FirExpr, FirExpr, sal_core::numeric::IntWidth)> = Vec::new();
        match &b.ty {
            FirType::Int(w) => leaves.push((FirExpr::Var(b.var), FirExpr::Var(b0.var), *w)),
            FirType::Record(r) => {
                for (f, t) in fir.records.get(r).map(|r| r.fields.as_slice()).unwrap_or_default() {
                    if let FirType::Int(w) = t {
                        let field = |v: FirVar| FirExpr::Field { base: Box::new(FirExpr::Var(v)), field: f.clone() };
                        leaves.push((field(b.var), field(b0.var), *w));
                    }
                }
            }
            _ => {}
        }
        for (leaf, leaf0, w) in leaves {
            let d = if w == iw { delta.clone() } else { FirExpr::Prim { op: FirPrim::Cast { from: iw, to: w }, args: vec![delta.clone()] } };
            out.push(lean_cmp(FirCmp::Le, w, leaf.clone(), d.clone()));
            out.push(lean_cmp(FirCmp::Le, w, leaf, FirExpr::Prim { op: FirPrim::Add(w), args: vec![leaf0, d] }));
        }
    }
    out
}

// @sace-calls fir_is_pure
/// Sites a loop goal certifies: `requires` call sites and the arithmetic, cast, shift, rotate
/// and bounds checks a backend can drop once proved (an isolated iteration from the invariant
/// never faulting there proves the check, whatever its kind).
pub(super) const fn lean_loop_site_kind(kind: SiteKind) -> bool {
    matches!(
        kind,
        SiteKind::Requires
            | SiteKind::AddOverflow
            | SiteKind::SubOverflow
            | SiteKind::MulOverflow
            | SiteKind::DivZero
            | SiteKind::DivOverflow
            | SiteKind::RemZero
            | SiteKind::RemOverflow
            | SiteKind::NegOverflow
            | SiteKind::CastOverflow
            | SiteKind::ShiftCount
            | SiteKind::RotateCount
            | SiteKind::ArrayBounds
            | SiteKind::SliceBounds
    )
}

/// `true` when every argument of a candidate `requires` check is pure.
fn cand_pure_args(e: &FirExpr) -> bool {
    matches!(e, FirExpr::Requires { args, .. } if args.iter().all(fir_is_pure))
}

// @sace-calls bind
// @sace-calls fir_is_pure
// @sace-calls fir_isolate
// @sace-calls lean_loop_candidates
// @sace-calls lean_loop_fns
// @sace-calls fir_free_vars
// @sace-calls fir_has_loop
// @sace-calls fir_has_site
// @sace-calls fir_max_var
// @sace-calls fir_binders
// @sace-calls fir_cut_after
// @sace-calls fir_slice
// @sace-calls lean_loop_site_kind
// @sace-calls lean_proof_name
// @sace-calls byte_cast_goal
// @sace-calls field_candidates
/// The goals of every [`lean_loop_site_kind`] site in spine loop `n` (`lp`, with `scope` bound
/// before it) of `f`, over the candidate conjuncts not in `dropped`.
pub(super) fn lean_loop_goals(
    fir: &FirModule,
    f: &FirFn,
    (n, key): (usize, &str),
    (lp, scope): (&FirExpr, &[FirBind]),
    dropped: &BTreeSet<usize>,
    synth: &mut Vec<Synth>,
    set: &mut LeanGoalSet,
) {
    let FirExpr::ForRange { var, start, end, state, init, body, .. } = lp else { return };
    let lp_parts = LeanLoop { var, start, end, state, init, body };
    let sites: Vec<_> = f.sites.iter().filter(|s| lean_loop_site_kind(s.kind) && s.part == SitePart::Body && fir_has_site(body, s.id)).collect();
    if sites.is_empty() || fir_has_loop(body) || !matches!(var.ty, FirType::Int(_)) || !fir_is_pure(start) || !fir_is_pure(end) {
        return;
    }
    let mut known: BTreeMap<FirVar, FirBind> = scope.iter().map(|b| (b.var, b.clone())).collect();
    let mut outer: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    outer.iter().for_each(|b| {
        known.insert(b.var, b.clone());
    });
    let mut free = BTreeSet::new();
    [&**body, &**start, &**end].into_iter().for_each(|x| fir_free_vars(x, &mut free));
    let inner: BTreeSet<FirVar> = std::iter::once(var.var).chain(state.iter().map(|b| b.var)).collect();
    for v in free.difference(&inner) {
        match known.get(v) {
            Some(b) if !outer.iter().any(|o| o.var == *v) => outer.push(b.clone()),
            Some(_) => {}
            None => return,
        }
    }
    let clause_max = f.requires.iter().chain(&f.ensures).map(|c| fir_max_var(&c.body).max(c.params.iter().map(|b| b.var.0).max().unwrap_or(0))).max().unwrap_or(0);
    let mut fresh = Fresh(fir_max_var(&f.body).max(clause_max).max(f.params.iter().map(|p| p.bind.var.0).max().unwrap_or(0)));
    let s0: Vec<FirBind> = state.iter().map(|b| fresh.bind(&b.ty, format!("{}0", b.hint))).collect();
    let allowed: BTreeSet<FirVar> = inner.iter().copied().chain(outer.iter().map(|b| b.var)).collect();
    let kept: Vec<(usize, FirExpr)> = lean_loop_candidates(fir, &lp_parts, &s0, &allowed).into_iter().chain(field_candidates(fir, f, &lp_parts)).enumerate().filter(|(k, _)| !dropped.contains(k)).collect();
    let Some(fns) = lean_loop_fns(f, n, lp, &lp_parts, (&s0, &outer), &kept, &mut fresh) else { return };
    let conjuncts: Vec<(usize, Vec<String>)> = kept
        .iter()
        .enumerate()
        .map(|(j, (k, _))| (*k, [&fns.bases[j].name, &fns.steps[j].name].map(|n| lean_proof_name(n, "ensures_0_holds")).to_vec()))
        .collect();
    let mut spine = Vec::new();
    fir_binders(body, &mut spine);
    let spine: BTreeSet<FirVar> = spine.into_iter().collect();
    let shared: Vec<String> = conjuncts.iter().flat_map(|(_, t)| t.clone()).collect();
    for s in &sites {
        let cut = fir_cut_after(&fir_isolate(body, s.id), s.id, &FirExpr::Default(fns.step.ret.clone()));
        let site_fn = FirFn { name: format!("{LEAN_PROOF_NS}::{}::$sal_loop{n}_site{}", f.name, s.id.0), body: fir_slice(&cut, Some(s.id), &spine).0, ..fns.step.clone() };
        if s.kind == SiteKind::CastOverflow {
            let mut byte = site_fn.clone();
            if byte_cast_goal(&mut byte.body, s.id) {
                byte.name.push_str("_byte");
                let name = lean_proof_name(&byte.name, "noFault");
                let theorems = std::iter::once(name).chain(shared.iter().cloned()).collect();
                set.byte_goals.push(LeanGoal { owner: f.name.clone(), sites: vec![s.id], theorems, loop_key: Some(key.to_string()) });
                synth.push(Synth { f: byte, keep: vec!["noFault".to_string()] });
            }
        }
        let theorem = lean_proof_name(&site_fn.name, "noFault");
        synth.push(Synth { f: site_fn, keep: vec!["noFault".to_string()] });
        let theorems = std::iter::once(theorem).chain(shared.iter().cloned()).collect();
        set.goals.push(LeanGoal { owner: f.name.clone(), sites: vec![s.id], theorems, loop_key: Some(key.to_string()) });
    }
    for b in fns.steps.into_iter().chain(fns.bases) {
        synth.push(Synth { f: b, keep: vec!["ensures_0_holds".to_string()] });
    }
    set.loops.push(LeanLoopCandidates { key: key.to_string(), conjuncts });
}

/// The step template (requires: bounds, `f`'s `requires`, the kept conjuncts), and per kept
/// conjunct a step function (ensures: the conjunct for `i + 1`) and a base function.
struct LeanLoopFns {
    step: FirFn,
    steps: Vec<FirFn>,
    bases: Vec<FirFn>,
}

/// Follow straight-line initializers through bindings and constructor helpers.
/// This only proposes equalities: no initializer or helper is trusted. Both the
/// original prefix and the full state transition must establish each candidate.
fn initial_record(fir: &FirModule, expr: &FirExpr, defs: &BTreeMap<FirVar, FirExpr>, fuel: u32) -> Option<FirExpr> {
    let fuel = fuel.checked_sub(1)?;
    match expr {
        FirExpr::Var(v) => initial_record(fir, defs.get(v)?, defs, fuel),
        FirExpr::Check { then, .. } | FirExpr::Ret(then) => initial_record(fir, then, defs, fuel),
        FirExpr::Let { binds, value, body } => {
            let mut local = defs.clone();
            if let [b] = binds.as_slice() {
                local.insert(b.var, *value.clone());
            }
            initial_record(fir, body, &local, fuel)
        }
        FirExpr::Call { callee, args } => {
            let f = fir.function(callee)?;
            let params = f.params.iter().zip(args).map(|(p, x)| (p.bind.var, fir_inline_defs(x, defs, 8))).collect();
            let mut record = initial_record(fir, &f.body, &BTreeMap::new(), fuel)?;
            if let FirExpr::Ctor { fields, .. } = &mut record {
                // Prefer projections of caller-supplied configuration to unrelated
                // defaults (often counters) in a parameterized constructor.
                fields.retain(|(_, x)| f.params.is_empty() || matches!(x, FirExpr::Var(v) if f.params.iter().any(|p| p.bind.var == *v)));
            }
            Some(fir_inline_defs(&record, &params, 1))
        }
        FirExpr::Ctor { .. } => Some(fir_inline_defs(expr, defs, 8)),
        _ => None,
    }
}

// @sace-calls initial_record
/// Propose constant integer projections, including on loops without any preconditions.
fn field_candidates(fir: &FirModule, f: &FirFn, lp: &LeanLoop<'_>) -> Vec<FirExpr> {
    let mut defs = BTreeMap::new();
    let mut cursor = &f.body;
    loop {
        match cursor {
            FirExpr::Let { binds, value, body } => {
                if let [b] = binds.as_slice() {
                    defs.insert(b.var, *value.clone());
                }
                cursor = body;
            }
            FirExpr::Check { then, .. } | FirExpr::Ret(then) => cursor = then,
            _ => break,
        }
    }
    let mut out = Vec::new();
    for (state, init) in lp.state.iter().zip(lp.init) {
        if !matches!(state.ty, FirType::Record(_)) {
            continue;
        }
        if let Some(FirExpr::Ctor { fields, .. }) = initial_record(fir, init, &defs, 16) {
            for (field, value) in fields {
                if let FirExpr::Lit(sal_mir::fir::FirLit::Int(_, w)) = value {
                    let leaf = FirExpr::Field { base: Box::new(FirExpr::Var(state.var)), field };
                    out.push(lean_cmp(FirCmp::Eq, w, leaf, value));
                }
            }
        }
    }
    out
}

/// Strengthen the actual isolated cast predicate, never infer a small value
/// from cast safety alone. Skip sites not found on the straight-line spine.
fn byte_cast_goal(expr: &mut FirExpr, id: sal_mir::fir::SiteId) -> bool {
    match expr {
        FirExpr::Let { value, body, .. } => byte_cast_goal(value, id) || byte_cast_goal(body, id),
        FirExpr::Check { site, cond, .. } if *site == id => {
            if let FirExpr::Prim { op: FirPrim::CastOk { to, .. }, .. } = &mut **cond {
                *to = sal_core::numeric::IntWidth::UInt8;
                return true;
            }
            false
        }
        _ => false,
    }
}
