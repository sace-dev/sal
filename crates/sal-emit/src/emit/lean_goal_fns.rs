//! The synthesized step and base functions of a loop goal (see [`super::super`]).

#![forbid(unsafe_code)]

use super::super::lean_fir::{fir_binders, fir_free_vars, fir_keep_checks, fir_map_tail, fir_rename, fir_slice, fir_spine_replace};
use super::super::{Fresh, LEAN_PROOF_NS, lean_clause, lean_cmp};
use super::{LeanLoop, LeanLoopFns};
use sal_mir::fir::{FirBind, FirClause, FirCmp, FirExpr, FirFn, FirLit, FirParam, FirPrim, FirType, FirVar, SiteId, SiteKind};
use std::collections::{BTreeMap, BTreeSet};

/// The type of a loop state (`Unit`, one value, or a tuple).
fn lean_state_ty(state: &[FirBind]) -> FirType {
    match state {
        [] => FirType::Unit,
        [one] => one.ty.clone(),
        many => FirType::Tuple(many.iter().map(|b| b.ty.clone()).collect()),
    }
}

/// `let state := value; body` (nothing for an empty state).
fn lean_bind_state(state: &[FirBind], value: FirExpr, body: FirExpr) -> FirExpr {
    if state.is_empty() { body } else { FirExpr::Let { binds: state.to_vec(), value: Box::new(value), body: Box::new(body) } }
}

/// `vars` as one value (a variable, or a tuple of them).
fn lean_tuple_of(vars: &[FirBind]) -> FirExpr {
    match vars {
        [one] => FirExpr::Var(one.var),
        many => FirExpr::Tuple(many.iter().map(|b| FirExpr::Var(b.var)).collect()),
    }
}

// @sace-calls bind
// @sace-calls fir_binders
// @sace-calls fir_rename
/// `f`'s `requires` clause `c` over `f`'s own parameter variables, with fresh local binders.
fn lean_requires_over_params(f: &FirFn, c: &FirClause, fresh: &mut Fresh) -> FirExpr {
    let mut map: BTreeMap<FirVar, FirVar> = c.params.iter().zip(&f.params).map(|(cp, fp)| (cp.var, fp.bind.var)).collect();
    let mut binders = Vec::new();
    fir_binders(&c.body, &mut binders);
    for b in binders {
        fresh.0 += 1;
        map.insert(b, FirVar(fresh.0));
    }
    fir_rename(&c.body, &map)
}

// @sace-calls bind
// @sace-calls lean_state_ty
// @sace-calls lean_bind_state
// @sace-calls lean_tuple_of
// @sace-calls lean_requires_over_params
// @sace-calls lean_clause
// @sace-calls lean_cmp
// @sace-calls fir_rename
// @sace-calls fir_spine_replace
// @sace-calls fir_binders
// @sace-calls fir_free_vars
// @sace-calls fir_map_tail
// @sace-calls fir_slice
// @sace-calls fir_keep_checks
/// The step template, and the step function (its body sliced to the state the conjunct reads)
/// and base function of every kept conjunct of loop `n` (`lp_expr`) of `f`; `None` when the
/// loop cannot be cut out of `f`'s spine.
pub(super) fn lean_loop_fns(
    f: &FirFn,
    n: usize,
    lp_expr: &FirExpr,
    lp: &LeanLoop<'_>,
    (s0, outer): (&[FirBind], &[FirBind]),
    kept: &[(usize, FirExpr)],
    fresh: &mut Fresh,
) -> Option<LeanLoopFns> {
    let FirType::Int(iw) = lp.var.ty else { return None };
    let params: Vec<FirBind> = std::iter::once(lp.var.clone()).chain(lp.state.iter().cloned()).chain(s0.iter().cloned()).chain(outer.iter().cloned()).collect();
    let state_ty = lean_state_ty(lp.state);
    let i = || FirExpr::Var(lp.var.var);
    let mut reqs = vec![lean_cmp(FirCmp::Le, iw, lp.start.clone(), i()), lean_cmp(FirCmp::Lt, iw, i(), lp.end.clone())];
    reqs.extend(f.requires.iter().map(|c| lean_requires_over_params(f, c, fresh)));
    reqs.extend(kept.iter().map(|(_, c)| c.clone()));
    let requires: Vec<FirClause> = (0u32..).zip(reqs).map(|(k, body)| lean_clause(k, &params, body)).collect();
    let result = fresh.bind(&state_ty, "result".to_string());
    let ens_params: Vec<FirBind> = params.iter().cloned().chain(std::iter::once(result.clone())).collect();
    let step = FirFn {
        name: format!("{LEAN_PROOF_NS}::{}::$sal_loop{n}_step", f.name),
        params: params.iter().map(|b| FirParam { bind: b.clone(), edit: false }).collect(),
        ret: state_ty,
        requires,
        ensures: Vec::new(),
        body: lp.body.clone(),
        sites: Vec::new(),
    };
    let mut spine = Vec::new();
    fir_binders(lp.body, &mut spine);
    let spine: BTreeSet<FirVar> = spine.into_iter().collect();
    let calls: BTreeSet<SiteId> = f.sites.iter().filter(|s| s.kind == SiteKind::Requires).map(|s| s.id).collect();
    let mut steps = Vec::new();
    for (j, (_, cand)) in kept.iter().enumerate() {
        let next: Vec<FirBind> = lp.state.iter().map(|b| fresh.bind(&b.ty, format!("{}1", b.hint))).collect();
        let i1 = fresh.bind(&lp.var.ty, "i1".to_string());
        let mut map: BTreeMap<FirVar, FirVar> = lp.state.iter().zip(&next).map(|(b, x)| (b.var, x.var)).collect();
        map.insert(lp.var.var, i1.var);
        let bump = FirExpr::Prim { op: FirPrim::Add(iw), args: vec![i(), FirExpr::Lit(FirLit::Int(1, iw))] };
        let body = FirExpr::Let { binds: vec![i1], value: Box::new(bump), body: Box::new(fir_rename(cand, &map)) };
        let ensures = vec![lean_clause(0, &ens_params, lean_bind_state(&next, FirExpr::Var(result.var), body))];
        let mut read = BTreeSet::new();
        fir_free_vars(cand, &mut read);
        let tail = |t: &FirExpr| match t {
            FirExpr::Tuple(xs) if xs.len() == lp.state.len() => FirExpr::Tuple(
                xs.iter().zip(lp.state).map(|(x, b)| if read.contains(&b.var) { x.clone() } else { FirExpr::Default(b.ty.clone()) }).collect(),
            ),
            other => other.clone(),
        };
        // The call-site `requires` checks go too: the kept conjuncts already assume them.
        let unchecked = fir_keep_checks(lp.body, &|s| !calls.contains(&s));
        let (body, _) = fir_slice(&fir_map_tail(&unchecked, &tail), None, &spine);
        steps.push(FirFn { name: format!("{}{j}", step.name), ensures, body, ..step.clone() });
    }
    let fparams: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    let mut bases = Vec::new();
    for (k, cand) in kept {
        let init = match lp.init {
            [one] => one.clone(),
            many => FirExpr::Tuple(many.to_vec()),
        };
        let inner = lean_bind_state(lp.state, lean_tuple_of(s0), cand.clone());
        let at_entry = FirExpr::Let { binds: vec![lp.var.clone()], value: Box::new(lp.start.clone()), body: Box::new(lean_bind_state(s0, init, inner)) };
        let r = fresh.bind(&FirType::Bool, "result".to_string());
        let holds = FirClause { index: 0, site: None, params: fparams.iter().cloned().chain(std::iter::once(r.clone())).collect(), body: FirExpr::Var(r.var) };
        bases.push(FirFn {
            name: format!("{LEAN_PROOF_NS}::{}::$sal_loop{n}_base{k}", f.name),
            ret: FirType::Bool,
            ensures: vec![holds],
            body: fir_spine_replace(&f.body, lp_expr, &at_entry)?,
            sites: Vec::new(),
            ..f.clone()
        });
    }
    Some(LeanLoopFns { step, steps, bases })
}
