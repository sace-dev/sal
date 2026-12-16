//! The synthesized step and base functions of a loop goal (see [`super::super`]).

#![forbid(unsafe_code)]

use super::super::lean_fir::{fir_binders, fir_free_vars, fir_keep_checks, fir_map_tail, fir_rename, fir_slice, fir_spine_replace};
use super::super::{Fresh, LEAN_PROOF_NS, lean_clause, lean_cmp};
use super::{LeanLoop, LeanLoopFns, LoopHead};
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
// @sace-calls project_step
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
    let (index, mut reqs) = match lp.head {
        LoopHead::Range(var, start, end) => {
            let FirType::Int(iw) = var.ty else { return None };
            let i = FirExpr::Var(var.var);
            (Some(var), vec![lean_cmp(FirCmp::Le, iw, start.clone(), i.clone()), lean_cmp(FirCmp::Lt, iw, i, end.clone())])
        }
        // Only the body sees a successful guard. The base is unconditional.
        LoopHead::While(cond) => (None, vec![cond.clone()]),
    };
    let params: Vec<FirBind> = index.into_iter().chain(lp.state).chain(s0).chain(outer).cloned().collect();
    let state_ty = lean_state_ty(lp.state);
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
        has_target_overrides: false,
    };
    let mut spine = Vec::new();
    fir_binders(lp.body, &mut spine);
    let spine: BTreeSet<FirVar> = spine.into_iter().collect();
    let calls: BTreeSet<SiteId> = f.sites.iter().filter(|s| s.kind == SiteKind::Requires).map(|s| s.id).collect();
    let mut steps = Vec::new();
    for (j, (_, cand)) in kept.iter().enumerate() {
        let next: Vec<FirBind> = lp.state.iter().map(|b| fresh.bind(&b.ty, format!("{}1", b.hint))).collect();
        let mut map: BTreeMap<FirVar, FirVar> = lp.state.iter().zip(&next).map(|(b, x)| (b.var, x.var)).collect();
        let body = if let Some(var) = index {
            let FirType::Int(iw) = var.ty else { return None };
            let i1 = fresh.bind(&var.ty, "i1".to_string());
            map.insert(var.var, i1.var);
            let bump = FirExpr::Prim { op: FirPrim::Add(iw), args: vec![FirExpr::Var(var.var), FirExpr::Lit(FirLit::Int(1, iw))] };
            FirExpr::Let { binds: vec![i1], value: Box::new(bump), body: Box::new(fir_rename(cand, &map)) }
        } else {
            fir_rename(cand, &map)
        };
        let ensures = vec![lean_clause(0, &ens_params, lean_bind_state(&next, FirExpr::Var(result.var), body))];
        // Removing a check only adds successful runs. A written invariant
        // must survive every such step, independent of unrelated faults.
        let written = !matches!(lp_expr, FirExpr::ForRange { invariants, .. } if invariants.is_empty());
        let unchecked = fir_keep_checks(lp.body, &|s| !written && !calls.contains(&s));
        let (body, _) = fir_slice(&project_step(lp, cand, &unchecked), None, &spine);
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
        let entry = lean_bind_state(s0, init, inner);
        let at_entry = match lp.head {
            LoopHead::Range(var, start, _) => FirExpr::Let { binds: vec![var.clone()], value: Box::new(start.clone()), body: Box::new(entry) },
            LoopHead::While(_) => entry,
        };
        let r = fresh.bind(&FirType::Bool, "result".to_string());
        let holds = FirClause { index: 0, site: None, params: fparams.iter().cloned().chain(std::iter::once(r.clone())).collect(), body: FirExpr::Var(r.var) };
        bases.push(FirFn {
            name: format!("{LEAN_PROOF_NS}::{}::$sal_loop{n}_base{k}", f.name),
            params: fparams.iter().map(|bind| FirParam { bind: bind.clone(), edit: false }).collect(),
            ret: FirType::Bool,
            ensures: vec![holds],
            body: fir_spine_replace(&f.body, lp_expr, &at_entry)?,
            sites: Vec::new(),
            ..f.clone()
        });
    }
    Some(LeanLoopFns { step, steps, bases })
}

// @sace-calls fir_map_tail
fn project_step(lp: &LeanLoop<'_>, cand: &FirExpr, transition: &FirExpr) -> FirExpr {
    let mut read = BTreeSet::new();
    fir_free_vars(cand, &mut read);
    let tail = |t: &FirExpr| match t {
        FirExpr::Tuple(xs) if xs.len() == lp.state.len() => FirExpr::Tuple(
            xs.iter().zip(lp.state).map(|(x, b)| if read.contains(&b.var) { x.clone() } else { FirExpr::Default(b.ty.clone()) }).collect(),
        ),
        other => other.clone(),
    };
    fir_map_tail(transition, &tail)
}

/// Check the current rank independently of body faults. On every successful
/// transition the checked next rank must also evaluate and strictly decrease.
// @sace-calls project_step
pub(super) fn rank_goals(
    fir: &sal_mir::fir::FirModule, lp: &LeanLoop<'_>, rank: &FirExpr, step: &FirFn, fresh: &mut Fresh,
) -> Option<[FirFn; 2]> {
    use crate::emit::lean::{LeanExprCx, LeanFir, LeanVars, lean_bind_param, lean_ops::lean_type_of};
    let mut params: Vec<_> = step.params.iter().map(|p| p.bind.clone()).collect();
    let mut vars = LeanVars::default();
    for p in &params { lean_bind_param(&mut vars, p); }
    let mut leaf = rank;
    while let FirExpr::Check { then: x, .. } | FirExpr::Ret(x) | FirExpr::Let { body: x, .. } | FirExpr::Ite { then_e: x, .. } = leaf {
        if let FirExpr::Let { binds, .. } = leaf {
            for b in binds { lean_bind_param(&mut vars, b); }
        }
        leaf = x;
    }
    let cx = LeanExprCx { fir: &LeanFir { fir, ns: "" }, vars };
    let FirType::Int(w) = lean_type_of(&cx, leaf)? else { return None };
    let ty = FirType::Int(w);
    let r = fresh.bind(&ty, "rank".into());
    let mut post = params.clone();
    post.push(r.clone());
    let nonnegative = lean_cmp(FirCmp::Le, w, FirExpr::Lit(FirLit::Int(0, w)), FirExpr::Var(r.var));
    let current = FirFn {
        name: format!("{}_rank", step.name), ret: ty.clone(), body: rank.clone(),
        ensures: vec![lean_clause(0, &post, nonnegative)], ..step.clone()
    };
    let result = fresh.bind(&step.ret, "result".into());
    let next: Vec<_> = lp.state.iter().map(|b| fresh.bind(&b.ty, format!("{}1", b.hint))).collect();
    let map = lp.state.iter().zip(&next).map(|(b, x)| (b.var, x.var)).collect();
    let t = fresh.bind(&ty, "nextRank".into());
    let lt = lean_cmp(FirCmp::Lt, w, FirExpr::Var(t.var), FirExpr::Var(r.var));
    let lt = lean_bind_state(&[t], fir_rename(rank, &map), lt);
    let lt = lean_bind_state(&[r], rank.clone(), lt);
    let lt = lean_bind_state(&next, FirExpr::Var(result.var), lt);
    params.push(result);
    let mut spine = Vec::new();
    fir_binders(lp.body, &mut spine);
    let sliced = project_step(lp, rank, &fir_keep_checks(lp.body, &|_| false));
    let descent = FirFn {
        name: format!("{}_descent", step.name), body: fir_slice(&sliced, None, &spine.into_iter().collect()).0,
        ensures: vec![lean_clause(0, &params, lt)], ..step.clone()
    };
    Some([current, descent])
}
