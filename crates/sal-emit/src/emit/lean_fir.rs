//! `FIR` rewriting helpers for the per-site goals of `sal prove --lean` (see [`super`]):
//! free variables, variable renaming, the largest variable, single-site isolation, and the
//! `for` loops on a function's top-level spine.

#![forbid(unsafe_code)]

use sal_mir::fir::{FirExpr, FirPattern, FirVar, SiteId};
use std::collections::{BTreeMap, BTreeSet};

/// Every direct subexpression of `e` (with the variables each one binds).
pub(in crate::emit::lean) fn fir_parts<'a>(e: &'a FirExpr) -> Vec<(&'a FirExpr, Vec<FirVar>)> {
    let none = |x: &'a FirExpr| (x, Vec::new());
    match e {
        FirExpr::Lit(_) | FirExpr::Var(_) | FirExpr::Default(_) => Vec::new(),
        FirExpr::Let { binds, value, body } => vec![none(value), (body, binds.iter().map(|b| b.var).collect())],
        FirExpr::Ite { cond, then_e, else_e } => vec![none(cond), none(then_e), none(else_e)],
        FirExpr::Match { scrutinee, arms } => std::iter::once(none(scrutinee))
            .chain(arms.iter().map(|a| {
                let bound = if let FirPattern::Variant { binds, .. } = &a.pattern { binds.iter().map(|(_, b)| b.var).collect() } else { Vec::new() };
                (&a.body, bound)
            }))
            .collect(),
        FirExpr::Call { args, .. } | FirExpr::Requires { args, .. } | FirExpr::Tuple(args) | FirExpr::Array(args) | FirExpr::Prim { args, .. } => args.iter().map(none).collect(),
        FirExpr::Ctor { fields, .. } => fields.iter().map(|(_, x)| none(x)).collect(),
        FirExpr::Field { base, .. } | FirExpr::Ret(base) => vec![none(base)],
        FirExpr::With { base, value, .. } => vec![none(base), none(value)],
        FirExpr::Check { cond, then, .. } => vec![none(cond), none(then)],
        FirExpr::Forall { var, lo, hi, body } | FirExpr::Exists { var, lo, hi, body } => vec![none(lo), none(hi), (body, vec![var.var])],
        FirExpr::While { cond, invariants, decreases, body, init, state, .. } => {
            let inner = |x: &'a FirExpr| (x, state.iter().map(|b| b.var).collect());
            init.iter().map(none).chain(invariants.iter().map(inner)).chain(decreases.as_deref().map(inner)).chain([inner(cond), inner(body)]).collect()
        }
        FirExpr::ForRange { var, start, end, state, init, body, invariants, .. } => {
            let inner: Vec<_> = std::iter::once(var.var).chain(state.iter().map(|b| b.var)).collect();
            [none(start), none(end)].into_iter().chain(init.iter().map(none)).chain(invariants.iter().chain([&**body]).map(|x| (x, inner.clone()))).collect()
        }
    }
}

/// Adds the free variables of `e` (not bound inside it) to `out`.
pub(super) fn fir_free_vars(e: &FirExpr, out: &mut BTreeSet<FirVar>) {
    // @sace-calls fir_parts
    fn walk(e: &FirExpr, bound: &mut Vec<FirVar>, out: &mut BTreeSet<FirVar>) {
        if let FirExpr::Var(v) = e
            && !bound.contains(v)
        {
            out.insert(*v);
        }
        for (x, binds) in fir_parts(e) {
            let n = bound.len();
            bound.extend(binds);
            walk(x, bound, out);
            bound.truncate(n);
        }
    }
    walk(e, &mut Vec::new(), out);
}

// @sace-calls fir_parts
/// Every variable bound inside `e`.
pub(super) fn fir_binders(e: &FirExpr, out: &mut Vec<FirVar>) {
    for (x, binds) in fir_parts(e) {
        out.extend(binds);
        fir_binders(x, out);
    }
}

// @sace-calls fir_parts
/// The largest variable bound or used anywhere in `e` (`0` for none).
pub(super) fn fir_max_var(e: &FirExpr) -> u32 {
    let own = if let FirExpr::Var(v) = e { v.0 } else { 0 };
    fir_parts(e).into_iter().fold(own, |m, (x, binds)| binds.iter().fold(m.max(fir_max_var(x)), |m, b| m.max(b.0)))
}

/// `e` with every occurrence of a variable in `map` renamed (binders included: the callers
/// only rename variables that are never bound inside `e`, or rename them consistently).
pub(super) fn fir_rename(e: &FirExpr, map: &BTreeMap<FirVar, FirVar>) -> FirExpr {
    let r = |x: &FirExpr| fir_rename(x, map);
    let v = |x: FirVar| map.get(&x).copied().unwrap_or(x);
    let rb = |b: &sal_mir::fir::FirBind| sal_mir::fir::FirBind { var: v(b.var), ..b.clone() };
    match e {
        FirExpr::Var(x) => FirExpr::Var(v(*x)),
        FirExpr::Lit(_) | FirExpr::Default(_) => e.clone(),
        FirExpr::Let { binds, value, body } => FirExpr::Let { binds: binds.iter().map(rb).collect(), value: Box::new(r(value)), body: Box::new(r(body)) },
        FirExpr::Ite { cond, then_e, else_e } => FirExpr::Ite { cond: Box::new(r(cond)), then_e: Box::new(r(then_e)), else_e: Box::new(r(else_e)) },
        FirExpr::Match { scrutinee, arms } => FirExpr::Match {
            scrutinee: Box::new(r(scrutinee)),
            arms: arms
                .iter()
                .map(|a| sal_mir::fir::FirArm {
                    pattern: match &a.pattern {
                        FirPattern::Variant { name, tag, binds } => FirPattern::Variant { name: name.clone(), tag: *tag, binds: binds.iter().map(|(f, b)| (f.clone(), rb(b))).collect() },
                        p => p.clone(),
                    },
                    body: r(&a.body),
                })
                .collect(),
        },
        FirExpr::Call { callee, args } => FirExpr::Call { callee: callee.clone(), args: args.iter().map(r).collect() },
        FirExpr::Requires { callee, clause, args } => FirExpr::Requires { callee: callee.clone(), clause: *clause, args: args.iter().map(r).collect() },
        FirExpr::Ctor { ty, variant, fields } => FirExpr::Ctor { ty: ty.clone(), variant: variant.clone(), fields: fields.iter().map(|(f, x)| (f.clone(), r(x))).collect() },
        FirExpr::Field { base, field } => FirExpr::Field { base: Box::new(r(base)), field: field.clone() },
        FirExpr::With { base, field, value } => FirExpr::With { base: Box::new(r(base)), field: field.clone(), value: Box::new(r(value)) },
        FirExpr::Tuple(xs) => FirExpr::Tuple(xs.iter().map(r).collect()),
        FirExpr::Array(xs) => FirExpr::Array(xs.iter().map(r).collect()),
        FirExpr::Prim { op, args } => FirExpr::Prim { op: *op, args: args.iter().map(r).collect() },
        FirExpr::Check { site, cond, fault, then } => FirExpr::Check { site: *site, cond: Box::new(r(cond)), fault: *fault, then: Box::new(r(then)) },
        FirExpr::Forall { var, lo, hi, body } => FirExpr::Forall { var: rb(var), lo: Box::new(r(lo)), hi: Box::new(r(hi)), body: Box::new(r(body)) },
        FirExpr::Exists { var, lo, hi, body } => FirExpr::Exists { var: rb(var), lo: Box::new(r(lo)), hi: Box::new(r(hi)), body: Box::new(r(body)) },
        FirExpr::While { .. } => e.clone(),
        FirExpr::ForRange { var, start, end, state, init, body, invariants, clause_sites } => FirExpr::ForRange {
            clause_sites: clause_sites.clone(),
            invariants: invariants.clone(),
            var: rb(var),
            start: Box::new(r(start)),
            end: Box::new(r(end)),
            state: state.iter().map(rb).collect(),
            init: init.iter().map(r).collect(),
            body: Box::new(r(body)),
        },
        FirExpr::Ret(x) => FirExpr::Ret(Box::new(r(x))),
    }
}

/// `e` with every check whose site `keep` rejects removed (its condition dropped, its
/// continuation kept). Every run of `e` is still a run of the result up to where it faults,
/// so a kept check never failing in the result never fails in `e`, and a property of every
/// result of the result (vacuous on fault) holds of every result of `e`.
pub(super) fn fir_keep_checks(e: &FirExpr, keep: &dyn Fn(SiteId) -> bool) -> FirExpr {
    let r = |x: &FirExpr| Box::new(fir_keep_checks(x, keep));
    match e {
        FirExpr::Check { site, then, .. } if !keep(*site) => fir_keep_checks(then, keep),
        FirExpr::Check { site, cond, fault, then } => FirExpr::Check { site: *site, cond: r(cond), fault: *fault, then: r(then) },
        FirExpr::Let { binds, value, body } => FirExpr::Let { binds: binds.clone(), value: r(value), body: r(body) },
        FirExpr::Ite { cond, then_e, else_e } => FirExpr::Ite { cond: r(cond), then_e: r(then_e), else_e: r(else_e) },
        FirExpr::Match { scrutinee, arms } => FirExpr::Match {
            scrutinee: r(scrutinee),
            arms: arms.iter().map(|a| sal_mir::fir::FirArm { pattern: a.pattern.clone(), body: fir_keep_checks(&a.body, keep) }).collect(),
        },
        FirExpr::Ret(x) => FirExpr::Ret(r(x)),
        FirExpr::ForRange { var, start, end, state, init, body, invariants, clause_sites } => FirExpr::ForRange {
            clause_sites: clause_sites.clone(),
            invariants: invariants.clone(),
            var: var.clone(),
            start: r(start),
            end: r(end),
            state: state.clone(),
            init: init.iter().map(|x| fir_keep_checks(x, keep)).collect(),
            body: r(body),
        },
        // Preserve the guard, assertions and measure when isolating the body.
        FirExpr::While { cond, state, init, body, invariants, decreases, clause_sites } => FirExpr::While {
            clause_sites: clause_sites.clone(),
            cond: cond.clone(), state: state.clone(), init: init.clone(), body: r(body),
            invariants: invariants.clone(), decreases: decreases.clone(),
        },
        // Checks only nest in the positions above (operands are checked before they are bound).
        other => other.clone(),
    }
}

// @sace-calls fir_keep_checks
/// `e` with every check except the one at `keep` removed (see [`fir_keep_checks`]).
pub(super) fn fir_isolate(e: &FirExpr, keep: SiteId) -> FirExpr {
    fir_keep_checks(e, &|s| s == keep)
}

/// `e` with the value at the end of its spine (past every `let` and check) replaced by
/// `tail(value)`.
pub(super) fn fir_map_tail(e: &FirExpr, tail: &dyn Fn(&FirExpr) -> FirExpr) -> FirExpr {
    match e {
        FirExpr::Let { binds, value, body } => FirExpr::Let { binds: binds.clone(), value: value.clone(), body: Box::new(fir_map_tail(body, tail)) },
        FirExpr::Check { site, cond, fault, then } => FirExpr::Check { site: *site, cond: cond.clone(), fault: *fault, then: Box::new(fir_map_tail(then, tail)) },
        FirExpr::Ret(x) => FirExpr::Ret(Box::new(fir_map_tail(x, tail))),
        other => tail(other),
    }
}

// @sace-calls fir_has_site
/// `e` with everything after the check at `site` (on the spine, or inside the value of a
/// spine `let`) replaced by `with`: every run of `e` reaching `site` is unchanged up to it.
pub(super) fn fir_cut_after(e: &FirExpr, site: SiteId, with: &FirExpr) -> FirExpr {
    let cut = |x: &FirExpr| Box::new(fir_cut_after(x, site, with));
    match e {
        FirExpr::Check { site: s, cond, fault, .. } if *s == site => FirExpr::Check { site: *s, cond: cond.clone(), fault: *fault, then: Box::new(with.clone()) },
        FirExpr::Check { site: s, cond, fault, then } => FirExpr::Check { site: *s, cond: cond.clone(), fault: *fault, then: cut(then) },
        FirExpr::Let { binds, value, .. } if fir_has_site(value, site) => FirExpr::Let { binds: binds.clone(), value: value.clone(), body: Box::new(with.clone()) },
        FirExpr::Let { binds, value, body } => FirExpr::Let { binds: binds.clone(), value: value.clone(), body: cut(body) },
        other => other.clone(),
    }
}

// @sace-calls fir_free_vars
// @sace-calls fir_has_site
/// Backward slice of the spine of `e` (with its free variables): drops every `let` whose
/// variables are dead and whose value has no check at `keep`, and every check other than
/// `keep` reading a variable of `spine` that is dead below it. Each dropped part only removes
/// a way to fault, so every value `e` returns is still returned by the slice: a property of
/// all results of the slice (vacuous on fault) holds of all results of `e`.
pub(super) fn fir_slice(e: &FirExpr, keep: Option<SiteId>, spine: &BTreeSet<FirVar>) -> (FirExpr, BTreeSet<FirVar>) {
    match e {
        FirExpr::Let { binds, value, body } => {
            let (body, mut live) = fir_slice(body, keep, spine);
            if !binds.iter().any(|b| live.contains(&b.var)) && !keep.is_some_and(|s| fir_has_site(value, s)) {
                return (body, live);
            }
            binds.iter().for_each(|b| {
                live.remove(&b.var);
            });
            fir_free_vars(value, &mut live);
            (FirExpr::Let { binds: binds.clone(), value: value.clone(), body: Box::new(body) }, live)
        }
        FirExpr::Check { site, cond, fault, then } => {
            let (then, mut live) = fir_slice(then, keep, spine);
            let mut used = BTreeSet::new();
            fir_free_vars(cond, &mut used);
            if Some(*site) != keep && used.iter().any(|v| spine.contains(v) && !live.contains(v)) {
                return (then, live);
            }
            live.extend(used);
            (FirExpr::Check { site: *site, cond: cond.clone(), fault: *fault, then: Box::new(then) }, live)
        }
        FirExpr::Ret(x) => {
            let (x, live) = fir_slice(x, keep, spine);
            (FirExpr::Ret(Box::new(x)), live)
        }
        other => {
            let mut live = BTreeSet::new();
            fir_free_vars(other, &mut live);
            (other.clone(), live)
        }
    }
}

// @sace-calls fir_parts
/// `true` when `e` contains a `for` loop.
pub(super) fn fir_has_loop(e: &FirExpr) -> bool {
    matches!(e, FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } | FirExpr::ForRange { .. }) || fir_parts(e).into_iter().any(|(x, _)| fir_has_loop(x))
}

// @sace-calls fir_parts
/// `true` when the check at `site` occurs in `e`.
pub(super) fn fir_has_site(e: &FirExpr, site: SiteId) -> bool {
    matches!(e, FirExpr::Check { site: s, .. } if *s == site) || fir_parts(e).into_iter().any(|(x, _)| fir_has_site(x, site))
}

/// The loops on the spine of `e` (reached through `let` values and bodies, check
/// continuations and `return`), with the variables bound before each one.
pub(super) fn fir_spine_loops(e: &FirExpr) -> Vec<(&FirExpr, Vec<sal_mir::fir::FirBind>)> {
    // @sace-calls fir_parts
    fn walk<'a>(e: &'a FirExpr, scope: &mut Vec<sal_mir::fir::FirBind>, out: &mut Vec<(&'a FirExpr, Vec<sal_mir::fir::FirBind>)>) {
        match e {
            FirExpr::ForRange { .. } | FirExpr::While { .. } => out.push((e, scope.clone())),
            FirExpr::Let { binds, value, body } => {
                walk(value, scope, out);
                let n = scope.len();
                scope.extend(binds.iter().cloned());
                walk(body, scope, out);
                scope.truncate(n);
            }
            FirExpr::Check { then: x, .. } | FirExpr::Ret(x) => walk(x, scope, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(e, &mut Vec::new(), &mut out);
    out
}

/// `e` with the spine loop `target` (by address) replaced by `with`; `None` if it is not there.
pub(super) fn fir_spine_replace(e: &FirExpr, target: &FirExpr, with: &FirExpr) -> Option<FirExpr> {
    if std::ptr::eq(e, target) {
        return Some(with.clone());
    }
    match e {
        FirExpr::Let { value, .. } if std::ptr::eq(&**value, target) => Some(with.clone()),
        FirExpr::Let { binds, value, body } => fir_spine_replace(value, target, with)
            .map(|v| FirExpr::Let { binds: binds.clone(), value: Box::new(v), body: body.clone() })
            .or_else(|| fir_spine_replace(body, target, with).map(|b| FirExpr::Let { binds: binds.clone(), value: value.clone(), body: Box::new(b) })),
        FirExpr::Check { site, cond, fault, then } => {
            fir_spine_replace(then, target, with).map(|t| FirExpr::Check { site: *site, cond: cond.clone(), fault: *fault, then: Box::new(t) })
        }
        FirExpr::Ret(x) => fir_spine_replace(x, target, with).map(|x| FirExpr::Ret(Box::new(x))),
        _ => None,
    }
}

// @sace-calls fir_is_pure
// @sace-calls fir_parts
/// The value bound to each single-binder `let` in `e` whose value is pure (no call, check,
/// `requires` or loop), outside nested loops: the definitions a candidate invariant may inline.
pub(super) fn fir_pure_defs(e: &FirExpr, out: &mut BTreeMap<FirVar, FirExpr>) {
    if let FirExpr::Let { binds, value, .. } = e
        && let [b] = binds.as_slice()
        && fir_is_pure(value)
    {
        out.insert(b.var, (**value).clone());
    }
    if matches!(e, FirExpr::ForRange { .. } | FirExpr::While { .. }) {
        return;
    }
    fir_parts(e).into_iter().for_each(|(x, _)| fir_pure_defs(x, out));
}

// @sace-calls fir_parts
/// `true` when `e` has no call, check, `requires` or loop.
pub(super) fn fir_is_pure(e: &FirExpr) -> bool {
    !matches!(e, FirExpr::Call { .. } | FirExpr::Requires { .. } | FirExpr::Check { .. } | FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } | FirExpr::ForRange { .. })
        && fir_parts(e).into_iter().all(|(x, _)| fir_is_pure(x))
}

/// `e` with every free variable that has a definition in `defs` replaced by that definition
/// (recursively, up to `depth` levels).
pub(super) fn fir_inline_defs(e: &FirExpr, defs: &BTreeMap<FirVar, FirExpr>, depth: u32) -> FirExpr {
    if let FirExpr::Var(v) = e
        && let Some(d) = defs.get(v)
        && depth > 0
    {
        return fir_inline_defs(d, defs, depth - 1);
    }
    let r = |x: &FirExpr| fir_inline_defs(x, defs, depth);
    match e {
        FirExpr::Prim { op, args } => FirExpr::Prim { op: *op, args: args.iter().map(r).collect() },
        FirExpr::Ctor { ty, variant, fields } => FirExpr::Ctor { ty: ty.clone(), variant: variant.clone(), fields: fields.iter().map(|(f, x)| (f.clone(), r(x))).collect() },
        FirExpr::Field { base, field } => FirExpr::Field { base: Box::new(r(base)), field: field.clone() },
        FirExpr::Tuple(xs) => FirExpr::Tuple(xs.iter().map(r).collect()),
        FirExpr::Ite { cond, then_e, else_e } => FirExpr::Ite { cond: Box::new(r(cond)), then_e: Box::new(r(then_e)), else_e: Box::new(r(else_e)) },
        FirExpr::With { base, field, value } => FirExpr::With { base: Box::new(r(base)), field: field.clone(), value: Box::new(r(value)) },
        other => other.clone(),
    }
}
