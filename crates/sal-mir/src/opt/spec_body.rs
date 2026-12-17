//! The body side of constant specialization: which parameters may be substituted, the
//! substitution itself, and the bounded folding of the clone (constant `If` / `TrapIf` / loops
//! through [`crate::mir::fold_constants`], plus constant `Match` arms here).
//!
//! A parameter is substituted only when the body reads it purely by value: never a place
//! (`Assign`, `ArraySet`, `Drop`, a by-reference call argument) and never rebound (`Let`, a
//! `for` variable, a `match` binding of the same name). Folding never drops a reachable trap:
//! `fold_constants` keeps every trapping operation, and a `Match` folds only when its scrutinee
//! is a literal, the selected arm binds nothing, and some arm is selected.

use crate::mir::refs::{expr_children, expr_children_mut, for_each_stmt, stmt_parts, stmt_parts_mut};
use crate::mir::{MirArg, MirArm, MirExpr, MirExprKind, MirPattern, MirStmt, fold_constants};
use std::collections::BTreeMap;

// @sace-calls expr_children
/// `true` when `e` (or a sub-expression) passes local `p` by reference to a call.
fn expr_borrows(e: &MirExpr, p: &str) -> bool {
    let here = match &e.kind {
        MirExprKind::Call { args, .. } => args.iter().any(|a| matches!(a, MirArg::Place(place) if place.local == p)),
        _ => false,
    };
    here || expr_children(e).into_iter().any(|c| expr_borrows(c, p))
}

// @sace-calls for_each_stmt
// @sace-calls stmt_parts
// @sace-calls expr_borrows
/// `true` when `body` only ever reads parameter `p` by value (see the module docs).
pub(super) fn read_only_param(body: &[MirStmt], p: &str) -> bool {
    let mut ok = true;
    for_each_stmt(body, &mut |stmt| {
        let binds = match stmt {
            MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => name == p,
            MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => place.local == p,
            MirStmt::Match { arms, .. } => arms.iter().any(|a| match &a.pattern {
                MirPattern::Variant { bindings, .. } => bindings.iter().any(|b| b.local == p),
                _ => false,
            }),
            _ => false,
        };
        ok = ok && !binds && !stmt_parts(stmt).0.into_iter().any(|e| expr_borrows(e, p));
    });
    ok
}

// @sace-calls expr_children_mut
fn subst_expr(e: &mut MirExpr, consts: &BTreeMap<String, MirExpr>) {
    if let MirExprKind::Local(name) = &e.kind
        && let Some(lit) = consts.get(name)
    {
        *e = lit.clone();
        return;
    }
    for c in expr_children_mut(e) {
        subst_expr(c, consts);
    }
}

// @sace-calls stmt_parts_mut
// @sace-calls subst_expr
/// Replace every read of a parameter named in `consts` by its literal.
pub(super) fn subst_block(body: &mut [MirStmt], consts: &BTreeMap<String, MirExpr>) {
    for stmt in body {
        let (exprs, bodies) = stmt_parts_mut(stmt);
        for e in exprs {
            subst_expr(e, consts);
        }
        for b in bodies {
            subst_block(b, consts);
        }
    }
}

/// The arm a literal `scrutinee` selects (the first matching one), when it binds nothing and
/// carries no field expressions that could trap or mutate.
fn chosen_arm(scrutinee: &MirExpr, arms: &[MirArm]) -> Option<usize> {
    for (i, arm) in arms.iter().enumerate() {
        let hit = match (&arm.pattern, &scrutinee.kind) {
            (MirPattern::Wildcard, MirExprKind::Bool(_) | MirExprKind::Int(_)) => true,
            (MirPattern::Wildcard, MirExprKind::Variant { fields, .. }) if fields.is_empty() => true,
            (MirPattern::Bool(p), MirExprKind::Bool(v)) => p == v,
            (MirPattern::Int(p), MirExprKind::Int(v)) => p == v,
            (MirPattern::Variant { tag, bindings, .. }, MirExprKind::Variant { tag: v, fields, .. }) if fields.is_empty() => {
                if tag == v && !bindings.is_empty() {
                    return None;
                }
                tag == v
            }
            _ => return None,
        };
        if hit {
            return Some(i);
        }
    }
    None
}

// @sace-calls stmt_parts_mut
// @sace-calls chosen_arm
/// Replace every `Match` on a literal by the body of the arm it selects (nested ones first).
pub(super) fn fold_const_matches(body: &mut Vec<MirStmt>) {
    for mut stmt in std::mem::take(body) {
        for nested in stmt_parts_mut(&mut stmt).1 {
            fold_const_matches(nested);
        }
        if let MirStmt::Match { scrutinee, arms } = &mut stmt
            && let Some(i) = chosen_arm(scrutinee, arms)
        {
            body.append(&mut arms.swap_remove(i).body);
            continue;
        }
        body.push(stmt);
    }
}

// @sace-calls subst_block
// @sace-calls fold_constants
// @sace-calls fold_const_matches
/// `body` with `consts` substituted and folded: constant expressions and `If`s, then constant
/// `Match`es, then once more the branches those exposed (two bounded passes, no fixed point).
pub(super) fn specialize_body(body: &[MirStmt], consts: &BTreeMap<String, MirExpr>) -> Vec<MirStmt> {
    let mut out = body.to_vec();
    subst_block(&mut out, consts);
    fold_constants(&mut out);
    fold_const_matches(&mut out);
    fold_constants(&mut out);
    out
}
