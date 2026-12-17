//! Per-function local facts of [`super`]: never-reassigned choice locals with a known tag, and
//! those whose value unboxes (definitions precede uses in pre-order).

use super::{Unbox, known_tag, variant_unbox};
use crate::mir::refs::for_each_stmt;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Never-reassigned locals of one function with a known tag, and those that unbox.
#[derive(Debug, Default)]
pub(super) struct Locals {
    pub known: BTreeMap<String, i64>,
    pub unbox: BTreeMap<String, Unbox>,
}

// @sace-calls vt_mutated_args
// @sace-calls known_tag
// @sace-calls variant_unbox
/// The [`Locals`] of `f`: each choice-typed local bound by exactly one `let` and never assigned,
/// `arraySet`, dropped, stepped, passed as `edit`, or shadowing a parameter or `match` binding
/// (definitions precede uses in pre-order).
pub(super) fn local_facts(f: &MirFunction, m: &MirModule, only: &BTreeMap<String, i64>, unbox: &BTreeMap<String, Unbox>) -> Locals {
    let (mut lets, mut mutated, mut order) = (BTreeMap::<&str, usize>::new(), BTreeSet::new(), Vec::new());
    // A parameter or `match` binding of the same name as a `let` rebinds it: never a fact.
    mutated.extend(f.params.iter().map(|p| p.name.as_str()));
    for_each_stmt(&f.body, &mut |s| {
        match s {
            MirStmt::Match { arms, .. } => {
                for a in arms {
                    if let MirPattern::Variant { bindings, .. } = &a.pattern {
                        mutated.extend(bindings.iter().map(|b| b.local.as_str()));
                    }
                }
            }
            MirStmt::Let { name, ty, value } => {
                *lets.entry(name.as_str()).or_default() += 1;
                if matches!(ty, MirType::Choice(_)) {
                    order.push((name.as_str(), value));
                }
            }
            MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => {
                mutated.insert(place.local.as_str());
            }
            MirStmt::ForRange { var, .. } => {
                mutated.insert(var.as_str());
            }
            _ => {}
        }
        for e in crate::mir::refs::stmt_parts(s).0 {
            vt_mutated_args(e, &mut mutated);
        }
    });
    let mut out = Locals::default();
    for (name, value) in order {
        if lets.get(name) != Some(&1) || mutated.contains(name) {
            continue;
        }
        if let Some(t) = known_tag(value, only, &out.known) {
            out.known.insert(name.to_string(), t);
        }
        let u = match &value.kind {
            MirExprKind::Call { callee, .. } => unbox.get(callee).cloned(),
            MirExprKind::Local(y) => out.unbox.get(y).cloned(),
            MirExprKind::Variant { choice, tag, fields } => variant_unbox(m, choice, *tag).filter(|u| matches!(fields.as_slice(), [(f, _)] if *f == u.field)),
            _ => None,
        };
        if let Some(u) = u {
            out.unbox.insert(name.to_string(), u);
        }
    }
    out
}

/// Every local `e` passes by `edit` place.
fn vt_mutated_args<'a>(e: &'a MirExpr, out: &mut BTreeSet<&'a str>) {
    if let MirExprKind::Call { args, .. } = &e.kind {
        for a in args {
            if let MirArg::Place(p) = a {
                out.insert(p.local.as_str());
            }
        }
    }
    for c in crate::mir::refs::expr_children(e) {
        vt_mutated_args(c, out);
    }
}

/// Every function `stmts` call directly.
pub(super) fn vt_callees<'a>(stmts: &'a [MirStmt], out: &mut BTreeSet<&'a str>) {
    fn walk<'a>(e: &'a MirExpr, out: &mut BTreeSet<&'a str>) {
        if let MirExprKind::Call { callee, .. } = &e.kind {
            out.insert(callee.as_str());
        }
        crate::mir::refs::expr_children(e).into_iter().for_each(|c| walk(c, out));
    }
    for_each_stmt(stmts, &mut |s| crate::mir::refs::stmt_parts(s).0.into_iter().for_each(|e| walk(e, out)));
}
