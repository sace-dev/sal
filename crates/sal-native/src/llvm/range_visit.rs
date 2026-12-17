//! The traversal under [`super::range`]: every expression, escaping place and assignment target
//! of a `SAL-MIR` body, and the locals a body writes.

use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirStmt};
use std::collections::BTreeSet;

/// One use of a local reached by [`range_visit_expr`] / [`range_visit_stmts`].
#[derive(Clone, Copy)]
pub(super) enum Touch<'m> {
    /// An expression node (every sub-expression is visited).
    Read(&'m MirExpr),
    /// A place passed by address (`edit` argument, `arraySet`, `Drop`): may be overwritten.
    Escape(&'m MirPlace),
    /// The target of an `Assign`.
    Write(&'m MirPlace),
}

/// Calls `f` on `e`, on every nested sub-expression, and on every `edit` place argument.
pub(super) fn range_visit_expr<'m>(e: &'m MirExpr, f: &mut dyn FnMut(Touch<'m>)) {
    f(Touch::Read(e));
    match &e.kind {
        MirExprKind::Field { base: x, .. }
        | MirExprKind::Unary { operand: x, .. }
        | MirExprKind::Cast(x)
        | MirExprKind::BitCount(_, x)
        | MirExprKind::OwnNew(x)
        | MirExprKind::Unbox { boxed: x, .. }
        | MirExprKind::DeepClone(x) => range_visit_expr(x, f),
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => {
            range_visit_expr(a, f);
            range_visit_expr(b, f);
        }
        MirExprKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    MirArg::Value(x) => range_visit_expr(x, f),
                    MirArg::Place(p) => f(Touch::Escape(p)),
                }
            }
        }
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } => {
            for x in args {
                range_visit_expr(x, f);
            }
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            for (_, x) in fields {
                range_visit_expr(x, f);
            }
        }
        _ => {}
    }
}

/// Calls `f` on every expression, escaping place, and assignment target in `stmts` (recursively).
pub(super) fn range_visit_stmts<'m>(stmts: &'m [MirStmt], f: &mut dyn FnMut(Touch<'m>)) {
    for stmt in stmts {
        match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::Expr(e) | MirStmt::TrapIf { cond: e, .. } | MirStmt::Return(Some(e)) => {
                range_visit_expr(e, f);
            }
            MirStmt::Assign { place, value } => {
                f(Touch::Write(place));
                range_visit_expr(value, f);
            }
            MirStmt::If { cond, then_body, else_body } => {
                range_visit_expr(cond, f);
                range_visit_stmts(then_body, f);
                range_visit_stmts(else_body, f);
            }
            MirStmt::While { cond, body } => {
                range_visit_expr(cond, f);
                range_visit_stmts(body, f);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                range_visit_expr(start, f);
                range_visit_expr(end, f);
                range_visit_stmts(body, f);
            }
            MirStmt::Match { scrutinee, arms } => {
                range_visit_expr(scrutinee, f);
                for arm in arms {
                    range_visit_stmts(&arm.body, f);
                }
            }
            MirStmt::ArraySet { place, index, value } => {
                // A slice store writes the pointee, never the descriptor or its length.
                if !matches!(place.ty, sal_mir::mir::MirType::Slice(_)) {
                    f(Touch::Escape(place));
                }
                range_visit_expr(index, f);
                range_visit_expr(value, f);
            }
            MirStmt::Drop(place) => f(Touch::Escape(place)),
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) => {}
        }
    }
}

// @sace-calls range_visit_stmts
// @sace-calls collect_for_vars
/// Root locals of every `Assign` target and nested `for` variable in `stmts`.
pub(super) fn assigned_locals(stmts: &[MirStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    range_visit_stmts(stmts, &mut |t| {
        if let Touch::Write(p) = t {
            out.insert(p.local.clone());
        }
    });
    collect_for_vars(stmts, &mut out);
    out
}

fn collect_for_vars(stmts: &[MirStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            MirStmt::ForRange { var, body, .. } => {
                out.insert(var.clone());
                collect_for_vars(body, out);
            }
            MirStmt::While { body, .. } => collect_for_vars(body, out),
            MirStmt::If { then_body, else_body, .. } => {
                collect_for_vars(then_body, out);
                collect_for_vars(else_body, out);
            }
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| collect_for_vars(&a.body, out)),
            _ => {}
        }
    }
}
