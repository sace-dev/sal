//! Expression-valued `if` / `match`.
//!
//! Branches reuse the statement checkers so `must` conservation, pattern binding and
//! exhaustiveness stay identical; each branch must end in a value expression or diverge
//! (`return`, `break`, `continue`), which gives it the internal type `Never`.

use super::FnChecker;
use super::exprs::{collect_expr_root_vars, expr_contains_try};
use super::match_stmt::check_match_stmt;
use crate::ast::{Expr, Span, Stmt, TypeExpr};
use std::collections::BTreeSet;

/// Internal bottom type of diverging branches; it unifies with every type.
/// `<never>` is not a valid identifier, so no user declaration can spell (and forge) it.
pub(crate) const NEVER: &str = "<never>";

pub(crate) fn is_never(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(name) if name == NEVER)
}

/// The built-in `None` (`None` or `None()`), not shadowed by a local of that name.
fn is_bare_none(checker: &FnChecker<'_>, expr: &Expr) -> bool {
    let named = match expr {
        Expr::Var(name, _) => name == "None",
        Expr::Call { callee, args, type_args, .. } => callee == "None" && args.is_empty() && type_args.is_empty(),
        _ => false,
    };
    named && !checker.locals.contains_key("None") && !checker.table.variants_to_choice.contains_key("None")
}

/// Value results collected from the non-diverging branches of one `if`/`match` expression.
pub(super) struct BranchValues {
    expected: Option<TypeExpr>,
    types: Vec<(TypeExpr, Span)>,
    literals: Vec<(Expr, Span)>,
    failed: bool,
}

/// Checks one branch body. Without `values` this is a plain statement block.
/// Returns true when the branch diverges on every path.
// @sace-calls check_own_copy
pub(super) fn check_branch_body(
    checker: &mut FnChecker<'_>,
    body: &[Stmt],
    span: Span,
    values: Option<&mut BranchValues>,
) -> bool {
    let Some(values) = values else {
        checker.push_defer_frame();
        let diverged = checker.check_stmts(body);
        checker.pop_defer_frame(!diverged, span);
        return diverged;
    };
    if checker.in_contract && !matches!(body, [Stmt::Expr { .. }]) {
        checker.push(span, "branches of `if`/`match` expressions inside contracts must be a single value expression", None);
        values.failed = true;
        return false;
    }
    let Some((tail, init)) = body.split_last() else {
        checker.push(span, "a branch of an `if`/`match` expression must produce a value", None);
        values.failed = true;
        return false;
    };
    // Bindings from here on die with the branch.
    let watermark = checker.next_binding_id;
    checker.push_defer_frame();
    if checker.check_stmts(init) { checker.pop_defer_frame(false, span); return true; }
    if let Stmt::Expr { expr, span } = tail {
        // Delay plain integer tails (and, without an expected type, a bare `None`: P2-17d) until
        // all live siblings (including pattern bindings) have been checked, so they take the
        // siblings' type. No variable lookups or effects are deferred.
        // @sace-calls is_bare_none
        if matches!(expr, Expr::IntLit(..))
            || matches!(expr, Expr::Unary { op: crate::ast::UnaryOp::Neg, expr, .. } if matches!(expr.as_ref(), Expr::IntLit(..)))
            || (values.expected.is_none() && is_bare_none(checker, expr))
        {
            values.literals.push((expr.clone(), *span));
            checker.pop_defer_frame(true, *span);
            return false;
        }
        // A `must` result is judged once, at the whole expression's sink position.
        // @sace-calls check_expr_for_sink
        let ty = checker.check_expr_for_sink(expr, values.expected.as_ref());
        if std::mem::take(&mut checker.diverged_expr) { checker.pop_defer_frame(false, *span); return true; }
        match ty {
            Some(ty) => {
                checker.check_branch_view_result(expr, &ty, watermark, *span);
                // The value leaves the branch: `SAL-MIR` deep-clones an `Own`-holding place unless
                // it is a plain local declared in this branch, which moves (P1-A2).
                let moves = expr.root_var().and_then(|r| checker.locals.get(r)).is_some_and(|b| b.id >= watermark);
                checker.check_own_copy(expr, &ty, *span, moves);
                values.types.push((ty, *span));
            }
            None => values.failed = true,
        }
        checker.pop_defer_frame(true, *span);
        return false;
    }
    let diverged = checker.check_stmts(std::slice::from_ref(tail));
    checker.pop_defer_frame(!diverged, span);
    if diverged { return true; }
    checker.push(
        tail.span(),
        "a branch of an `if`/`match` expression must end with a value, `return`, `break`, or `continue`",
        None,
    );
    values.failed = true;
    false
}

/// Type-checks an `Expr::If` / `Expr::Match`; all-diverging expressions have type `Never`.
/// Divergence of earlier, unconditionally evaluated sibling expressions is preserved, and
/// only the unconditional parts of this expression (its condition or scrutinee, or every
/// branch together) can mark it as diverging.
// @sace-calls branch_expr_type
pub(super) fn check_branch_expr(
    checker: &mut FnChecker<'_>,
    expr: &Expr,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let prev_diverged = std::mem::take(&mut checker.diverged_expr);
    let ty = branch_expr_type(checker, expr, expected);
    checker.diverged_expr |= prev_diverged;
    ty
}

// @sace-calls check_match_stmt
// @sace-calls unify_branch_types
fn branch_expr_type(
    checker: &mut FnChecker<'_>,
    expr: &Expr,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let mut values = BranchValues {
        expected: expected.cloned(),
        types: Vec::new(),
        literals: Vec::new(),
        failed: false,
    };
    let (keyword, all_diverged) = match expr {
        Expr::If { cond, then_body, else_body, span } => {
            if else_body.is_empty() {
                let _ = checker.check_expr(cond);
                checker.push(
                    *span,
                    "`if` expression requires an `else` branch",
                    Some("add `else` with a value so every path produces one".to_string()),
                );
                return None;
            }
            ("if", checker.check_if_stmt(cond, then_body, else_body, *span, Some(&mut values)))
        }
        Expr::Match { scrutinee, arms, span } => {
            ("match", check_match_stmt(checker, scrutinee, arms, *span, Some(&mut values)))
        }
        _ => return checker.check_expr_expected(expr, expected),
    };
    let sibling = values.types.first().map(|(ty, _)| ty.clone());
    for (literal, span) in values.literals {
        let ty = checker.check_expr_for_sink(&literal, sibling.as_ref().or(expected))?;
        values.types.push((ty, span));
    }
    if all_diverged {
        checker.diverged_expr = true;
        return Some(TypeExpr::named(NEVER));
    }
    if values.failed {
        return None;
    }
    unify_branch_types(checker, keyword, values.types)
}

fn unify_branch_types(
    checker: &mut FnChecker<'_>,
    keyword: &str,
    types: Vec<(TypeExpr, Span)>,
) -> Option<TypeExpr> {
    let mut result: Option<TypeExpr> = None;
    for (ty, span) in types {
        // Branches join to the wider type in either order (`Fn` / `FnOnce`, effect subsets).
        // @sace-calls type_join
        let joined = match &result {
            _ if is_never(&ty) => continue,
            None => ty,
            Some(prev) => match checker.table.type_join(prev, &ty) {
                Some(joined) => joined,
                None => {
                    checker.push(
                        span,
                        format!("`{keyword}` expression branches have mismatched types: `{prev}` and `{ty}`"),
                        Some("make every branch produce the same type".to_string()),
                    );
                    return None;
                }
            },
        };
        result = Some(joined);
    }
    Some(result.unwrap_or_else(|| TypeExpr::named(NEVER)))
}

/// Visits the direct sub-expressions and statements of a compound (`if`, `match`,
/// array literal) expression.
// @sace-calls walk_stmts
pub(super) fn walk_branch_expr(expr: &Expr, on_stmt: &mut dyn FnMut(&Stmt), on_expr: &mut dyn FnMut(&Expr)) {
    match expr {
        Expr::If { cond, then_body, else_body, .. } => {
            on_expr(cond);
            walk_stmts(then_body, on_stmt, on_expr);
            walk_stmts(else_body, on_stmt, on_expr);
        }
        Expr::Match { scrutinee, arms, .. } => {
            on_expr(scrutinee);
            for arm in arms {
                walk_stmts(&arm.body, on_stmt, on_expr);
            }
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(on_expr),
        _ => on_expr(expr),
    }
}

fn walk_stmts(stmts: &[Stmt], on_stmt: &mut dyn FnMut(&Stmt), on_expr: &mut dyn FnMut(&Expr)) {
    for stmt in stmts {
        on_stmt(stmt);
        match stmt {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => on_expr(value),
            Stmt::Assign { target, value, .. } => {
                on_expr(target);
                on_expr(value);
            }
            Stmt::Return { value, .. } => {
                if let Some(value) = value {
                    on_expr(value);
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                on_expr(cond);
                walk_stmts(then_body, on_stmt, on_expr);
                walk_stmts(else_body, on_stmt, on_expr);
            }
            Stmt::While { cond, body, .. } => {
                on_expr(cond);
                walk_stmts(body, on_stmt, on_expr);
            }
            Stmt::ForRange { start, end, body, .. } => {
                on_expr(start);
                on_expr(end);
                walk_stmts(body, on_stmt, on_expr);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                on_expr(scrutinee);
                for arm in arms {
                    walk_stmts(&arm.body, on_stmt, on_expr);
                }
            }
            Stmt::Defer { body, .. } => walk_stmts(body, on_stmt, on_expr),
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

/// True when evaluating the branch expression may leave the enclosing expression early
/// (`try`, `return`, `break`, `continue`), like a `try` inside a call argument.
// @sace-calls walk_branch_expr
pub(super) fn branch_expr_may_exit(expr: &Expr) -> bool {
    let mut exits = false;
    let mut on_stmt = |stmt: &Stmt| {
        if matches!(stmt, Stmt::Return { .. } | Stmt::Break(_) | Stmt::Continue(_)) {
            exits = true;
        }
    };
    let mut has_try = false;
    walk_branch_expr(expr, &mut on_stmt, &mut |e| has_try |= expr_contains_try(e));
    exits || has_try
}

/// Collects every root variable read anywhere inside the branch expression.
pub(super) fn collect_branch_root_vars(expr: &Expr, out: &mut BTreeSet<String>) {
    walk_branch_expr(expr, &mut |_| {}, &mut |e| collect_expr_root_vars(e, out));
}
