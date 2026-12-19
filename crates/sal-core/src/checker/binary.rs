//! Binary operators: arithmetic, string concatenation, comparison, short-circuit logic and bitwise dispatch.

use super::bitwise::check_bitwise_binary;
use super::const_eval::check_const_int_for_type;
use super::traits::StructuralTrait;
use super::{FnChecker, table};
use crate::ast::{BinOp, Expr, Span, TypeExpr};

pub(super) fn check_binary_operands(
    checker: &mut FnChecker<'_>,
    lhs: &Expr,
    rhs: &Expr,
    num_hint: Option<&TypeExpr>,
) -> Option<(TypeExpr, TypeExpr)> {
    fn hint_priority(expr: &Expr) -> u8 {
        match expr {
            Expr::Var(n, _) if n == "None" => 2,
            Expr::Call { callee, .. } if matches!(callee.as_str(), "None" | "Ok" | "Err") => 2,
            Expr::Call { callee, args, .. } if callee == "Some" => {
                args.iter().map(|a| hint_priority(&a.expr)).max().unwrap_or(0)
            }
            _ if expr.is_untyped_numeric() => 1,
            // `[1, 2]` takes its sibling's array type, like a lone untyped literal.
            Expr::ArrayLit { elements, .. } => elements.iter().map(hint_priority).min().unwrap_or(0),
            _ => 0,
        }
    }
    if num_hint.is_none() && hint_priority(lhs) > hint_priority(rhs) {
        let rt = checker.check_expr(rhs)?;
        let l_hint = checker.table.peel_type_aliases(&rt).clone();
        let lt = checker.check_expr_expected(lhs, Some(&l_hint))?;
        Some((lt, rt))
    } else {
        let lt = checker.check_expr_expected(lhs, num_hint)?;
        let peeled_lt = checker.table.peel_type_aliases(&lt).clone();
        let r_hint = if checker.table.is_numeric_type(&lt)
            || matches!(&lt, TypeExpr::Array { .. })
            || matches!(&lt, TypeExpr::Generic { name, .. } if name == "Option" || name == "Result")
        {
            Some(&peeled_lt)
        } else {
            num_hint
        };
        let rt = checker.check_expr_expected(rhs, r_hint)?;
        Some((lt, rt))
    }
}

fn check_arith_binary(
    checker: &mut FnChecker<'_>,
    full_expr: &Expr,
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let num_hint = expected
        .map(|t| checker.table.peel_type_aliases(t))
        .filter(|t| checker.table.is_numeric_type(t));
    let (lt, rt) = check_binary_operands(checker, lhs, rhs, num_hint)?;
    if op == BinOp::Add && lt == TypeExpr::named("String") && rt == TypeExpr::named("String") {
        if checker.in_contract {
            checker.push(span, "specification expressions must be pure (no effects or edit)".to_string(), None);
        }
        if !checker.sig.effects.effects.contains("alloc") {
            checker.push(
                span,
                format!(
                    "effect violation: `{}` (effects {}) cannot concatenate `String` with `+` (requires `[alloc]`)",
                    checker.sig.name, checker.sig.effects
                ),
                Some(format!("add `alloc` to `{}` effects", checker.sig.name)),
            );
        }
        return Some(TypeExpr::named("String"));
    }
    if !checker.table.types_equal(&lt, &rt) {
        let hint = if op == BinOp::Add && (lt == TypeExpr::named("String") || rt == TypeExpr::named("String")) {
            "string concatenation (`+` and `$\"...\"`) requires `String` operands".to_string()
        } else {
            "convert widths or units explicitly with `as` if intended".to_string()
        };
        checker.push(span, format!("cannot apply `{op}` to mismatched types `{lt}` and `{rt}`"), Some(hint));
        return None;
    }
    if !checker.table.is_numeric_type(&lt) {
        checker.push(span, format!("arithmetic operator `{op}` requires numeric type, got `{lt}`"), None);
        return None;
    }
    if matches!(op, BinOp::Div | BinOp::Rem)
        && matches!(checker.table.peel_units(&lt), TypeExpr::Named(n) if n == "Decimal")
    {
        checker.push(span, format!("operator `{op}` is not supported on exact `Decimal` without explicit rounding"), None);
        return None;
    }
    if matches!(op, BinOp::Rem) && checker.table.contains_float(&lt) {
        checker.push(span, format!("operator `%` is not supported on floating-point `{lt}`: no target implements a float remainder"), None);
        return None;
    }
    let res_ty = checker.table.peel_type_aliases(&lt).clone();
    if !check_const_int_for_type(checker, full_expr, &res_ty, span) {
        return None;
    }
    Some(res_ty)
}

pub(super) fn check_binary_expr(
    checker: &mut FnChecker<'_>,
    full_expr: &Expr,
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    match op {
        // @sace-calls check_arith_binary
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
            check_arith_binary(checker, full_expr, op, lhs, rhs, span, expected)
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (lt, rt) = check_binary_operands(checker, lhs, rhs, None)?;
            if table::contains_secret(checker.table, &lt)
                || table::contains_secret(checker.table, &rt)
            {
                checker.push(
                    span,
                    format!("information-flow violation: cannot compare secret-containing values `{lt}` and `{rt}` with `{op}`"),
                    // @sace-calls secret_compare_hint
                    Some(super::hints::secret_compare_hint()),
                );
                return None;
            }
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                if checker.table.is_must_type(&lt) || checker.table.is_must_type(&rt) {
                    checker.push(
                        span,
                        format!("cannot compare linear `must` values `{lt}` and `{rt}` with `{op}`"),
                        Some("pattern-match or destructure linear `must` values instead of comparing them".to_string()),
                    );
                    return None;
                }
                if !checker.table.types_equal(&lt, &rt) {
                    checker.push(span, format!("cannot compare `{lt}` and `{rt}` with `{op}`"), None);
                    return None;
                }
            } else if !checker.table.types_equal(&lt, &rt) {
                checker.push(span, format!("ordering `{op}` requires matching types, got `{lt}` and `{rt}`"), None);
                return None;
            }
            // Structural `Eq` / `Ord`: never on opaque type parameters, handles or floats
            // nested in aggregates.
            // @sace-calls structural_trait_violation
            let tr = if matches!(op, BinOp::Eq | BinOp::Ne) { StructuralTrait::Eq } else { StructuralTrait::Ord };
            if let Some(why) = checker.table.structural_trait_violation(&lt, tr) {
                checker.push(span, format!("cannot apply `{op}` to `{lt}`: {why}"), None);
                return None;
            }
            Some(TypeExpr::named("Bool"))
        }
        BinOp::And | BinOp::Or | BinOp::Implies => {
            let lt = checker.check_expr(lhs);
            let before_rhs = checker.moved_ids.clone();
            // The right operand is conditional: its divergence never ends the enclosing path.
            let lhs_diverged = std::mem::take(&mut checker.diverged_expr);
            let rt = checker.check_expr(rhs);
            checker.diverged_expr = lhs_diverged;
            if checker.moved_ids != before_rhs {
                checker.push(
                    rhs.span(),
                    format!("cannot move (`take`) a value inside the right-hand side of short-circuit `{op}`"),
                    Some("move linear values outside short-circuit logical expressions".to_string()),
                );
                checker.moved_ids = before_rhs;
            }
            let (Some(lt), Some(rt)) = (lt, rt) else {
                return None;
            };
            if lt != TypeExpr::named("Bool") || rt != TypeExpr::named("Bool") {
                checker.push(span, format!("logical `{op}` requires `Bool` operands, got `{lt}` and `{rt}`"), None);
                return None;
            }
            Some(TypeExpr::named("Bool"))
        }
        // @sace-calls check_bitwise_binary
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => check_bitwise_binary(checker, op, lhs, rhs, span, expected),
    }
}
