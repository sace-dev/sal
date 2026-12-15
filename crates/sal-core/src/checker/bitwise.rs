//! Integer-only bitwise operators, shifts, and the `rotateLeft` / `rotateRight` / `popCount` builtins.

use super::FnChecker;
use super::binary::check_binary_operands;
use super::const_eval::{ConstInt, fold_const_int};
use crate::ast::{BinOp, CallArg, Expr, ParamMode, Span, TypeExpr};
use crate::numeric::IntWidth;

/// Fixed-width integer width of `ty` (`Int` = `Int64`); units and non-integers yield `None`.
pub(super) fn integer_width(ty: &TypeExpr) -> Option<IntWidth> {
    match ty {
        TypeExpr::Named(name) => IntWidth::from_type_name(name),
        _ => None,
    }
}

/// Integer width of the base of `unit` type `ty` (following `unit` chains); `None` otherwise.
fn unit_int_base(checker: &FnChecker<'_>, ty: &TypeExpr) -> Option<IntWidth> {
    let mut cur = ty;
    for _ in 0..16 {
        let TypeExpr::Named(name) = cur else { return None };
        cur = &checker.table.units.get(name)?.base;
        if let Some(width) = integer_width(cur) {
            return Some(width);
        }
    }
    None
}

/// Constant value of a count expression (`5`, `30 + 5`, `0 - 1`, `8 as UInt32`).
// @sace-calls fold_const_int
fn const_count(count: &Expr) -> Option<i128> {
    let mut expr = count;
    while let Expr::Cast { expr: inner, .. } = expr {
        expr = inner;
    }
    match fold_const_int(expr, 0) {
        ConstInt::Value(n) => Some(n),
        ConstInt::NotConst | ConstInt::Overflow | ConstInt::DivByZero => None,
    }
}

/// Reject a constant shift or rotate count outside `0..bit_width` of `value_ty`.
// @sace-calls const_count
fn check_const_count(checker: &mut FnChecker<'_>, count: &Expr, value_ty: &TypeExpr, what: &str) {
    let (Some(width), Some(n)) = (integer_width(value_ty), const_count(count)) else {
        return;
    };
    let bits = i128::from(width.bit_width());
    if !(0..bits).contains(&n) {
        checker.push(
            count.span(),
            format!("{what} count `{n}` is out of range for `{value_ty}` (valid range 0..={})", bits - 1),
            None,
        );
    }
}

/// A count operand must match the value width or be `UInt32`.
fn count_type_ok(checker: &FnChecker<'_>, value_ty: &TypeExpr, count_ty: &TypeExpr) -> bool {
    integer_width(count_ty).is_some()
        && (checker.table.types_equal(value_ty, count_ty)
            || checker.table.types_equal(count_ty, &TypeExpr::named("UInt32")))
}

pub(super) fn check_bitwise_binary(
    checker: &mut FnChecker<'_>,
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    // @sace-calls integer_width, check_const_count, count_type_ok, check_binary_operands
    let hint = expected.filter(|t| integer_width(t).is_some());
    let (lt, rt) = check_binary_operands(checker, lhs, rhs, hint)?;
    if integer_width(&lt).is_none() || integer_width(&rt).is_none() {
        checker.push(
            span,
            format!("bitwise operator `{op}` requires integer operands (`Int`, `Int8`..`UInt64`), got `{lt}` and `{rt}`"),
            Some("bitwise operators reject `Float`, `Decimal`, `Bool`, `String`, units, and records".to_string()),
        );
        return None;
    }
    if matches!(op, BinOp::Shl | BinOp::Shr) {
        if !count_type_ok(checker, &lt, &rt) {
            checker.push(
                span,
                format!("shift count for `{lt}` must be `{lt}` or `UInt32`, got `{rt}`"),
                None,
            );
            return None;
        }
        check_const_count(checker, rhs, &lt, "shift");
    } else if !checker.table.types_equal(&lt, &rt) {
        checker.push(
            span,
            format!("cannot apply `{op}` to mismatched types `{lt}` and `{rt}`"),
            Some("convert widths explicitly with `as` if intended".to_string()),
        );
        return None;
    }
    Some(lt)
}

pub(super) fn check_bit_not(
    checker: &mut FnChecker<'_>,
    operand: &Expr,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let hint = expected.filter(|t| integer_width(t).is_some());
    let ty = checker.check_expr_expected(operand, hint)?;
    if integer_width(&ty).is_none() {
        checker.push(span, format!("`~` requires an integer operand, got `{ty}`"), None);
        return None;
    }
    Some(ty)
}

/// Type-check `rotateLeft(value, count)` / `rotateRight(value, count)`; an expected
/// integer type types an untyped value literal (`let x: UInt8 = rotateLeft(1, 3)`).
/// Extrema share the two read operands but require identical integer types.
pub(super) fn check_rotate_builtin_call(
    checker: &mut FnChecker<'_>,
    callee: &str,
    args: &[CallArg],
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<Option<TypeExpr>> {
    // @sace-calls integer_width, check_const_count, count_type_ok
    // @sace-calls unit_int_base
    if !matches!(callee, "rotateLeft" | "rotateRight" | "min" | "max" | "wrappingAdd" | "wrappingSub" | "wrappingMul") {
        return None;
    }
    if args.len() != 2 {
        checker.push(span, format!("`{callee}` expects 2 argument(s), got {}", args.len()), None);
        return Some(None);
    }
    for arg in args {
        if arg.mode != ParamMode::Read {
            checker.push(arg.span, format!("`{callee}` arguments are passed by `read`"), None);
        }
    }
    let hint = expected.filter(|t| integer_width(t).is_some());
    if matches!(callee, "min" | "max" | "wrappingAdd" | "wrappingSub" | "wrappingMul") {
        // P2-18a: `min` / `max` also order two values of one `unit` over an integer (`Millis`).
        let extremum = matches!(callee, "min" | "max");
        return Some(check_binary_operands(checker, &args[0].expr, &args[1].expr, hint).and_then(|(l, r)| {
            let same = checker.table.types_equal(&l, &r);
            let int = integer_width(&l).is_some() || (extremum && unit_int_base(checker, &l).is_some());
            if int && same {
                return Some(l);
            }
            let message = if same {
                let allowed = if extremum { "an integer type or a `unit` over one" } else { "an integer type" };
                format!("`{callee}` requires {allowed}, got `{l}`")
            } else {
                format!("`{callee}` requires identical integer types, got `{l}` and `{r}`")
            };
            checker.push(span, message, None);
            None
        }));
    }
    let Some(value_ty) = checker.check_expr_expected(&args[0].expr, hint) else {
        // Still report the count's own diagnostics.
        let _ = checker.check_expr(&args[1].expr);
        return Some(None);
    };
    let Some(count_ty) = checker.check_expr_expected(&args[1].expr, Some(&value_ty)) else {
        return Some(None);
    };
    if integer_width(&value_ty).is_none() {
        checker.push(args[0].span, format!("`{callee}` requires an integer value, got `{value_ty}`"), None);
        return Some(None);
    }
    if !count_type_ok(checker, &value_ty, &count_ty) {
        checker.push(
            args[1].span,
            format!("`{callee}` count for `{value_ty}` must be `{value_ty}` or `UInt32`, got `{count_ty}`"),
            None,
        );
        return Some(None);
    }
    check_const_count(checker, &args[1].expr, &value_ty, "rotate");
    Some(Some(value_ty))
}

/// Count bits in the operand's own width; all three results are Int.
pub(super) fn check_popcount_builtin_call(
    checker: &mut FnChecker<'_>,
    callee: &str,
    args: &[CallArg],
    span: Span,
) -> Option<Option<TypeExpr>> {
    // @sace-calls integer_width
    if !matches!(callee, "popCount" | "leadingZeros" | "trailingZeros") {
        return None;
    }
    let [arg] = args else {
        checker.push(span, format!("`{callee}` expects 1 argument(s), got {}", args.len()), None);
        return Some(None);
    };
    if arg.mode != ParamMode::Read {
        checker.push(arg.span, format!("`{callee}` arguments are passed by `read`"), None);
    }
    let Some(value_ty) = checker.check_expr(&arg.expr) else { return Some(None) };
    if integer_width(&value_ty).is_none() {
        checker.push(arg.span, format!("`{callee}` requires an integer value, got `{value_ty}`"), None);
        return Some(None);
    }
    Some(Some(TypeExpr::named("Int")))
}
