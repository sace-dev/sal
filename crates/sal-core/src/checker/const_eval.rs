use super::{FnChecker, MAX_CHECK_DEPTH};
use crate::ast::{BinOp, Expr, Span, TypeExpr, UnaryOp};
use crate::numeric::{Decimal128, IntWidth};

pub enum ConstInt {
    NotConst,
    Value(i128),
    Overflow,
    DivByZero,
}

pub fn fold_const_int(expr: &Expr, depth: usize) -> ConstInt {
    if depth >= MAX_CHECK_DEPTH {
        return ConstInt::NotConst;
    }
    match expr {
        Expr::IntLit(n, _) => ConstInt::Value(*n),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => match fold_const_int(expr, depth + 1) {
            ConstInt::Value(v) => v.checked_neg().map_or(ConstInt::Overflow, ConstInt::Value),
            other => other,
        },
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem),
            lhs,
            rhs,
            ..
        } => {
            let l = match fold_const_int(lhs, depth + 1) {
                ConstInt::Value(v) => v,
                other => return other,
            };
            let r = match fold_const_int(rhs, depth + 1) {
                ConstInt::Value(v) => v,
                other => return other,
            };
            match op {
                BinOp::Add => l.checked_add(r).map_or(ConstInt::Overflow, ConstInt::Value),
                BinOp::Sub => l.checked_sub(r).map_or(ConstInt::Overflow, ConstInt::Value),
                BinOp::Mul => l.checked_mul(r).map_or(ConstInt::Overflow, ConstInt::Value),
                BinOp::Div => {
                    if r == 0 {
                        ConstInt::DivByZero
                    } else if l == i128::MIN && r == -1 {
                        ConstInt::Overflow
                    } else {
                        l.checked_div(r).map_or(ConstInt::Overflow, ConstInt::Value)
                    }
                }
                BinOp::Rem => {
                    if r == 0 {
                        ConstInt::DivByZero
                    } else if l == i128::MIN && r == -1 {
                        ConstInt::Overflow
                    } else {
                        l.checked_rem(r).map_or(ConstInt::Overflow, ConstInt::Value)
                    }
                }
                _ => ConstInt::NotConst,
            }
        }
        _ => ConstInt::NotConst,
    }
}

pub fn check_int_literal(
    checker: &mut FnChecker<'_>,
    value: i128,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    if let Some(TypeExpr::Named(name)) = expected {
        // @sace-calls check_refined_const_value
        if checker.table.type_aliases.contains_key(name) {
            let target = TypeExpr::Named(name.clone());
            if !super::refined::check_refined_const_value(checker, value, &target, span) {
                return None;
            }
            return Some(target);
        }
        if let Some(width) = IntWidth::from_type_name(name) {
            if !width.in_range(value) {
                checker.push(
                    span,
                    format!(
                        "integer literal `{value}` is out of range for `{name}` (valid range {}..={})",
                        width.min_val(),
                        width.wide_max()
                    ),
                    None,
                );
                return None;
            }
            return Some(TypeExpr::Named(name.clone()));
        }
        if name == "Decimal" {
            if let Err(err) = Decimal128::from_scaled(value, 0) {
                checker.push(span, format!("integer literal `{value}` is out of range for `Decimal`: {err}"), None);
                return None;
            }
            return Some(TypeExpr::named("Decimal"));
        }
    }
    let default_width = IntWidth::Int64;
    if !default_width.in_range(value) {
        checker.push(
            span,
            format!(
                "integer literal `{value}` is out of range for `Int` (valid range {}..={})",
                default_width.min_val(),
                default_width.max_val()
            ),
            None,
        );
        return None;
    }
    Some(TypeExpr::named(default_width.type_name()))
}

pub fn check_const_int_for_type(
    checker: &mut FnChecker<'_>,
    expr: &Expr,
    ty: &TypeExpr,
    span: Span,
) -> bool {
    let TypeExpr::Named(name) = ty else {
        return true;
    };
    let Some(width) = checker.table.alias_base_width(ty) else {
        return true;
    };
    let base_name = match checker.table.peel_type_aliases(ty) {
        TypeExpr::Named(n) => n.as_str(),
        _ => name.as_str(),
    };
    match fold_const_int(expr, 0) {
        ConstInt::DivByZero => {
            checker.push(span, "constant integer division or remainder by zero", None);
            false
        }
        ConstInt::Value(v) if base_name != "Int" && !width.in_range(v) => {
            checker.push(
                span,
                format!(
                    "constant integer expression evaluates to `{v}`, which is out of range for `{name}` (valid range {}..={})",
                    width.min_val(),
                    width.wide_max()
                ),
                None,
            );
            false
        }
        // @sace-calls check_refined_const_value
        ConstInt::Value(v) if checker.table.is_refined_alias(ty) => {
            super::refined::check_refined_const_value(checker, v, ty, span)
        }
        ConstInt::Overflow if base_name != "Int" && width != IntWidth::UInt128 => {
            checker.push(span, format!("constant integer expression overflows `{name}`"), None);
            false
        }
        _ => true,
    }
}

pub fn check_float_literal(
    checker: &mut FnChecker<'_>,
    raw: &str,
    negated: bool,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    if let Some(TypeExpr::Named(name)) = expected {
        if name == "Decimal" {
            let text = if negated { format!("-{raw}") } else { raw.to_string() };
            if let Err(err) = Decimal128::parse_str(&text) {
                checker.push(span, format!("invalid `Decimal` literal `{text}`: {err}"), None);
                return None;
            }
            return Some(TypeExpr::named("Decimal"));
        }
        if matches!(name.as_str(), "Float32" | "FiniteFloat32") {
            let text = if negated { format!("-{raw}") } else { raw.to_string() };
            if !text.parse::<f32>().is_ok_and(f32::is_finite) {
                checker.push(span, format!("float literal `{text}` overflows `{name}`"), None);
                return None;
            }
            return Some(TypeExpr::Named(name.clone()));
        }
        if matches!(name.as_str(), "Float" | "Float64" | "FiniteFloat64") {
            return Some(TypeExpr::Named(name.clone()));
        }
    }
    Some(TypeExpr::named("Float"))
}

pub fn check_try_expr(
    checker: &mut FnChecker<'_>,
    expr: &Expr,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let try_hint = expected.and_then(|exp_t| match &checker.sig.ret {
        TypeExpr::Generic { name, args } if name == "Result" && args.len() == 2 => {
            Some(TypeExpr::Generic {
                name: "Result".to_string(),
                args: vec![exp_t.clone(), args[1].clone()],
            })
        }
        TypeExpr::Generic { name, args } if name == "Option" && args.len() == 1 => {
            Some(TypeExpr::Generic {
                name: "Option".to_string(),
                args: vec![exp_t.clone()],
            })
        }
        _ => None,
    });
    // @sace-calls check_expr_for_sink
    let inner_ty = checker.check_expr_for_sink(expr, try_hint.as_ref())?;
    match &inner_ty {
        TypeExpr::Generic { name, args }
            if (name == "Result" && args.len() == 2) || (name == "Option" && args.len() == 1) =>
        {
            let ret_ok = match (name.as_str(), &checker.sig.ret) {
                ("Option", TypeExpr::Generic { name: rname, args: rargs }) => {
                    rname == "Option" && rargs.len() == 1
                }
                ("Result", TypeExpr::Generic { name: rname, args: rargs }) => {
                    rname == "Result"
                        && rargs.len() == 2
                        && checker.table.types_equal(&args[1], &rargs[1])
                }
                _ => false,
            };
            if !ret_ok {
                checker.push(
                    span,
                    format!(
                        "`try` on `{inner_ty}` requires enclosing function `{}` to return a compatible `{name}` type, got `{}`",
                        checker.sig.name, checker.sig.ret
                    ),
                    Some(format!("change `{}` return type to `{name}<...>`", checker.sig.name)),
                );
                return None;
            }
            args.first().cloned()
        }
        _ => {
            checker.push(
                span,
                format!("`try` requires `Result<T, E>` or `Option<T>`, got `{inner_ty}`"),
                None,
            );
            None
        }
    }
}

pub(super) fn check_old_expr(
    checker: &mut FnChecker<'_>,
    expr: &Expr,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    if !checker.in_ensures {
        checker.push(span, "`old(...)` is only allowed inside `ensures` contract clauses", None);
        return checker.check_expr_expected(expr, expected);
    }
    let mut roots = std::collections::BTreeSet::new();
    super::exprs::collect_expr_root_vars(expr, &mut roots);
    // `old(...)` is evaluated at function entry, where only parameters exist; pattern and
    // other contract-local bindings (ids after the parameters) have no entry value.
    let param_count = u64::try_from(checker.sig.params.len()).unwrap_or(u64::MAX);
    if let Some(local) = roots
        .iter()
        .find(|root| *root != "result" && checker.locals.get(*root).is_some_and(|b| b.id >= param_count))
    {
        checker.push(
            span,
            format!("`old(...)` may only reference function parameters, not the local binding `{local}`"),
            Some("move the `old(...)` around the parameter the binding came from".to_string()),
        );
        return None;
    }
    let has_result_param = checker.sig.params.iter().any(|p| p.name == "result");
    let saved_result = if has_result_param {
        None
    } else {
        if roots.contains("result") {
            checker.push(
                span,
                "cannot reference `result` inside `old(...)` because `old(...)` is evaluated at function entry",
                None,
            );
            return None;
        }
        checker.locals.remove("result")
    };
    let (prev_ensures, prev_spec) = (checker.in_ensures, checker.spec);
    checker.in_ensures = false;
    // An entry snapshot may allocate the value it snapshots (`old(makeOwn())`), nothing more.
    if prev_spec == Some(super::loops::SpecContext::Pure) {
        checker.spec = Some(super::loops::SpecContext::Snapshot);
    }
    let ty = checker.check_expr_expected(expr, expected);
    (checker.in_ensures, checker.spec) = (prev_ensures, prev_spec);
    if let Some(binding) = saved_result {
        checker.locals.insert("result".to_string(), binding);
    }
    ty
}
