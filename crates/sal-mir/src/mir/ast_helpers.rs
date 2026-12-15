//! Pure AST scans used by checked AST → `SAL-MIR` lowering.
//!
//! [`unwrap_unit_type`] resolves `unit` aliases and `Secret<T>` to a layout type,
//! [`is_pure_int_expr`] / [`is_float_lit_expr`] classify untyped literal shapes for casts, and
//! [`module_uses_decimal`] is the module-level `Decimal128` usage scan: a module that never
//! mentions `Decimal` (in a type, a `decimal*` builtin, or a `sal_rt_dec_*` extern) needs no
//! frame-scoped `Decimal128` handle marks or releases at all.

use std::collections::BTreeMap;
use sal_core::ast::{BinOp, Expr, Item, Module, Stmt, TypeExpr, UnaryOp};

/// Resolve `ty` through nominal `unit` aliases and `Secret<T>` wrappers (at most 16 hops) to
/// the type that determines its layout.
pub(super) fn unwrap_unit_type<'a>(ty: &'a TypeExpr, units: &'a BTreeMap<String, TypeExpr>) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named(name) => match units.get(name) {
                Some(base) => cur = base,
                None => break,
            },
            TypeExpr::Generic { name, args } if name == "Secret" && args.len() == 1 => {
                cur = &args[0];
            }
            TypeExpr::Generic { .. } | TypeExpr::Array { .. } | TypeExpr::Fn { .. } => break,
        }
    }
    cur
}

/// Resolve `ty` through nominal `unit` aliases only (at most 16 hops), keeping `Secret<T>`.
pub(super) fn unwrap_unit_alias<'a>(ty: &'a TypeExpr, units: &'a BTreeMap<String, TypeExpr>) -> &'a TypeExpr {
    let mut cur = ty;
    for _ in 0..16 {
        match cur {
            TypeExpr::Named(name) => match units.get(name) {
                Some(base) => cur = base,
                None => break,
            },
            _ => break,
        }
    }
    cur
}

/// `true` if the type expression names `Decimal` anywhere.
fn type_expr_mentions_decimal(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(name) => name == "Decimal",
        TypeExpr::Generic { args, .. } => args.iter().any(type_expr_mentions_decimal),
        TypeExpr::Array { elem, .. } => type_expr_mentions_decimal(elem),
        TypeExpr::Fn { .. } => false,
    }
}

/// True iff `expr` consists solely of untyped integer literals and integer arithmetic (no floats).
#[must_use]
pub(super) fn is_pure_int_expr(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _) => true,
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => is_pure_int_expr(expr),
        Expr::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem, lhs, rhs, .. } => {
            is_pure_int_expr(lhs) && is_pure_int_expr(rhs)
        }
        _ => false,
    }
}

fn expr_mentions_decimal(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _)
        | Expr::Var(_, _)
        | Expr::Closure { .. } => false,
        Expr::UnitWrap { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. } => expr_mentions_decimal(expr),
        Expr::Cast { expr, ty, .. } => {
            type_expr_mentions_decimal(ty) || expr_mentions_decimal(expr)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_decimal(lhs) || expr_mentions_decimal(rhs)
        }
        Expr::Call { callee, args, .. } => {
            callee.starts_with("decimal")
                || callee.starts_with("sal_rt_dec_")
                || args.iter().any(|a| expr_mentions_decimal(&a.expr))
        }
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            expr_mentions_decimal(receiver)
                || args.iter().any(|a| expr_mentions_decimal(&a.expr))
        }
        // @sace-calls stmts_mention_decimal
        Expr::If { cond, then_body, else_body, .. } => {
            expr_mentions_decimal(cond)
                || stmts_mention_decimal(then_body)
                || stmts_mention_decimal(else_body)
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_mentions_decimal(scrutinee) || arms.iter().any(|arm| stmts_mention_decimal(&arm.body))
        }
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_mentions_decimal),
    }
}

/// True iff `expr` is a direct float literal or negated float literal.
#[must_use]
pub(super) fn is_float_lit_expr(expr: &Expr) -> bool {
    match expr {
        Expr::FloatLit(_, _, _) => true,
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => matches!(expr.as_ref(), Expr::FloatLit(_, _, _)),
        _ => false,
    }
}

fn stmts_mention_decimal(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(type_expr_mentions_decimal) || expr_mentions_decimal(value)
        }
        Stmt::Assign { target, value, .. } => {
            expr_mentions_decimal(target) || expr_mentions_decimal(value)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_mentions_decimal(cond)
                || stmts_mention_decimal(then_body)
                || stmts_mention_decimal(else_body)
        }
        Stmt::While { cond, body, .. } => {
            expr_mentions_decimal(cond) || stmts_mention_decimal(body)
        }
        Stmt::ForRange { start, end, body, .. } => {
            expr_mentions_decimal(start) || expr_mentions_decimal(end) || stmts_mention_decimal(body)
        }
        Stmt::Defer { body, .. } => stmts_mention_decimal(body),
        Stmt::Break(_) | Stmt::Continue(_) => false,
        Stmt::Match { scrutinee, arms, .. } => {
            expr_mentions_decimal(scrutinee)
                || arms.iter().any(|arm| stmts_mention_decimal(&arm.body))
        }
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_mentions_decimal),
        Stmt::Expr { expr, .. } => expr_mentions_decimal(expr),
    })
}

/// `true` if any item of `sal_mod` mentions `Decimal128` values.
#[must_use]
pub fn module_uses_decimal(sal_mod: &Module) -> bool {
    sal_mod.items.iter().any(|item| match item {
        Item::Unit(u) => type_expr_mentions_decimal(&u.base),
        Item::Record(r) => r.fields.iter().any(|f| type_expr_mentions_decimal(&f.ty)),
        Item::Choice(c) => c
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|f| type_expr_mentions_decimal(&f.ty))),
        Item::Fn(f) => {
            f.sig.params.iter().any(|p| type_expr_mentions_decimal(&p.ty))
                || type_expr_mentions_decimal(&f.sig.ret)
                || stmts_mention_decimal(&f.body)
                || f.contracts.iter().any(|c| match c {
                    sal_core::ast::ContractClause::Requires(e, _)
                    | sal_core::ast::ContractClause::Ensures(e, _) => expr_mentions_decimal(e),
                })
        }
        Item::ExternFn(sig) => {
            sig.name.starts_with("sal_rt_dec_")
                || sig.params.iter().any(|p| type_expr_mentions_decimal(&p.ty))
                || type_expr_mentions_decimal(&sig.ret)
        }
        Item::Interface(_) | Item::Test(_) | Item::Law(_) => false,
    })
}

#[cfg(test)]
mod tests {
    use super::{is_float_lit_expr, is_pure_int_expr, module_uses_decimal, unwrap_unit_type};
    use sal_core::ast::{Expr, Item, Stmt, TypeExpr};
    use sal_core::parse_module;
    use std::collections::BTreeMap;

    // @sace-calls module_uses_decimal
    #[test]
    fn decimal_mentions_are_detected_in_types_bodies_and_builtins() -> Result<(), String> {
        let plain = "function f(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";
        let typed = "function f(x: Int) returns Int\n  effects none\ndo\n  let d: Decimal = 1.5\n  return x\nend\n";
        let builtin = "function f(x: Int) returns Int\n  effects none\ndo\n  return decimalMantissa(decimalFromInt(x))\nend\n";
        let field = "record Price\n  amount: Decimal\nend\nfunction f(x: Int) returns Int\n  effects none\ndo\n  return x\nend\n";
        for (src, want) in [(plain, false), (typed, true), (builtin, true), (field, true)] {
            let module = parse_module(src).map_err(|e| e.to_string())?;
            assert_eq!(module_uses_decimal(&module), want, "{src}");
        }
        Ok(())
    }

    /// The `let` initializers of the single function in `body`, in order.
    fn lets(body: &str) -> Result<Vec<Expr>, String> {
        let src = format!("record P\n  q: Int\nend\nfunction f(p: P) returns Int\n  effects none\ndo\n{body}  return 0\nend\n");
        let module = parse_module(&src).map_err(|e| e.to_string())?;
        let Some(Item::Fn(f)) = module.items.iter().find(|i| matches!(i, Item::Fn(_))) else {
            return Err("expected a function".to_string());
        };
        Ok(f.body.iter().filter_map(|s| if let Stmt::Let { value, .. } = s { Some(value.clone()) } else { None }).collect())
    }

    // @sace-calls lets
    // @sace-calls is_pure_int_expr
    // @sace-calls is_float_lit_expr
    #[test]
    fn literal_shape_predicates_classify_untyped_literals() -> Result<(), String> {
        let e = lets("  let a = 1 + 2 * -3\n  let b = 1.5\n  let c = -2.5\n  let d = 1 + 0.5\n")?;
        let [a, b, c, d] = e.as_slice() else { return Err(format!("expected 4 lets, got {}", e.len())) };
        assert!(is_pure_int_expr(a) && !is_pure_int_expr(b) && !is_pure_int_expr(d));
        assert!(is_float_lit_expr(b) && is_float_lit_expr(c) && !is_float_lit_expr(a) && !is_float_lit_expr(d));
        Ok(())
    }

    // @sace-calls unwrap_unit_type
    #[test]
    fn unit_aliases_and_secret_wrappers_unwrap_to_their_layout_type() {
        let named = |n: &str| TypeExpr::Named(n.to_string());
        let secret = |t: TypeExpr| TypeExpr::Generic { name: "Secret".to_string(), args: vec![t] };
        let units = BTreeMap::from([("Cents".to_string(), named("Int")), ("Key".to_string(), secret(named("Cents")))]);
        assert_eq!(unwrap_unit_type(&named("Key"), &units), &named("Int"));
        assert_eq!(unwrap_unit_type(&secret(named("Cents")), &units), &named("Int"));
        let list = TypeExpr::Generic { name: "List".to_string(), args: vec![named("Cents")] };
        assert_eq!(unwrap_unit_type(&list, &units), &list, "other generics are layout types themselves");
        let looped = BTreeMap::from([("A".to_string(), named("B")), ("B".to_string(), named("A"))]);
        assert!(matches!(unwrap_unit_type(&named("A"), &looped), TypeExpr::Named(_)), "alias cycles stop after 16 hops");
    }
}
