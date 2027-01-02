//! Fully delimited text for the function types in a symbol's hashed surface.
//!
//! `TypeExpr`'s `Display` writes `Fn(A) returns Fn(B) returns C effects [io]` both when the
//! outer and when the inner function type carries `io`, so two distinct signatures would share
//! a contract hash. Every type that holds a function type and sits in a hashed position (a
//! signature, field or unit base, or a `requires` / `ensures` clause, closures included) is
//! appended once more in a bracketed form that records each parameter mode, the `once` flag,
//! the return type and the sorted effects. Spans never appear. Symbols without function types
//! keep their historical surface and hash.

use crate::ast::{AstChild, ContractClause, Expr, Item, Stmt, TypeExpr};

/// `ty` with every function return type parenthesized and every parameter mode spelled out.
fn canonical_type(ty: &TypeExpr) -> String {
    let list = |types: &mut dyn Iterator<Item = String>| types.collect::<Vec<_>>().join(",");
    match ty {
        TypeExpr::Named(name) => name.clone(),
        TypeExpr::Generic { name, args } => format!("{name}<{}>", list(&mut args.iter().map(canonical_type))),
        TypeExpr::Array { elem, size } => format!("Array<{},{size}>", canonical_type(elem)),
        TypeExpr::IntLit(n) => n.to_string(),
        TypeExpr::Binary { op: crate::ast::TypeBinOp::Pow, lhs, rhs } => {
            format!("{}^{}", canonical_type(lhs), canonical_type(rhs))
        }
        TypeExpr::Binary { op, lhs, rhs } => {
            format!("{} {op} {}", canonical_type(lhs), canonical_type(rhs))
        }
        TypeExpr::Group(inner) => format!("({})", canonical_type(inner)),
        TypeExpr::Fn { params, ret, effects, once, contracts } => {
            let params = list(&mut params.iter().map(|p| {
                let name = p.name.as_ref().map(|n| format!("{n}:")).unwrap_or_default();
                format!("{} {name}{}", p.mode, canonical_type(&p.ty))
            }));
            let kind = if *once { "FnOnce" } else { "Fn" };
            let mut out = format!("{kind}({params})->({})!{effects}", canonical_type(ret));
            for clause in &contracts.0 {
                match clause {
                    ContractClause::Requires(e, _) => out.push_str(&format!(" requires {}", crate::parser::format_expr(e))),
                    ContractClause::Ensures(e, _) => out.push_str(&format!(" ensures {}", crate::parser::format_expr(e))),
                    ContractClause::Decreases(e, _) => out.push_str(&format!(" decreases {}", crate::parser::format_expr(e))),
                }
            }
            out
        }
    }
}

/// Whether a function type occurs anywhere in `ty`.
fn holds_fn(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Fn { .. } => true,
        TypeExpr::Named(_) | TypeExpr::IntLit(_) => false,
        TypeExpr::Generic { args, .. } => args.iter().any(holds_fn),
        TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => holds_fn(elem),
        TypeExpr::Binary { lhs, rhs, .. } => holds_fn(lhs) || holds_fn(rhs),
    }
}

/// ` fn-types[...]` for every function-holding type in `item`'s hashed positions, in source
/// order; empty when there is none.
// @sace-calls hashed_types
// @sace-calls holds_fn
// @sace-calls canonical_type
pub(super) fn fn_type_suffix(item: &Item) -> String {
    let canonical: Vec<String> =
        hashed_types(item).into_iter().filter(|ty| holds_fn(ty)).map(canonical_type).collect();
    if canonical.is_empty() { String::new() } else { format!(" fn-types[{}]", canonical.join(";")) }
}

/// Types the contract surface prints: declarations, signatures and contract clauses, never a
/// function body.
// @sace-calls expr_types
fn hashed_types(item: &Item) -> Vec<&TypeExpr> {
    let mut types = Vec::new();
    item.visit_signature_types(|ty| types.push(ty));
    match item {
        Item::Fn(f) => {
            for p in &f.sig.params {
                if let Some(default) = &p.default { expr_types(default, &mut types); }
            }
            for clause in &f.contracts {
                let (ContractClause::Requires(e, _)
                | ContractClause::Ensures(e, _)
                | ContractClause::Decreases(e, _)) = clause;
                expr_types(e, &mut types);
            }
        }
        Item::Record(r) => {
            for (inv, _) in &r.invariants {
                expr_types(inv, &mut types);
            }
        }
        Item::TypeAlias(t) => {
            if let Some(pred) = &t.predicate {
                expr_types(pred, &mut types);
            }
        }
        Item::Const(c) => expr_types(&c.value, &mut types),
        Item::Flags(f) => {
            for m in &f.members {
                expr_types(&m.value, &mut types);
            }
        }
        Item::ExternFn(sig) => {
            for p in &sig.params {
                if let Some(default) = &p.default { expr_types(default, &mut types); }
            }
        }
        _ => {}
    }
    types
}

/// Types written inside an expression: casts, type arguments, closure signatures and the
/// annotated `let`s of closure bodies.
// @sace-calls stmt_types
fn expr_types<'a>(expr: &'a Expr, out: &mut Vec<&'a TypeExpr>) {
    match expr {
        Expr::Cast { ty, .. } => out.push(ty),
        Expr::Call { type_args, .. } => out.extend(type_args),
        Expr::Closure { params, ret_type, body, .. } => {
            out.extend(params.iter().map(|p| &p.ty).chain([ret_type.as_ref()]));
            body.iter().for_each(|stmt| stmt_types(stmt, out));
            return;
        }
        _ => {}
    }
    expr.visit_children(|child| match child {
        AstChild::Expr(e) => expr_types(e, out),
        AstChild::Block(b) => b.iter().for_each(|s| stmt_types(s, out)),
    });
}

// @sace-calls expr_types
fn stmt_types<'a>(stmt: &'a Stmt, out: &mut Vec<&'a TypeExpr>) {
    if let Stmt::Let { ty, .. } = stmt {
        out.extend(ty);
    }
    stmt.visit_children(|child| match child {
        AstChild::Expr(e) => expr_types(e, out),
        AstChild::Block(b) => b.iter().for_each(|s| stmt_types(s, out)),
    });
}
