//! Fully delimited text for the function types in a symbol's hashed surface.
//!
//! `TypeExpr`'s `Display` writes `Fn(A) returns Fn(B) returns C effects [io]` both when the
//! outer and when the inner function type carries `io`, so two distinct signatures would share
//! a contract hash. Every type that holds a function type and sits in a hashed position (a
//! signature, field or unit base, or a `requires` / `ensures` clause, closures included) is
//! appended once more in a bracketed form that records each parameter mode, the `once` flag,
//! the return type and the sorted effects. Spans never appear. Symbols without function types
//! keep their historical surface and hash.

use crate::ast::{ContractClause, Expr, FnSig, Item, Stmt, TypeExpr};

/// `ty` with every function return type parenthesized and every parameter mode spelled out.
fn canonical_type(ty: &TypeExpr) -> String {
    let list = |types: &mut dyn Iterator<Item = String>| types.collect::<Vec<_>>().join(",");
    match ty {
        TypeExpr::Named(name) => name.clone(),
        TypeExpr::Generic { name, args } => format!("{name}<{}>", list(&mut args.iter().map(canonical_type))),
        TypeExpr::Array { elem, size } => format!("Array<{},{size}>", canonical_type(elem)),
        TypeExpr::Fn { params, ret, effects, once } => {
            let params = list(&mut params.iter().map(|p| format!("{} {}", p.mode, canonical_type(&p.ty))));
            let kind = if *once { "FnOnce" } else { "Fn" };
            format!("{kind}({params})->({})!{effects}", canonical_type(ret))
        }
    }
}

/// Whether a function type occurs anywhere in `ty`.
fn holds_fn(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Fn { .. } => true,
        TypeExpr::Named(_) => false,
        TypeExpr::Generic { args, .. } => args.iter().any(holds_fn),
        TypeExpr::Array { elem, .. } => holds_fn(elem),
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
fn hashed_types<'a>(item: &'a Item) -> Vec<&'a TypeExpr> {
    let sig_types = |sig: &'a FnSig| sig.params.iter().map(|p| &p.ty).chain([&sig.ret]);
    let mut types = Vec::new();
    match item {
        Item::Unit(u) => types.push(&u.base),
        Item::Record(r) => types.extend(r.fields.iter().map(|f| &f.ty)),
        Item::Choice(c) => types.extend(c.variants.iter().flat_map(|v| &v.fields).map(|f| &f.ty)),
        Item::Interface(i) => i.methods.iter().for_each(|m| types.extend(sig_types(m))),
        Item::ExternFn(sig) => types.extend(sig_types(sig)),
        Item::Fn(f) => {
            types.extend(sig_types(&f.sig));
            for clause in &f.contracts {
                let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _)) = clause;
                expr_types(e, &mut types);
            }
        }
        Item::Test(_) | Item::Law(_) => {}
    }
    types
}

/// Types written inside an expression: casts, type arguments, closure signatures and the
/// annotated `let`s of closure bodies.
// @sace-calls stmt_types
fn expr_types<'a>(expr: &'a Expr, out: &mut Vec<&'a TypeExpr>) {
    let mut bodies: Vec<&'a [Stmt]> = Vec::new();
    let children: Vec<&'a Expr> = match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => Vec::new(),
        Expr::Cast { expr, ty, .. } => {
            out.push(ty);
            vec![expr]
        }
        Expr::UnitWrap { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => vec![expr],
        Expr::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        Expr::Call { args, type_args, .. } => {
            out.extend(type_args);
            args.iter().map(|a| &a.expr).collect()
        }
        Expr::MethodCall { receiver: callee, args, .. } | Expr::CallExpr { callee, args, .. } => {
            std::iter::once(callee.as_ref()).chain(args.iter().map(|a| &a.expr)).collect()
        }
        Expr::If { cond, then_body, else_body, .. } => {
            bodies.extend([then_body.as_slice(), else_body.as_slice()]);
            vec![cond]
        }
        Expr::Match { scrutinee, arms, .. } => {
            bodies.extend(arms.iter().map(|arm| arm.body.as_slice()));
            vec![scrutinee]
        }
        Expr::ArrayLit { elements, .. } => elements.iter().collect(),
        Expr::Closure { params, ret_type, body, .. } => {
            out.extend(params.iter().map(|p| &p.ty).chain([ret_type.as_ref()]));
            bodies.push(body);
            Vec::new()
        }
    };
    children.into_iter().for_each(|child| expr_types(child, out));
    bodies.into_iter().flatten().for_each(|stmt| stmt_types(stmt, out));
}

// @sace-calls expr_types
fn stmt_types<'a>(stmt: &'a Stmt, out: &mut Vec<&'a TypeExpr>) {
    let mut bodies: Vec<&'a [Stmt]> = Vec::new();
    let exprs: Vec<&'a Expr> = match stmt {
        Stmt::Let { ty, value, .. } => {
            out.extend(ty);
            vec![value]
        }
        Stmt::Assign { target, value, .. } => vec![target, value],
        Stmt::If { cond, then_body, else_body, .. } => {
            bodies.extend([then_body.as_slice(), else_body.as_slice()]);
            vec![cond]
        }
        Stmt::While { cond, body, .. } => {
            bodies.push(body);
            vec![cond]
        }
        Stmt::ForRange { start, end, body, .. } => {
            bodies.push(body);
            vec![start, end]
        }
        Stmt::Match { scrutinee, arms, .. } => {
            bodies.extend(arms.iter().map(|arm| arm.body.as_slice()));
            vec![scrutinee]
        }
        Stmt::Return { value, .. } => value.iter().collect(),
        Stmt::Expr { expr, .. } => vec![expr],
        Stmt::Defer { body, .. } => { bodies.push(body); Vec::new() }
        Stmt::Break(_) | Stmt::Continue(_) => Vec::new(),
    };
    exprs.into_iter().for_each(|expr| expr_types(expr, out));
    bodies.into_iter().flatten().for_each(|stmt| stmt_types(stmt, out));
}
