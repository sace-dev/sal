//! AST walkers over function bodies and contracts (source-level checks before `SAL-MIR`).

#![forbid(unsafe_code)]

use sal_core::ast::{Expr, MatchArm, Stmt, TypeExpr};

/// One node visited by [`walk_stmts`] / [`walk_expr`].
#[derive(Clone, Copy)]
pub(super) enum Node<'a> {
    Expr(&'a Expr),
    Stmt(&'a Stmt),
}

/// The types written at `node`: a `let` annotation, a cast target, explicit call type
/// arguments, and a closure literal's parameter and return types.
pub(super) fn node_types<'a>(node: Node<'a>) -> Vec<&'a TypeExpr> {
    match node {
        Node::Stmt(Stmt::Let { ty: Some(ty), .. }) | Node::Expr(Expr::Cast { ty, .. }) => vec![ty],
        Node::Expr(Expr::Call { type_args, .. }) => type_args.iter().collect(),
        Node::Expr(Expr::Closure { params, ret_type, .. }) => params.iter().map(|p| &p.ty).chain([ret_type.as_ref()]).collect(),
        _ => Vec::new(),
    }
}

/// Direct child expressions of a non-branch expression.
fn sub_exprs(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Unary { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::UnitWrap { expr, .. }
        | Expr::Old { expr, .. }
        | Expr::Try { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => vec![expr],
        Expr::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        Expr::Call { args, .. } => args.iter().map(|arg| &arg.expr).collect(),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            std::iter::once(receiver.as_ref()).chain(args.iter().map(|arg| &arg.expr)).collect()
        }
        Expr::ArrayLit { elements, .. } => elements.iter().collect(),
        Expr::If { cond, .. } | Expr::IfLet { scrutinee: cond, .. } => vec![cond],
        Expr::Match { scrutinee, .. } => vec![scrutinee],
        Expr::IntLit(..)
        | Expr::FloatLit(..)
        | Expr::BoolLit(..)
        | Expr::StrLit(..)
        | Expr::Var(..)
        | Expr::Closure { .. }
        | Expr::Unsafe { .. } => Vec::new(),
    }
}

pub(super) fn walk_expr(expr: &Expr, f: &mut dyn FnMut(Node<'_>)) {
    f(Node::Expr(expr));
    sub_exprs(expr).into_iter().for_each(|sub| walk_expr(sub, f));
    match expr {
        Expr::If { then_body, else_body, .. } | Expr::IfLet { then_body, else_body, .. } => {
            walk_stmts(then_body, f);
            walk_stmts(else_body, f);
        }
        Expr::Match { arms, .. } => walk_arms(arms, f),
        // A closure body is lowered into the module (a Mode A specialization or a lifted
        // function), so every source-level check must see it.
        Expr::Closure { body, .. } => walk_stmts(body, f),
        _ => {}
    }
}

fn walk_arms(arms: &[MatchArm], f: &mut dyn FnMut(Node<'_>)) {
    for arm in arms {
        walk_stmts(&arm.body, f);
    }
}

pub(super) fn walk_stmts(stmts: &[Stmt], f: &mut dyn FnMut(Node<'_>)) {
    for stmt in stmts {
        f(Node::Stmt(stmt));
        match stmt {
            Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } | Stmt::Return { value: Some(value), .. } => {
                walk_expr(value, f);
            }
            Stmt::Assign { target, value, .. } => {
                walk_expr(target, f);
                walk_expr(value, f);
            }
            Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => {
                walk_expr(cond, f);
                walk_stmts(then_body, f);
                walk_stmts(else_body, f);
            }
            Stmt::While { cond, body, .. } => {
                walk_expr(cond, f);
                walk_stmts(body, f);
            }
            Stmt::ForRange { start, end, body, .. } => {
                walk_expr(start, f);
                walk_expr(end, f);
                walk_stmts(body, f);
            }
            Stmt::ForEach { iter, body, .. } => {
                walk_expr(iter, f);
                walk_stmts(body, f);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                walk_expr(scrutinee, f);
                walk_arms(arms, f);
            }
            Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => walk_stmts(body, f),
            Stmt::Fiber(fiber) => {
                for arm in &fiber.arms {
                    arm.args.iter().for_each(|arg| walk_expr(&arg.expr, f));
                    walk_stmts(&arm.body, f);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}
