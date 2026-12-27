//! Closure capture analysis built on `sal_core::checker::syntactic_captures`.

use sal_core::ast::{AstChild, MatchArm, Param};
use sal_core::checker::syntactic_captures;
use sal_core::{Expr, Item, Module, ParamMode, Pattern, Stmt};
use std::collections::{BTreeMap, BTreeSet};

/// Free variables of a closure body with their strongest capture mode (`Read`/`Edit`/`Take`),
/// augmenting `sal_core::checker::syntactic_captures` with declared module parameter modes and
/// `arraySet`/`sliceSet`/`asEditSlice`/`subSliceEdit` for unchecked test ASTs.
pub(super) fn closure_captures(
    module: &Module,
    params: &[Param],
    body: &[Stmt],
) -> BTreeMap<String, ParamMode> {
    let mut captures = syntactic_captures(params, body);
    let mut bound: Vec<BTreeSet<String>> = vec![params.iter().map(|p| p.name.clone()).collect()];
    walk_stmts(module, body, &mut bound, &mut captures);
    captures
}

fn scoped(
    module: &Module,
    names: impl IntoIterator<Item = String>,
    body: &[Stmt],
    bound: &mut Vec<BTreeSet<String>>,
    captures: &mut BTreeMap<String, ParamMode>,
) {
    bound.push(names.into_iter().collect());
    walk_stmts(module, body, bound, captures);
    bound.pop();
}

fn walk_arms(
    module: &Module,
    scrutinee: &Expr,
    arms: &[MatchArm],
    bound: &mut Vec<BTreeSet<String>>,
    captures: &mut BTreeMap<String, ParamMode>,
) {
    walk_expr(module, scrutinee, bound, captures);
    for arm in arms {
        let names = arm.pattern.bound_names();
        scoped(module, names, &arm.body, bound, captures);
    }
}

fn walk_stmts(
    module: &Module,
    stmts: &[Stmt],
    bound: &mut Vec<BTreeSet<String>>,
    captures: &mut BTreeMap<String, ParamMode>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                walk_expr(module, value, bound, captures);
                if let Some(scope) = bound.last_mut() { scope.insert(name.clone()); }
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                walk_expr(module, start, bound, captures);
                walk_expr(module, end, bound, captures);
                scoped(module, [var.clone()], body, bound, captures);
            }
            Stmt::ForEach { var, iter, body, .. } => {
                walk_expr(module, iter, bound, captures);
                scoped(module, [var.clone()], body, bound, captures);
            }
            Stmt::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
                walk_expr(module, scrutinee, bound, captures);
                let mut inner = bound.clone();
                inner.push(pattern.bound_names().into_iter().collect());
                walk_stmts(module, then_body, &mut inner, captures);
                walk_stmts(module, else_body, &mut bound.clone(), captures);
            }
            Stmt::Match { scrutinee, arms, .. } => walk_arms(module, scrutinee, arms, bound, captures),
            _ => stmt.visit_children(|child| match child {
                AstChild::Expr(e) => walk_expr(module, e, bound, captures),
                AstChild::Block(b) => scoped(module, [], b, bound, captures),
            }),
        }
    }
}

fn walk_expr(
    module: &Module,
    expr: &Expr,
    bound: &mut Vec<BTreeSet<String>>,
    captures: &mut BTreeMap<String, ParamMode>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            let declared = module.items.iter().find_map(|item| match item {
                Item::Fn(f) if f.sig.name == *callee => Some(f.sig.params.as_slice()),
                _ => None,
            });
            for (i, arg) in args.iter().enumerate() {
                let mode = if i == 0 && matches!(callee.as_str(), "arraySet" | "sliceSet" | "asEditSlice" | "subSliceEdit") {
                    ParamMode::Edit
                } else if arg.mode == ParamMode::Read {
                    declared.and_then(|ps| ps.get(i)).map_or(ParamMode::Read, |p| p.mode)
                } else {
                    arg.mode
                };
                if mode != ParamMode::Read
                    && let Some(root) = arg.expr.array_place().0.root_var()
                    && !bound.iter().any(|s| s.contains(root))
                {
                    let slot = captures.entry(root.to_string()).or_insert(ParamMode::Read);
                    if mode == ParamMode::Take || *slot == ParamMode::Read { *slot = mode; }
                }
                walk_expr(module, &arg.expr, bound, captures);
            }
        }
        Expr::Closure { params, body, .. } => {
            scoped(module, params.iter().map(|p| p.name.clone()), body, bound, captures);
        }
        Expr::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
            walk_expr(module, scrutinee, bound, captures);
            let mut inner = bound.clone();
            inner.push(pattern.bound_names().into_iter().collect());
            walk_stmts(module, then_body, &mut inner, captures);
            walk_stmts(module, else_body, &mut bound.clone(), captures);
        }
        Expr::Match { scrutinee, arms, .. } => walk_arms(module, scrutinee, arms, bound, captures),
        _ => expr.visit_children(|child| match child {
            AstChild::Expr(e) => walk_expr(module, e, bound, captures),
            AstChild::Block(b) => scoped(module, [], b, bound, captures),
        }),
    }
}
