//! WGSL front checks, run before the shared `gate_mir`: source-level MVS aliasing over the AST,
//! then (after `wgsl_narrow`) fail-closed type, operand, `edit`-aliasing, and recursion checks
//! over `SAL-MIR`, phrased like the source the user wrote.

use super::wgsl_edit::wgsl_ident;
use super::{TARGET, wgsl_fn_ident};
use crate::emit::common::check_call_aliasing;
use crate::emit::p111_walk::Node;
use crate::emit::p112::walk_fn;
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirRecord, MirStmt, MirType};
use sal_core::ast::{BinOp, Expr, Item, Module, TypeExpr};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// One statement or expression visited by [`wgsl_walk_body`] (pre-order, source order).
#[derive(Clone, Copy)]
pub(super) enum WgslNode<'a> {
    Stmt(&'a MirStmt),
    Expr(&'a MirExpr),
}

/// Direct sub-expressions and sub-blocks of `stmt`.
fn wgsl_stmt_parts(stmt: &MirStmt) -> (Vec<&MirExpr>, Vec<&[MirStmt]>) {
    match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
        MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body, else_body]),
        MirStmt::While { cond, body } => (vec![cond], vec![body]),
        MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body]),
        MirStmt::ArraySet { index, value, .. } => (vec![index, value], Vec::new()),
        MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
        MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
    }
}

/// Direct operands of `e` (`edit` places are not expressions).
fn wgsl_expr_kids(e: &MirExpr) -> Vec<&MirExpr> {
    match &e.kind {
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) | MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => vec![&**x],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero | MirExprKind::Local(_) => Vec::new(),
    }
}

// @sace-calls wgsl_stmt_parts
// @sace-calls wgsl_walk_expr
/// Visits every statement and expression of `body`.
pub(super) fn wgsl_walk_body<'a>(body: &'a [MirStmt], visit: &mut dyn FnMut(WgslNode<'a>)) {
    for stmt in body {
        visit(WgslNode::Stmt(stmt));
        let (exprs, blocks) = wgsl_stmt_parts(stmt);
        exprs.into_iter().for_each(|e| wgsl_walk_expr(e, visit));
        blocks.into_iter().for_each(|b| wgsl_walk_body(b, visit));
    }
}

// @sace-calls wgsl_expr_kids
fn wgsl_walk_expr<'a>(e: &'a MirExpr, visit: &mut dyn FnMut(WgslNode<'a>)) {
    visit(WgslNode::Expr(e));
    wgsl_expr_kids(e).into_iter().for_each(|k| wgsl_walk_expr(k, visit));
}

fn wgsl_has_zero_array(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Array { size: 0, .. } => true,
        TypeExpr::Array { elem, .. } => wgsl_has_zero_array(elem),
        TypeExpr::Generic { args, .. } => args.iter().any(wgsl_has_zero_array),
        TypeExpr::Named(_) | TypeExpr::Fn { .. } => false,
    }
}

/// Fails closed on an `Array<T, 0>` in a signature or record (WGSL has no zero-length arrays;
/// `SAL-MIR` verification would reject it too, without saying why it matters here).
// @sace-calls wgsl_has_zero_array
pub(super) fn wgsl_reject_zero_arrays(module: &Module) -> Result<(), EmitError> {
    let mut types = module.items.iter().flat_map(|item| match item {
        Item::Fn(f) => f.sig.params.iter().map(|p| &p.ty).chain([&f.sig.ret]).collect(),
        Item::Record(r) => r.fields.iter().map(|f| &f.ty).collect(),
        _ => Vec::new(),
    });
    match types.find(|ty| wgsl_has_zero_array(ty)) {
        Some(ty) => Err(unsupported(TARGET, format!("zero-length Array `{ty}`"))),
        None => Ok(()),
    }
}

/// Fails closed on MVS-aliased call arguments the way the source was written
/// (`peek(edit bank.low, bank)`, `eat(take bank, bank.high)`): `SAL-MIR` passes the `read` /
/// `take` side as a plain value, so only the AST still shows the overlap.
// @sace-calls walk_fn
// @sace-calls check_call_aliasing
pub(super) fn wgsl_reject_aliased_calls(module: &Module) -> Result<(), EmitError> {
    let mut found = Ok(());
    for item in &module.items {
        let Item::Fn(f) = item else { continue };
        walk_fn(f, &mut |node| {
            if let (Ok(()), Node::Expr(Expr::Call { args, .. })) = (&found, node) {
                found = check_call_aliasing(args, TARGET);
            }
        });
    }
    found
}

/// A rejected type's source spelling (monomorphized `Option` / `Result` are choices).
pub(super) fn wgsl_described(ty: &MirType) -> String {
    match ty {
        MirType::Int(w) => format!("`{w:?}`"),
        MirType::Choice(n) if n.starts_with("__sal_opt_") => format!("choice `{n}` (a monomorphized `Option`)"),
        MirType::Choice(n) if n.starts_with("__sal_res_") => format!("choice `{n}` (a monomorphized `Result`)"),
        MirType::Choice(n) => format!("choice `{n}`"),
        MirType::Container(n, args) => format!("`{n}<{}>`", args.iter().map(|a| wgsl_described(a).replace('`', "")).collect::<Vec<_>>().join(", ")),
        other => format!("`{other:?}`"),
    }
}

/// WGSL spelling of a value type: 32-bit scalars, `bool`, structs and non-empty arrays.
// @sace-calls wgsl_described
// @sace-calls wgsl_fn_ident
pub(super) fn wgsl_type_of(ty: &MirType) -> Result<String, EmitError> {
    match ty {
        MirType::Int(IntWidth::Int32) => Ok("i32".into()),
        MirType::Int(IntWidth::UInt32) => Ok("u32".into()),
        MirType::Float32 => Ok("f32".into()),
        MirType::Bool => Ok("bool".into()),
        MirType::Record(n) => Ok(wgsl_fn_ident(n)),
        MirType::Array(_, 0) => Err(unsupported(TARGET, "zero-length Array")),
        MirType::Array(elem, n) => Ok(format!("array<{}, {n}>", wgsl_type_of(elem)?)),
        MirType::Unit => Err(unsupported(TARGET, "Unit value type")),
        other => Err(unsupported(TARGET, format!("type {}", wgsl_described(other)))),
    }
}

/// `true` if two `edit` places of one call overlap (one field path prefixes the other).
fn wgsl_places_overlap(a: &(&str, &[String]), b: &(&str, &[String])) -> bool {
    a.0 == b.0 && a.1.iter().zip(b.1).all(|(x, y)| x == y)
}

// @sace-calls wgsl_places_overlap
fn wgsl_check_aliasing(args: &[MirArg]) -> Result<(), EmitError> {
    let mut seen: Vec<(&str, &[String])> = Vec::new();
    for arg in args {
        let MirArg::Place(p) = arg else { continue };
        let place = (p.local.as_str(), p.fields.as_slice());
        if seen.iter().any(|prev| wgsl_places_overlap(prev, &place)) {
            let path: Vec<&str> = std::iter::once(place.0).chain(place.1.iter().map(String::as_str)).collect();
            return Err(unsupported(TARGET, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push(place);
    }
    Ok(())
}

/// Signature, local, and aliasing checks of one function.
// @sace-calls wgsl_type_of
// @sace-calls wgsl_walk_body
// @sace-calls wgsl_check_aliasing
// @sace-calls wgsl_described
fn wgsl_check_function(f: &MirFunction) -> Result<(), EmitError> {
    for p in &f.params {
        wgsl_type_of(&p.ty)?;
    }
    if f.ret != MirType::Unit {
        wgsl_type_of(&f.ret)?;
    }
    let mut res = Ok(());
    wgsl_walk_body(&f.body, &mut |node| {
        let step = match node {
            WgslNode::Stmt(MirStmt::Let { ty, .. }) if *ty != MirType::Unit => wgsl_type_of(ty).map(drop),
            WgslNode::Stmt(MirStmt::ForRange { ty, .. }) => wgsl_type_of(ty).map(drop),
            WgslNode::Expr(MirExpr { kind: MirExprKind::Call { args, .. }, .. }) => wgsl_check_aliasing(args),
            WgslNode::Expr(MirExpr { kind: MirExprKind::Binary { op, lhs, rhs }, .. }) if !matches!(op, BinOp::Shl | BinOp::Shr) && lhs.ty != rhs.ty => {
                Err(unsupported(TARGET, format!("`{op}` on mixed operand types {} and {}", wgsl_described(&lhs.ty), wgsl_described(&rhs.ty))))
            }
            _ => Ok(()),
        };
        if res.is_ok() {
            res = step;
        }
    });
    res
}

/// WGSL-only fail-closed checks: units over 32-bit scalars, no choices or externs, non-empty
/// records of WGSL types, and WGSL-typed signatures and locals without aliased `edit` places.
// @sace-calls wgsl_type_of
// @sace-calls wgsl_described
// @sace-calls wgsl_check_function
pub(super) fn wgsl_precheck(mir: &MirModule) -> Result<(), EmitError> {
    for (name, base) in &mir.units {
        if super::wgsl_rt::wgsl_scalar(base).is_none() {
            return Err(unsupported(TARGET, format!("unit `{name}` over {}", wgsl_described(base))));
        }
    }
    if let Some(c) = mir.choices.keys().next() {
        return Err(unsupported(TARGET, wgsl_described(&MirType::Choice(c.clone()))));
    }
    if let Some(e) = mir.externs.first() {
        return Err(unsupported(TARGET, format!("extern function `{}`", e.name)));
    }
    for r in mir.records.values() {
        if r.fields.is_empty() {
            return Err(unsupported(TARGET, format!("empty record `{}`", r.name)));
        }
        r.fields.iter().try_for_each(|f| wgsl_type_of(&f.ty).map(drop))?;
    }
    mir.functions.iter().try_for_each(wgsl_check_function)
}

/// Kahn's algorithm over `graph` (name -> names it needs first), always taking the lexically
/// first ready name; `None` on a cycle.
fn wgsl_kahn<'a>(graph: &BTreeMap<&'a str, BTreeSet<&'a str>>) -> Option<Vec<&'a str>> {
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut pending: BTreeMap<&str, usize> = BTreeMap::new();
    for (&name, deps) in graph {
        let deps: Vec<&str> = deps.iter().copied().filter(|d| graph.contains_key(d)).collect();
        deps.iter().for_each(|&d| users.entry(d).or_default().push(name));
        pending.insert(name, deps.len());
    }
    let mut ready: BTreeSet<&str> = pending.iter().filter(|(_, n)| **n == 0).map(|(&k, _)| k).collect();
    let mut ordered = Vec::with_capacity(graph.len());
    while let Some(name) = ready.pop_first() {
        ordered.push(name);
        for user in users.remove(name).into_iter().flatten() {
            if let Some(count) = pending.get_mut(user) {
                *count -= 1;
                if *count == 0 {
                    ready.insert(user);
                }
            }
        }
    }
    (ordered.len() == graph.len()).then_some(ordered)
}

/// Functions callee-first (lexical ties), failing closed on recursion, which WGSL forbids.
// @sace-calls wgsl_walk_body
// @sace-calls wgsl_kahn
pub(super) fn wgsl_function_order(mir: &MirModule) -> Result<Vec<&MirFunction>, EmitError> {
    let by_name: BTreeMap<&str, &MirFunction> = mir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut graph: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (&name, f) in &by_name {
        let callees = graph.entry(name).or_default();
        wgsl_walk_body(&f.body, &mut |node| {
            if let WgslNode::Expr(MirExpr { kind: MirExprKind::Call { callee, .. }, .. }) = node {
                callees.insert(callee.as_str());
            }
        });
    }
    let order = wgsl_kahn(&graph).ok_or_else(|| unsupported(TARGET, "recursive call"))?;
    Ok(order.into_iter().filter_map(|name| by_name.get(name).copied()).collect())
}

/// The record a field of type `ty` holds by value, if any.
fn wgsl_value_record(ty: &MirType) -> Option<&str> {
    match ty {
        MirType::Record(n) => Some(n),
        MirType::Array(elem, _) => wgsl_value_record(elem),
        _ => None,
    }
}

/// Records, each after the records it holds by value (lexical ties, like the function order).
// @sace-calls wgsl_value_record
// @sace-calls wgsl_kahn
pub(super) fn wgsl_record_order(mir: &MirModule) -> Result<Vec<&MirRecord>, EmitError> {
    let graph: BTreeMap<&str, BTreeSet<&str>> = mir.records.iter().map(|(n, r)| (n.as_str(), r.fields.iter().filter_map(|f| wgsl_value_record(&f.ty)).collect())).collect();
    let order = wgsl_kahn(&graph).ok_or_else(|| unsupported(TARGET, "cyclic type"))?;
    Ok(order.into_iter().filter_map(|name| mir.records.get(name)).collect())
}

/// Every WGSL name a user declaration of `mir` occupies (wrapper and temporary names avoid them).
// @sace-calls wgsl_fn_ident
// @sace-calls wgsl_walk_body
// @sace-calls wgsl_local_name
pub(super) fn wgsl_occupied_names(mir: &MirModule) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = mir.functions.iter().map(|f| wgsl_fn_ident(&f.name)).collect();
    out.extend(mir.records.keys().map(|n| wgsl_fn_ident(n)));
    out.extend(mir.units.keys().map(|n| wgsl_ident(n)));
    for f in &mir.functions {
        out.extend(f.params.iter().filter_map(|p| super::wgsl_local_name(&p.name)));
        wgsl_walk_body(&f.body, &mut |node| {
            if let WgslNode::Stmt(MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. }) = node {
                out.extend(super::wgsl_local_name(name));
            }
        });
    }
    out
}
