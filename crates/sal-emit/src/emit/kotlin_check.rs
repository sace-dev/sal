//! Fail-closed Kotlin screening around `SAL-MIR` lowering, plus the `SAL-MIR` walker the
//! printer shares:
//! * [`check_source`] (before lowering): scalar `edit` parameters (Kotlin passes `edit` records
//!   and arrays as shared references and has no by-reference scalars) and MVS argument aliasing;
//! * [`explain`]: names `try (?)` / method calls when lowering rejected them;
//! * [`check_mir`] (before `gate_mir`): `Own<T>`, typed containers, opaque handles, `StrSlice`
//!   views and every runtime builtin without a native Kotlin lowering need the SAL heap runtime.

#![forbid(unsafe_code)]

use super::TARGET;
use crate::emit::p111_walk::Node as AstNode;
use crate::emit::p112::walk_fn;
use crate::emit::p112_views::require_view_place;
use crate::emit::{EmitError, check_call_aliasing, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt, MirType};
use sal_core::ast::{Expr, Item, Module, ParamMode, TypeExpr};
use sal_core::builtins::BUILTIN_SPECS;
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Structural-hash externs; their Kotlin bodies come from `p112::attach_hash_helpers`.
pub const HASH_EXTERNS: [&str; 3] = ["sal_rt_hash_init", "sal_rt_hash_mix", "sal_rt_dec_hash"];

/// Runtime builtins the Kotlin printer lowers natively (UTF-8 text and `Decimal`).
const KT_RUNTIME: [&str; 13] = [
    "sal_rt_str_len", "sal_rt_str_byte_at", "sal_rt_str_eq", "sal_rt_str_concat", "sal_rt_dec_from_int",
    "sal_rt_dec_from_scaled", "sal_rt_dec_add", "sal_rt_dec_sub", "sal_rt_dec_mul", "sal_rt_dec_eq",
    "sal_rt_dec_lt", "sal_rt_dec_mantissa", "sal_rt_dec_scale",
];

const HEAP_WHY: &str = "Own boxes, typed containers and StrSlice views need the SAL heap runtime, which source emitters do not link yet";

/// One node visited by [`visit_body`] (pre-order, source order).
#[derive(Clone, Copy)]
pub enum KtNode<'a> {
    Stmt(&'a MirStmt),
    Expr(&'a MirExpr),
}

// @sace-calls visit_stmt
pub fn visit_body<'a>(body: &'a [MirStmt], visit: &mut dyn FnMut(KtNode<'a>)) {
    for stmt in body {
        visit_stmt(stmt, visit);
    }
}

// @sace-calls visit_expr
// @sace-calls visit_body
fn visit_stmt<'a>(stmt: &'a MirStmt, visit: &mut dyn FnMut(KtNode<'a>)) {
    visit(KtNode::Stmt(stmt));
    match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => visit_expr(e, visit),
        MirStmt::If { cond, then_body, else_body } => {
            visit_expr(cond, visit);
            visit_body(then_body, visit);
            visit_body(else_body, visit);
        }
        MirStmt::While { cond, body } => {
            visit_expr(cond, visit);
            visit_body(body, visit);
        }
        MirStmt::ForRange { start, end, body, .. } => {
            visit_expr(start, visit);
            visit_expr(end, visit);
            visit_body(body, visit);
        }
        MirStmt::ArraySet { index, value, .. } => {
            visit_expr(index, visit);
            visit_expr(value, visit);
        }
        MirStmt::Match { scrutinee, arms } => {
            visit_expr(scrutinee, visit);
            for arm in arms {
                visit_body(&arm.body, visit);
            }
        }
        MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => {}
    }
}

fn visit_expr<'a>(expr: &'a MirExpr, visit: &mut dyn FnMut(KtNode<'a>)) {
    visit(KtNode::Expr(expr));
    match &expr.kind {
        MirExprKind::Field { base: e, .. } | MirExprKind::Unary { operand: e, .. } | MirExprKind::Cast(e) | MirExprKind::BitCount(_, e) | MirExprKind::OwnNew(e) | MirExprKind::Unbox { boxed: e, .. } | MirExprKind::DeepClone(e) => visit_expr(e, visit),
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => {
            visit_expr(a, visit);
            visit_expr(b, visit);
        }
        MirExprKind::Call { args, .. } => args.iter().for_each(|arg| if let MirArg::Value(v) = arg { visit_expr(v, visit) }),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().for_each(|a| visit_expr(a, visit)),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, v)| visit_expr(v, visit)),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero | MirExprKind::Local(_) => {}
    }
}

fn scalar_edit(name: &str) -> EmitError {
    unsupported(TARGET, format!("scalar `edit` parameter `{name}`"))
}

/// `true` when `ty` names (through `unit` aliases) a builtin scalar, never a record or array.
fn names_scalar(ty: &TypeExpr, units: &BTreeMap<&str, &TypeExpr>) -> bool {
    let mut ty = ty;
    for _ in 0..=units.len() {
        let TypeExpr::Named(n) = ty else { return false };
        match units.get(n.as_str()) {
            Some(base) => ty = base,
            None => return IntWidth::from_type_name(n).is_some() || matches!(n.as_str(), "Float" | "Float32" | "Float64" | "Bool" | "Decimal" | "String" | "Bytes" | "Unit"),
        }
    }
    false
}

/// Source-level checks run before lowering: scalar `edit` parameters first (every function),
/// then field-path MVS aliasing between the arguments of every call, and `asSlice` borrowing a
/// variable or field (never a temporary array).
// @sace-calls names_scalar
// @sace-calls scalar_edit
// @sace-calls walk_fn
// @sace-calls check_call_aliasing
// @sace-calls require_view_place
pub fn check_source(module: &Module) -> Result<(), EmitError> {
    let units: BTreeMap<&str, &TypeExpr> = module.items.iter().filter_map(|i| if let Item::Unit(u) = i { Some((u.name.as_str(), &u.base)) } else { None }).collect();
    let fns = || module.items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None });
    if let Some(p) = fns().flat_map(|f| &f.sig.params).find(|p| p.mode == ParamMode::Edit && names_scalar(&p.ty, &units)) {
        return Err(scalar_edit(&p.name));
    }
    for f in fns() {
        let mut found = Ok(());
        walk_fn(f, &mut |node| {
            if found.is_ok() && let AstNode::Expr(Expr::Call { callee, args, .. }) = node {
                found = check_call_aliasing(args, TARGET);
                if found.is_ok() && callee == "asSlice" && let Some(array) = args.first() {
                    found = require_view_place(TARGET, &array.expr);
                }
            }
        });
        found?;
    }
    Ok(())
}

/// Replaces a lowering error about `?` / method calls with the source construct it rejected.
// @sace-calls walk_fn
pub fn explain(module: &Module, err: EmitError) -> EmitError {
    let EmitError::Unsupported { construct, .. } = &err;
    if !construct.contains("`?`") {
        return err;
    }
    let mut found: Option<String> = None;
    for item in &module.items {
        if let Item::Fn(f) = item {
            walk_fn(f, &mut |node| {
                found = found.take().or_else(|| match node {
                    AstNode::Expr(Expr::Try { .. }) => Some("try (?)".to_string()),
                    AstNode::Expr(Expr::MethodCall { method, .. }) => Some(format!("method call `.{method}(...)`")),
                    _ => None,
                });
            });
        }
    }
    found.map_or(err, |c| unsupported(TARGET, c))
}

/// `true` if `ty` (or a type nested in it) needs the SAL heap runtime.
fn heap_type(ty: &MirType) -> bool {
    match ty {
        MirType::Own(_) | MirType::Container(..) | MirType::Handle | MirType::StrSlice => true,
        MirType::Array(e, _) | MirType::Slice(e) => heap_type(e),
        _ => false,
    }
}

/// Source-like spelling of `ty` for diagnostics (`Pool<Int64>`, `Own<Node>`).
fn show(ty: &MirType) -> String {
    match ty {
        MirType::Int(w) => format!("{w:?}"),
        MirType::Record(n) | MirType::Choice(n) => n.clone(),
        MirType::Own(e) => format!("Own<{}>", show(e)),
        MirType::Slice(e) => format!("Slice<{}>", show(e)),
        MirType::Array(e, n) => format!("Array<{}, {n}>", show(e)),
        MirType::Container(fam, args) => format!("{fam}<{}>", args.iter().map(show).collect::<Vec<_>>().join(", ")),
        MirType::Handle => "opaque runtime handle".to_string(),
        other => format!("{other:?}"),
    }
}

// @sace-calls heap_type
// @sace-calls show
fn deny_ty(ty: &MirType, at: &str) -> Result<(), EmitError> {
    if heap_type(ty) { Err(unsupported(TARGET, format!("`{}` in {at}: {HEAP_WHY}", show(ty)))) } else { Ok(()) }
}

/// Why `node` needs the heap runtime (its own type or a runtime builtin Kotlin lacks), if it does.
// @sace-calls heap_type
// @sace-calls show
fn node_heap(node: KtNode<'_>) -> Option<String> {
    let ty = match node {
        KtNode::Stmt(MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. }) | KtNode::Expr(MirExpr { ty, .. }) => Some(ty),
        KtNode::Stmt(_) => None,
    };
    if let Some(t) = ty.filter(|t| heap_type(t)) {
        return Some(format!("`{}`: {HEAP_WHY}", show(t)));
    }
    match node {
        KtNode::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) if !KT_RUNTIME.contains(&symbol.as_str()) => {
            let name = BUILTIN_SPECS.iter().find(|s| s.rt_symbol == symbol).map_or(symbol.as_str(), |s| s.name);
            Some(format!("`{name}`: {HEAP_WHY}"))
        }
        _ => None,
    }
}

/// Kotlin pre-gate over the lowered module (declarations first, then every function).
// @sace-calls deny_ty
// @sace-calls node_heap
// @sace-calls scalar_edit
// @sace-calls visit_body
pub fn check_mir(mir: &MirModule) -> Result<(), EmitError> {
    for (name, ty) in &mir.units {
        deny_ty(ty, &format!("unit `{name}`"))?;
    }
    for r in mir.records.values() {
        r.fields.iter().try_for_each(|f| deny_ty(&f.ty, &format!("record `{}`", r.name)))?;
    }
    for c in mir.choices.values() {
        c.variants.iter().flat_map(|v| &v.fields).try_for_each(|f| deny_ty(&f.ty, &format!("choice `{}`", c.name)))?;
    }
    for e in mir.externs.iter().filter(|e| !HASH_EXTERNS.contains(&e.name.as_str())) {
        e.params.iter().map(|p| &p.ty).chain([&e.ret]).try_for_each(|t| deny_ty(t, &format!("extern function `{}`", e.name)))?;
    }
    for f in &mir.functions {
        let at = format!("function `{}`", f.name);
        for p in &f.params {
            deny_ty(&p.ty, &at)?;
            if p.mode == ParamMode::Edit && !matches!(p.ty, MirType::Record(_) | MirType::Array(..)) {
                return Err(scalar_edit(&p.name));
            }
        }
        deny_ty(&f.ret, &at)?;
        let mut found: Option<String> = None;
        visit_body(&f.body, &mut |node| found = found.take().or_else(|| node_heap(node)));
        if let Some(why) = found {
            return Err(unsupported(TARGET, format!("{why} in {at}")));
        }
    }
    Ok(())
}

/// `true` if any function calls a UTF-8 text builtin (`stringByteAt` needs `salSliceGet`).
// @sace-calls visit_body
pub fn uses_text(mir: &MirModule) -> bool {
    let mut uses = false;
    for f in &mir.functions {
        visit_body(&f.body, &mut |node| {
            uses |= matches!(node, KtNode::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) if symbol.starts_with("sal_rt_str_"));
        });
    }
    uses
}
