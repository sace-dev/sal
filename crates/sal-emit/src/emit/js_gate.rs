//! Fail-closed JavaScript checks over `SAL-MIR` that [`super::super::mir_common::gate_mir`]
//! does not phrase for JS: the SAL heap runtime (`Own<T>` boxes, typed containers, opaque
//! handles, `StrSlice` views, and every runtime builtin except the UTF-8 text trio and the
//! exact Decimal128 builtins; non-numeric `unit` bases), scalar
//! `edit` parameters (a `BigInt` cannot be updated through a reference), and field-path MVS
//! aliasing between the arguments of one call.

#![forbid(unsafe_code)]

use super::super::EmitError;
use super::super::common::unsupported;
use super::js_runtime::TARGET;
use super::super::p111_walk::Node as AstNode;
use super::super::p112::walk_fn;
use super::super::p112_views::require_view_place;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt, MirType, ViewOp};
use sal_core::ast::{Expr, Item, Module, ParamMode};

/// `stringEquals` / `stringLength` / `stringByteAt`: lowered natively over UTF-8 bytes.
pub(super) const TEXT_FNS: [&str; 3] = ["sal_rt_str_eq", "sal_rt_str_len", "sal_rt_str_byte_at"];

/// The exact Decimal128 builtins, lowered natively over the `{ m, s }` runtime.
const DEC_FNS: [&str; 9] = [
    "sal_rt_dec_from_int", "sal_rt_dec_from_scaled", "sal_rt_dec_add", "sal_rt_dec_sub", "sal_rt_dec_mul",
    "sal_rt_dec_eq", "sal_rt_dec_lt", "sal_rt_dec_mantissa", "sal_rt_dec_scale",
];

const HEAP_WHY: &str = "Own boxes, typed containers and StrSlice views need the SAL heap runtime, which source emitters do not link yet";

/// One node visited by [`visit_stmts`] (pre-order, source order).
enum Node<'a> {
    Stmt(&'a MirStmt),
    Expr(&'a MirExpr),
}

// @sace-calls visit_expr
fn visit_stmts<'a>(body: &'a [MirStmt], f: &mut dyn FnMut(Node<'a>)) {
    for stmt in body {
        f(Node::Stmt(stmt));
        let (exprs, blocks): (Vec<&MirExpr>, Vec<&[MirStmt]>) = match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
            MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body.as_slice(), else_body.as_slice()]),
            MirStmt::While { cond, body } => (vec![cond], vec![body.as_slice()]),
            MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body.as_slice()]),
            MirStmt::ArraySet { index, value, .. } => (vec![index, value], Vec::new()),
            MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|arm| arm.body.as_slice()).collect()),
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
        };
        exprs.into_iter().for_each(|e| visit_expr(e, f));
        blocks.into_iter().for_each(|b| visit_stmts(b, f));
    }
}

fn visit_expr<'a>(expr: &'a MirExpr, f: &mut dyn FnMut(Node<'a>)) {
    f(Node::Expr(expr));
    let kids: Vec<&MirExpr> = match &expr.kind {
        MirExprKind::Field { base: e, .. } | MirExprKind::Unary { operand: e, .. } | MirExprKind::Cast(e) | MirExprKind::BitCount(_, e) | MirExprKind::OwnNew(e) | MirExprKind::Unbox { boxed: e, .. } | MirExprKind::DeepClone(e) => vec![&**e],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|arg| if let MirArg::Value(v) = arg { Some(v) } else { None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero | MirExprKind::Local(_) => Vec::new(),
    };
    kids.into_iter().for_each(|e| visit_expr(e, f));
}

/// The first heap-runtime type inside `ty`.
fn heap_type(ty: &MirType) -> Option<&MirType> {
    match ty {
        MirType::Own(_) | MirType::Container(..) | MirType::Handle | MirType::StrSlice => Some(ty),
        MirType::Array(elem, _) | MirType::Slice(elem) => heap_type(elem),
        _ => None,
    }
}

// @sace-calls heap_type
fn check_ty(ty: &MirType, at: &str) -> Result<(), EmitError> {
    heap_type(ty).map_or(Ok(()), |found| Err(unsupported(TARGET, format!("`{found:?}` in {at}: {HEAP_WHY}"))))
}

/// Why `node` needs the heap runtime, if it does.
// @sace-calls heap_type
fn node_denial(node: &Node<'_>) -> Option<String> {
    let ty = match node {
        Node::Stmt(MirStmt::Drop(_)) => return Some("`Own<T>` drop".into()),
        Node::Stmt(MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. }) => ty,
        Node::Stmt(MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. }) => &place.ty,
        Node::Stmt(_) => return None,
        Node::Expr(e) => &e.ty,
    };
    if let Some(found) = heap_type(ty) {
        return Some(format!("`{found:?}`"));
    }
    let Node::Expr(e) = node else { return None };
    match &e.kind {
        MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => Some("`own` / `unbox`".into()),
        MirExprKind::View { op, .. } if !matches!(op, ViewOp::AsSlice | ViewOp::SubSlice | ViewOp::SliceGet | ViewOp::SliceLength) => Some(format!("StrSlice view `{op:?}`")),
        MirExprKind::Runtime { symbol, .. } if !TEXT_FNS.contains(&symbol.as_str()) && !DEC_FNS.contains(&symbol.as_str()) => Some(format!("runtime builtin `{symbol}`")),
        MirExprKind::Call { args, .. } => args.iter().find_map(|a| match a {
            MirArg::Place(p) => heap_type(&p.ty).map(|found| format!("`{found:?}`")),
            MirArg::Value(_) => None,
        }),
        _ => None,
    }
}

/// Fails closed on the first heap-runtime construct of `mir` (`unit` bases, which also reject
/// `Bytes`, then declarations, signatures, and bodies); `Ok(true)` when a body uses the UTF-8
/// text builtins (they need the view helpers).
// @sace-calls check_ty
// @sace-calls visit_stmts
// @sace-calls node_denial
pub(super) fn heap_gate(mir: &MirModule) -> Result<bool, EmitError> {
    for (name, ty) in &mir.units {
        check_ty(ty, &format!("unit `{name}`"))?;
        if !matches!(ty, MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Decimal) {
            return Err(unsupported(TARGET, format!("unit `{name}` over `{ty:?}` (units need a numeric base)")));
        }
    }
    for r in mir.records.values() {
        r.fields.iter().try_for_each(|f| check_ty(&f.ty, &format!("record `{}`", r.name)))?;
    }
    for c in mir.choices.values() {
        c.variants.iter().flat_map(|v| &v.fields).try_for_each(|f| check_ty(&f.ty, &format!("choice `{}`", c.name)))?;
    }
    for e in &mir.externs {
        e.params.iter().map(|p| &p.ty).chain([&e.ret]).try_for_each(|t| check_ty(t, &format!("extern function `{}`", e.name)))?;
    }
    let mut text = false;
    for f in &mir.functions {
        let at = format!("function `{}`", f.name);
        f.params.iter().map(|p| &p.ty).chain([&f.ret]).try_for_each(|t| check_ty(t, &at))?;
        let mut found: Option<String> = None;
        visit_stmts(&f.body, &mut |node| {
            text |= matches!(&node, Node::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) if TEXT_FNS.contains(&symbol.as_str()));
            if found.is_none() {
                found = node_denial(&node);
            }
        });
        if let Some(why) = found {
            return Err(unsupported(TARGET, format!("{why} in {at}: {HEAP_WHY}")));
        }
    }
    Ok(text)
}

/// Source-level twin of the `SAL-MIR` verifier's view rule with the shared emitter diagnostic:
/// `asSlice` must borrow a variable or field (`x`, `x.a`), never a temporary array.
// @sace-calls walk_fn
// @sace-calls require_view_place
// @sace-calls require_view_place
pub(super) fn check_view_places(module: &Module) -> Result<(), EmitError> {
    let mut res = Ok(());
    for item in &module.items {
        let Item::Fn(f) = item else { continue };
        walk_fn(f, &mut |node| {
            if res.is_ok()
                && let AstNode::Expr(Expr::Call { callee, args, .. }) = node
                && callee == "asSlice"
                && let Some(array) = args.first()
            {
                res = require_view_place(TARGET, &array.expr);
            }
        });
    }
    res
}

/// `true` for record / choice / fixed-size array values (JS objects and arrays, copied by
/// `salClone`).
pub(super) fn is_composite(ty: &MirType) -> bool {
    matches!(ty, MirType::Record(_) | MirType::Choice(_) | MirType::Array(..))
}

/// Rejects `edit` parameters of scalar type (signatures are checked before any body).
// @sace-calls is_composite
pub(super) fn check_edit_params(mir: &MirModule) -> Result<(), EmitError> {
    let mut params = mir.functions.iter().flat_map(|f| &f.params);
    match params.find(|p| p.mode == ParamMode::Edit && !is_composite(&p.ty)) {
        Some(p) => Err(unsupported(TARGET, format!("scalar `edit` parameter `{}`", p.name))),
        None => Ok(()),
    }
}

/// `x.a.b` as `["x", "a", "b"]` when `e` reads a place.
fn place_path(e: &MirExpr) -> Option<Vec<&str>> {
    match &e.kind {
        MirExprKind::Local(local) => Some(vec![local.as_str()]),
        MirExprKind::Field { base, field } => {
            let mut path = place_path(base)?;
            path.push(field.as_str());
            Some(path)
        }
        _ => None,
    }
}

/// Field-path MVS aliasing between the arguments of one call (`modes`: the callee's parameter
/// modes): two places conflict iff one path is a prefix of the other and at least one is
/// `edit` / `take`; `take` always moves the whole root variable.
// @sace-calls place_path
pub(super) fn check_aliasing(args: &[MirArg], modes: &[ParamMode]) -> Result<(), EmitError> {
    let mut seen: Vec<(Vec<&str>, ParamMode)> = Vec::with_capacity(args.len());
    for (idx, arg) in args.iter().enumerate() {
        let (mut path, mode) = match arg {
            MirArg::Place(p) => (std::iter::once(p.local.as_str()).chain(p.fields.iter().map(String::as_str)).collect(), ParamMode::Edit),
            MirArg::Value(v) => match place_path(v) {
                Some(path) => (path, modes.get(idx).copied().unwrap_or(ParamMode::Read)),
                None => continue,
            },
        };
        if mode == ParamMode::Take {
            path.truncate(1);
        }
        let clash = seen.iter().any(|(prev, m)| prev.iter().zip(&path).all(|(a, b)| a == b) && (*m != ParamMode::Read || mode != ParamMode::Read));
        if clash {
            return Err(unsupported(TARGET, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push((path, mode));
    }
    Ok(())
}
