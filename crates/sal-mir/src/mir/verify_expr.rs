//! Expression-level `SAL-MIR` verification: literals, locals, fields, operators (including
//! bitwise ops with `Int(w)` / `UInt32` shift counts), casts, calls with `edit` places,
//! constructors, and fixed-size array literals / reads / rotates.

use super::container_layout::{SlotStorage, elem_slot_layout, words_symbol};
use super::intrinsics::{count_ok, is_index_type};
use super::verify::{FnCtx, MirVerifyStage, verify_place, verify_type, verr};
use super::verify_own::verify_own_expr;
use super::{MirArg, MirError, MirExpr, MirExprKind, MirField, MirModule, MirType, ScalarRepr};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use sal_core::builtins::BUILTIN_SPECS;
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;

// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_ops
// @sace-calls verify_call
// @sace-calls verify_fields
// @sace-calls verify_array
// @sace-calls verify_own_expr
// @sace-calls words_slot_types
// @sace-calls multi_word
// @sace-calls runtime_arity
// @sace-calls verify_float_math
/// One expression; every operand and annotation type matches exactly.
pub(super) fn verify_expr(ctx: &FnCtx<'_>, expr: &MirExpr) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    verify_type(ctx.module, &expr.ty, scope)?;
    match &expr.kind {
        MirExprKind::Int(_) if matches!(expr.ty, MirType::Int(_)) => Ok(()),
        MirExprKind::Float(_) if matches!(expr.ty, MirType::Float32 | MirType::Float64) => Ok(()),
        MirExprKind::Bool(_) if expr.ty == MirType::Bool => Ok(()),
        MirExprKind::Str(_) if expr.ty == MirType::String => Ok(()),
        MirExprKind::DecLit(_) if expr.ty == MirType::Decimal => Ok(()),
        MirExprKind::Zero => Ok(()),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_)
        | MirExprKind::Str(_) | MirExprKind::DecLit(_) => {
            Err(verr(scope, format!("literal mismatches annotated type {:?}", expr.ty)))
        }
        MirExprKind::Local(name) => match ctx.scopes.iter().rev().find_map(|s| s.get(name)) {
            Some(ty) if *ty == expr.ty => Ok(()),
            Some(ty) => Err(verr(scope, format!("local `{name}` has {ty:?}, used as {:?}", expr.ty))),
            None => Err(verr(scope, format!("dangling local `{name}`"))),
        },
        MirExprKind::Field { base, field } => {
            verify_expr(ctx, base)?;
            let Some(f) = ctx.module.record_field(&base.ty, field) else {
                return Err(verr(scope, format!("unknown field `.{field}` on {:?}", base.ty)));
            };
            if f.ty != expr.ty { return Err(verr(scope, format!("field `.{field}` has {:?}, expr has {:?}", f.ty, expr.ty))); }
            Ok(())
        }
        MirExprKind::Unary { .. } | MirExprKind::Binary { .. } | MirExprKind::Cast(_) => verify_ops(ctx, expr),
        MirExprKind::ArrayLit(_) | MirExprKind::ArrayGet { .. } | MirExprKind::Rotate { .. } | MirExprKind::BitCount(_, _) | MirExprKind::Wrapping { .. } => verify_array(ctx, expr),
        MirExprKind::Call { callee, args } => verify_call(ctx, callee, args, &expr.ty),
        MirExprKind::FloatMath { op, args } => verify_float_math(ctx, *op, args, &expr.ty),
        MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) | MirExprKind::View { .. } => verify_own_expr(ctx, expr),
        MirExprKind::Runtime { symbol, args, .. } => {
            let Some(arity) = runtime_arity(ctx.stage, symbol) else {
                return Err(verr(scope, format!("unknown runtime builtin `{symbol}` ({:?} MIR)", ctx.stage)));
            };
            if args.len() != arity {
                return Err(verr(scope, format!("builtin `{symbol}` expects {arity} arg(s), got {}", args.len())));
            }
            let words = words_slot_types(ctx.module, symbol, args, &expr.ty);
            for a in args {
                verify_expr(ctx, a)?;
                if multi_word(&a.ty) && !words.contains(&a.ty) {
                    return Err(verr(scope, format!("builtin `{symbol}` expects a word-sized arg, got {:?}", a.ty)));
                }
            }
            if multi_word(&expr.ty) && !words.contains(&expr.ty) {
                return Err(verr(scope, format!("builtin `{symbol}` returns a word, annotated as multi-word {:?}", expr.ty)));
            }
            Ok(())
        }
        MirExprKind::Record { name, fields } => {
            let Some(rec) = ctx.module.records.get(name) else { return Err(verr(scope, format!("unknown record `{name}`"))); };
            if expr.ty != MirType::Record(name.clone()) { return Err(verr(scope, format!("record `{name}` annotated as {:?}", expr.ty))); }
            verify_fields(ctx, name, &rec.fields, fields)
        }
        MirExprKind::Variant { choice, tag, fields } => {
            let Some(ch) = ctx.module.choices.get(choice) else { return Err(verr(scope, format!("unknown choice `{choice}`"))); };
            if expr.ty != MirType::Choice(choice.clone()) { return Err(verr(scope, format!("variant of `{choice}` annotated as {:?}", expr.ty))); }
            let Some(v) = ch.variants.iter().find(|v| v.tag == *tag) else { return Err(verr(scope, format!("choice `{choice}` has no tag {tag}"))); };
            verify_fields(ctx, &v.name, &v.fields, fields)
        }
    }
}

// @sace-calls rt_symbol
/// Argument count of runtime `symbol` at `stage`: a `BUILTIN_SPECS` symbol, or (native MIR
/// after the ownership passes only) an `RT_MANIFEST` `DirectOwn` twin or `sal_rt_handle_release`.
fn runtime_arity(stage: MirVerifyStage, symbol: &str) -> Option<usize> {
    if let Some(spec) = BUILTIN_SPECS.iter().find(|s| s.rt_symbol == symbol) {
        return Some(spec.arity());
    }
    // The `R5` copy of a `String` read from a container (`poly.rs`), on every stage.
    if symbol == super::container_layout::STR_CLONE_SYMBOL {
        return Some(1);
    }
    let native = crate::rt_manifest::rt_symbol(symbol)
        .filter(|s| s.group == crate::rt_manifest::RtGroup::DirectOwn || s.name == super::own_pass::RELEASE_SYMBOL);
    native.filter(|_| stage == MirVerifyStage::NativeOwned).map(|s| s.params.len())
}

/// A value that is not one runtime word: an aggregate, a view, or a 128-bit integer.
fn multi_word(ty: &MirType) -> bool {
    ty.is_aggregate() || matches!(ty, MirType::Int(IntWidth::Int128 | IntWidth::UInt128))
}

// @sace-calls words_symbol
// @sace-calls elem_slot_layout
/// The `SAL-7` multi-word slot types container op `symbol` may pass or return by value: the
/// element / key / value types of its `List` / `Map` / `Set` / `Queue` / `Pool` whose slot is
/// [`SlotStorage::InlineWords`] (none for any other runtime builtin).
fn words_slot_types(module: &MirModule, symbol: &str, args: &[MirExpr], ret: &MirType) -> Vec<MirType> {
    if words_symbol(symbol).is_none() {
        return Vec::new();
    }
    let mut tys = args.iter().map(|a| &a.ty).chain([ret]);
    let Some(MirType::Container(_, slots)) = tys.find(|t| matches!(t, MirType::Container(f, _) if f != "Id")) else {
        return Vec::new();
    };
    let words = |t: &&MirType| matches!(elem_slot_layout(module, t), Ok(l) if matches!(l.storage, SlotStorage::InlineWords { .. }));
    slots.iter().filter(words).cloned().collect()
}

// @sace-calls count_ok
// @sace-calls verr
fn verify_ops(ctx: &FnCtx<'_>, expr: &MirExpr) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    match &expr.kind {
        MirExprKind::Unary { op: UnaryOp::Not, operand } => {
            verify_expr(ctx, operand)?;
            if expr.ty != MirType::Bool || operand.ty.is_aggregate() || matches!(operand.ty, MirType::Float32 | MirType::Float64) {
                return Err(verr(scope, format!("invalid `not` on {:?} -> {:?}", operand.ty, expr.ty)));
            }
        }
        MirExprKind::Unary { op: UnaryOp::BitNot, operand } => {
            verify_expr(ctx, operand)?;
            if !matches!(operand.ty, MirType::Int(_)) || expr.ty != operand.ty { return Err(verr(scope, format!("invalid `~` on {:?} -> {:?}", operand.ty, expr.ty))); }
        }
        MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
            verify_expr(ctx, operand)?;
            let signed = matches!(operand.ty, MirType::Decimal | MirType::Float32 | MirType::Float64)
                || matches!(operand.ty, MirType::Int(w) if w.is_signed());
            if !signed || expr.ty != operand.ty { return Err(verr(scope, format!("invalid negation on {:?} -> {:?}", operand.ty, expr.ty))); }
        }
        MirExprKind::Binary { op, lhs, rhs } => {
            verify_expr(ctx, lhs)?;
            verify_expr(ctx, rhs)?;
            if matches!(op, BinOp::And | BinOp::Or) {
                if expr.ty != MirType::Bool || lhs.ty.scalar_repr() != Some(ScalarRepr::I64) || rhs.ty.scalar_repr() != Some(ScalarRepr::I64) {
                    return Err(verr(scope, format!("logical `{op}` expects Bool/Int operands and Bool result")));
                }
                return Ok(());
            }
            if op.is_bitwise() {
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                let ok = if shift { count_ok(&lhs.ty, &rhs.ty) } else { matches!(lhs.ty, MirType::Int(_)) && lhs.ty == rhs.ty };
                if !ok || expr.ty != lhs.ty { return Err(verr(scope, format!("bitwise `{op}` invalid for {:?}, {:?} -> {:?}", lhs.ty, rhs.ty, expr.ty))); }
                return Ok(());
            }
            if lhs.ty.is_aggregate() || !lhs.ty.same_layout(&rhs.ty) {
                return Err(verr(scope, format!("binary `{op}` mismatch: {:?} vs {:?}", lhs.ty, rhs.ty)));
            }
            let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
            if arith {
                let num = matches!(lhs.ty, MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Decimal);
                if !num || lhs.ty != rhs.ty || expr.ty != lhs.ty {
                    return Err(verr(scope, format!("binary `{op}` invalid for {:?}, {:?} -> {:?}", lhs.ty, rhs.ty, expr.ty)));
                }
            } else if expr.ty != MirType::Bool {
                return Err(verr(scope, format!("binary `{op}` result {:?} invalid for {:?}", expr.ty, lhs.ty)));
            }
        }
        MirExprKind::Cast(inner) => {
            verify_expr(ctx, inner)?;
            if inner.ty.is_aggregate() || expr.ty.is_aggregate() {
                return Err(verr(scope, format!("cast cannot involve aggregate {:?} -> {:?}", inner.ty, expr.ty)));
            }
        }
        _ => {}
    }
    Ok(())
}

// @sace-calls verr
// @sace-calls verify_place
fn verify_call(ctx: &FnCtx<'_>, callee: &str, args: &[MirArg], ret_ty: &MirType) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    let (params, expected_ret) = if let Some(f) = ctx.fns.get(callee) {
        (&f.params, &f.ret)
    } else if let Some(ext) = ctx.externs.get(callee) {
        (&ext.params, &ext.ret)
    } else {
        return Err(verr(scope, format!("call to unknown function or extern `{callee}`")));
    };
    if args.len() != params.len() {
        return Err(verr(scope, format!("call `{callee}` expects {} arg(s), got {}", params.len(), args.len())));
    }
    for (arg, p) in args.iter().zip(params) {
        match (p.mode, arg) {
            (ParamMode::Edit, MirArg::Place(place)) => {
                verify_place(ctx, place)?;
                if place.ty != p.ty { return Err(verr(scope, format!("call `{callee}` edit `{}` expects {:?}, got {:?}", p.name, p.ty, place.ty))); }
            }
            (ParamMode::Edit, MirArg::Value(_)) => return Err(verr(scope, format!("call `{callee}` edit `{}` requires place", p.name))),
            (_, MirArg::Place(_)) => return Err(verr(scope, format!("call `{callee}` param `{}` cannot take place", p.name))),
            (_, MirArg::Value(v)) => {
                verify_expr(ctx, v)?;
                if v.ty != p.ty { return Err(verr(scope, format!("call `{callee}` arg `{}` expects {:?}, got {:?}", p.name, p.ty, v.ty))); }
            }
        }
    }
    if ret_ty != expected_ret { return Err(verr(scope, format!("call `{callee}` returns {expected_ret:?}, annotated {ret_ty:?}"))); }
    Ok(())
}

// @sace-calls verr
fn verify_fields(ctx: &FnCtx<'_>, owner: &str, decl: &[MirField], fields: &[(String, MirExpr)]) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    let mut seen = BTreeSet::new();
    for (fname, val) in fields {
        verify_expr(ctx, val)?;
        if !seen.insert(fname.as_str()) { return Err(verr(scope, format!("duplicate field `{fname}` in `{owner}`"))); }
        let Some(f) = decl.iter().find(|f| f.name == *fname) else { return Err(verr(scope, format!("`{owner}` has no field `{fname}`"))); };
        if val.ty != f.ty { return Err(verr(scope, format!("field `{owner}.{fname}` expects {:?}, got {:?}", f.ty, val.ty))); }
    }
    if seen.len() != decl.len() { return Err(verr(scope, format!("`{owner}` expects {} field(s), got {}", decl.len(), seen.len()))); }
    Ok(())
}

// @sace-calls is_index_type
// @sace-calls count_ok
// @sace-calls verify_expr
// @sace-calls verr
/// `ArrayLit` (uniform element type and length), `ArrayGet` (index type), `Rotate` (count type).
fn verify_array(ctx: &FnCtx<'_>, expr: &MirExpr) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    match &expr.kind {
        MirExprKind::ArrayLit(elems) => {
            let MirType::Array(elem, len) = &expr.ty else { return Err(verr(scope, format!("array literal annotated as {:?}", expr.ty))); };
            for e in elems {
                verify_expr(ctx, e)?;
                if e.ty != **elem { return Err(verr(scope, format!("array element {:?} mismatches {elem:?}", e.ty))); }
            }
            if elems.len() != *len { return Err(verr(scope, format!("array literal has {} element(s), type says {len}", elems.len()))); }
        }
        MirExprKind::ArrayGet { array, index } => {
            verify_expr(ctx, array)?;
            verify_expr(ctx, index)?;
            let MirType::Array(elem, _) = &array.ty else { return Err(verr(scope, format!("`array_get` on non-array {:?}", array.ty))); };
            if **elem != expr.ty || !is_index_type(&index.ty) {
                return Err(verr(scope, format!("`array_get` index {:?} / result {:?} invalid for {:?}", index.ty, expr.ty, array.ty)));
            }
        }
        MirExprKind::Rotate { value, count, .. } => {
            verify_expr(ctx, value)?;
            verify_expr(ctx, count)?;
            if !count_ok(&value.ty, &count.ty) || expr.ty != value.ty {
                return Err(verr(scope, format!("rotate invalid for {:?} by {:?} -> {:?}", value.ty, count.ty, expr.ty)));
            }
        }
        MirExprKind::Wrapping { lhs, rhs, .. } => {
            verify_expr(ctx, lhs)?;
            verify_expr(ctx, rhs)?;
            if !matches!(lhs.ty, MirType::Int(_)) || lhs.ty != rhs.ty || expr.ty != lhs.ty {
                return Err(verr(scope, format!("wrapping op invalid for {:?}, {:?} -> {:?}", lhs.ty, rhs.ty, expr.ty)));
            }
        }
        MirExprKind::BitCount(_, value) => {
            verify_expr(ctx, value)?;
            if !matches!(value.ty, MirType::Int(_)) || expr.ty != MirType::Int(IntWidth::Int64) {
                return Err(verr(scope, format!("bit count invalid for {:?} -> {:?}", value.ty, expr.ty)));
            }
        }
        _ => {}
    }
    Ok(())
}

/// A pure float intrinsic: `op.arity()` operands, each of the result's float type
/// (`Float32` only for a texture sample).
fn verify_float_math(ctx: &FnCtx<'_>, op: super::FloatOp, args: &[MirExpr], ty: &MirType) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    let float = matches!(ty, MirType::Float32) || (*ty == MirType::Float64 && !op.is_gpu_sample());
    if !float || args.len() != op.arity() {
        return Err(verr(scope, format!("float intrinsic {op:?} expects {} {ty:?} operand(s), got {}", op.arity(), args.len())));
    }
    for a in args {
        verify_expr(ctx, a)?;
        if a.ty != *ty {
            return Err(verr(scope, format!("float intrinsic {op:?} operand has {:?}, expected {ty:?}", a.ty)));
        }
    }
    Ok(())
}
