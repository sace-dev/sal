//! WGSL front checks, run before the shared `gate_mir`: zero-length arrays over the AST, then
//! (after `wgsl_narrow`) WGSL-specific type, empty-record, choice, mixed-operand, and occupied-
//! name checks over `SAL-MIR`. Walkers, call aliasing, and Kahn ordering live in `mir_common`.

#![forbid(unsafe_code)]

use super::wgsl_edit::wgsl_ident;
use super::{TARGET, wgsl_fn_ident};
use crate::emit::mir_common::{MirNode, walk_block};
use crate::emit::{EmitError, unsupported};
use sal_core::ast::{BinOp, Item, Module, TypeExpr};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use std::collections::BTreeSet;

fn wgsl_has_zero_array(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Array { size: 0, .. } => true,
        TypeExpr::Array { elem, .. } => wgsl_has_zero_array(elem),
        TypeExpr::Generic { args, .. } => args.iter().any(wgsl_has_zero_array),
        TypeExpr::Named(_) | TypeExpr::Fn { .. } => false,
    }
}

/// Fails closed on an `Array<T, 0>` in a signature or record (WGSL has no zero-length arrays).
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

/// A rejected type's source spelling (monomorphized `Option` / `Result` are choices).
pub(super) fn wgsl_described(ty: &MirType) -> String {
    match ty {
        MirType::Int(w) => format!("`{w:?}`"),
        MirType::Choice(n) if n.starts_with("__sal_opt_") => format!("choice `{n}` (a monomorphized `Option`)"),
        MirType::Choice(n) if n.starts_with("__sal_res_") => format!("choice `{n}` (a monomorphized `Result`)"),
        MirType::Choice(n) => format!("choice `{n}`"),
        MirType::Container(n, args) => {
            format!("`{n}<{}>`", args.iter().map(|a| wgsl_described(a).replace('`', "")).collect::<Vec<_>>().join(", "))
        }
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

// @sace-calls wgsl_type_of
// @sace-calls walk_block
// @sace-calls wgsl_described
fn wgsl_check_function(f: &MirFunction) -> Result<(), EmitError> {
    for p in &f.params {
        wgsl_type_of(&p.ty)?;
    }
    if f.ret != MirType::Unit {
        wgsl_type_of(&f.ret)?;
    }
    let mut res = Ok(());
    walk_block(&f.body, &mut |node| {
        let step = match node {
            MirNode::Stmt(MirStmt::Let { ty, .. }) if *ty != MirType::Unit => wgsl_type_of(ty).map(drop),
            MirNode::Stmt(MirStmt::ForRange { ty, .. }) => wgsl_type_of(ty).map(drop),
            MirNode::Expr(MirExpr { kind: MirExprKind::Binary { op, lhs, rhs }, .. })
                if !matches!(op, BinOp::Shl | BinOp::Shr) && lhs.ty != rhs.ty =>
            {
                Err(unsupported(
                    TARGET,
                    format!("`{op}` on mixed operand types {} and {}", wgsl_described(&lhs.ty), wgsl_described(&rhs.ty)),
                ))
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
/// records of WGSL types, and WGSL-typed signatures and locals.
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

/// Every WGSL name a user declaration of `mir` occupies (wrapper and temporary names avoid them).
// @sace-calls wgsl_fn_ident
// @sace-calls walk_block
// @sace-calls wgsl_local_name
pub(super) fn wgsl_occupied_names(mir: &MirModule) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = mir.functions.iter().map(|f| wgsl_fn_ident(&f.name)).collect();
    out.extend(mir.records.keys().map(|n| wgsl_fn_ident(n)));
    out.extend(mir.units.keys().map(|n| wgsl_ident(n)));
    for f in &mir.functions {
        out.extend(f.params.iter().filter_map(|p| super::wgsl_local_name(&p.name)));
        walk_block(&f.body, &mut |node| {
            if let MirNode::Stmt(MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. }) = node {
                out.extend(super::wgsl_local_name(name));
            }
        });
    }
    out
}
