//! Rust 2024 calls and element reads over `SAL-MIR`. SAL evaluates operands left to right by
//! value, but Rust's borrow checker rejects an operand that still borrows a local while a later
//! operand lends it as `&mut` (`foo(&p, bump(&mut p))`, `a[sal_idx(bump(&mut a), 4)]`, E0502).
//! Such an earlier operand is first snapshotted into a `__sal_h<n>` temporary inside a block
//! expression, which is exactly the left-to-right value it denotes.

use super::rust_expr::{RsCx, local_path, needs_clone, place_path, rs_expr, rs_operand};
use super::rust_ops::{TARGET, rs_item_name, rs_local};
use super::rust_runtime::rs_index_helper;
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType};
use sal_core::ast::ParamMode;
use std::collections::BTreeSet;

/// Every local `e` reads (`read`) or lends to a nested call as `edit` (`edit`).
fn rs_roots<'e>(e: &'e MirExpr, read: &mut BTreeSet<&'e str>, edit: &mut BTreeSet<&'e str>) {
    let kids: Vec<&MirExpr> = match &e.kind {
        MirExprKind::Local(l) => {
            read.insert(l);
            Vec::new()
        }
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) | MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => vec![&**x],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args
            .iter()
            .filter_map(|arg| match arg {
                MirArg::Value(v) => Some(v),
                MirArg::Place(p) => {
                    edit.insert(&p.local);
                    None
                }
            })
            .collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    };
    kids.into_iter().for_each(|k| rs_roots(k, read, edit));
}

/// For each operand, `true` when a later operand lends a local it reads as `edit`.
// @sace-calls rs_roots
fn rs_needs_snapshot(ops: &[Option<&MirExpr>]) -> Vec<bool> {
    let mut later_edits: BTreeSet<&str> = BTreeSet::new();
    let mut out = vec![false; ops.len()];
    for (i, op) in ops.iter().enumerate().rev() {
        let Some(e) = op else { continue };
        let (mut read, mut edit) = (BTreeSet::new(), BTreeSet::new());
        rs_roots(e, &mut read, &mut edit);
        out[i] = read.iter().any(|r| later_edits.contains(r));
        later_edits.extend(edit);
    }
    out
}

/// Binds `value` to a fresh `__sal_h<n>` (pushed to `lets`) and returns its name.
fn rs_snapshot(cx: &mut RsCx<'_>, lets: &mut Vec<String>, value: String) -> String {
    let name = format!("__sal_h{}", cx.temps);
    cx.temps += 1;
    lets.push(format!("let {name} = {value};"));
    name
}

/// `{ let __sal_h0 = ..; body }`, or `body` alone when nothing was snapshotted.
fn rs_with_lets(lets: &[String], body: String) -> String {
    if lets.is_empty() { body } else { format!("{{ {} {body} }}", lets.join(" ")) }
}

/// An `edit` argument: a `&mut` parameter is reborrowed as is, any other place is `&mut p`.
// @sace-calls rs_local
// @sace-calls place_path
fn rs_edit_arg(cx: &RsCx<'_>, p: &MirPlace) -> String {
    if p.fields.is_empty() && cx.mut_slices.contains(&p.local) {
        return format!("&mut *{}", rs_local(&p.local));
    }
    if p.fields.is_empty() && cx.refs.get(&p.local) == Some(&true) {
        return rs_local(&p.local);
    }
    format!("&mut {}", place_path(cx, &p.local, &p.fields))
}

/// A user call: `edit` places as `&mut`, `read` records as `&` (no clone; an `edit` parameter
/// reborrowed shared as `&*p`), the rest by value; snapshots per [`rs_needs_snapshot`].
// @sace-calls rs_item_name
// @sace-calls rs_edit_arg
// @sace-calls local_path
// @sace-calls rs_needs_snapshot
// @sace-calls rs_snapshot
// @sace-calls rs_with_lets
pub fn rs_call(cx: &mut RsCx<'_>, callee: &str, args: &[MirArg]) -> Result<String, EmitError> {
    let by_ref: Vec<bool> = cx.mir.function(callee).map_or_else(Vec::new, |f| {
        f.params.iter().map(|p| p.mode == ParamMode::Read && matches!(p.ty, MirType::Record(_))).collect()
    });
    let values: Vec<Option<&MirExpr>> = args.iter().map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect();
    let snap = rs_needs_snapshot(&values);
    let (mut out, mut lets) = (Vec::with_capacity(args.len()), Vec::new());
    for (i, arg) in args.iter().enumerate() {
        let by_ref = by_ref.get(i) == Some(&true);
        out.push(match arg {
            MirArg::Place(p) => rs_edit_arg(cx, p),
            MirArg::Value(v) if snap[i] => {
                let value = rs_expr(cx, v)?;
                let name = rs_snapshot(cx, &mut lets, value);
                if by_ref { format!("&{name}") } else { name }
            }
            MirArg::Value(v) if by_ref => match local_path(v) {
                Some((local, fields)) if fields.is_empty() && cx.refs.get(local) == Some(&true) => format!("&*{}", rs_local(local)),
                Some((local, fields)) if fields.is_empty() && cx.refs.contains_key(local) => rs_local(local),
                Some((local, fields)) => format!("&{}", place_path(cx, local, &fields)),
                None => format!("&({})", rs_expr(cx, v)?),
            },
            MirArg::Value(v) => rs_expr(cx, v)?,
        });
    }
    Ok(rs_with_lets(&lets, format!("{}({})", rs_item_name(callee), out.join(", "))))
}

/// Bounds-checked `a[i]` (trapping unless `0 <= i < N`), cloning non-`Copy` elements; the
/// array is snapshotted first when the index lends it as `edit`.
// @sace-calls rs_index_helper
// @sace-calls rs_needs_snapshot
// @sace-calls rs_snapshot
// @sace-calls rs_with_lets
pub fn rs_array_get(cx: &mut RsCx<'_>, array: &MirExpr, index: &MirExpr, elem: &MirType) -> Result<String, EmitError> {
    let (MirType::Array(_, n), MirType::Int(iw)) = (&array.ty, &index.ty) else {
        return Err(unsupported(TARGET, "`arrayGet` on a non-Array"));
    };
    let mut lets = Vec::new();
    let base = match local_path(array) {
        _ if rs_needs_snapshot(&[Some(array), Some(index)])[0] => {
            let value = rs_expr(cx, array)?;
            rs_snapshot(cx, &mut lets, value)
        }
        Some(_) => rs_operand(cx, array)?,
        None => format!("({})", rs_expr(cx, array)?),
    };
    let check = rs_index_helper(&mut cx.uses, *iw);
    let get = format!("{base}[{check}({}, {n})]", rs_expr(cx, index)?);
    let get = if needs_clone(elem) { format!("({get}).clone()") } else { format!("({get})") };
    Ok(rs_with_lets(&lets, get))
}
