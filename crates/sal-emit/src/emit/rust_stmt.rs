//! `SAL-MIR` statements as Rust 2024 blocks: structured `if` / `loop` / `while` / `for`,
//! `match` over choices (shorthand field patterns), integers and booleans, bounds-checked
//! `arraySet` with ordered temporaries, and `TrapIf` through the diverging `sal_trap`.

use super::rust_expr::{RsCx, is_grouped, place_path, rs_expr, rs_operand, rs_ty};
use super::rust_ops::{TARGET, rs_ident, rs_int_lit, rs_item_name, rs_local};
use super::rust_runtime::{rs_index_helper, rs_trap_message};
use super::super::{EmitError, unsupported};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType, ViewOp};
use std::fmt::Write as _;

/// A condition without its redundant outer parentheses (kept when it holds a struct literal,
/// which Rust cannot parse bare in `if` / `while` heads).
// @sace-calls is_grouped
fn head(text: String) -> String {
    let inner = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')).map(str::to_string);
    match inner {
        Some(inner) if is_grouped(&text) && !text.contains('{') => inner,
        _ => text,
    }
}

/// The assignable spelling of a place (`*x` for a bare `&mut` parameter).
// @sace-calls rs_local
// @sace-calls place_path
fn lhs(cx: &RsCx<'_>, place: &MirPlace) -> String {
    if place.fields.is_empty() && cx.mut_slices.contains(&place.local) {
        return rs_local(&place.local);
    }
    if place.fields.is_empty() && cx.refs.contains_key(&place.local) {
        return format!("*{}", rs_local(&place.local));
    }
    place_path(cx, &place.local, &place.fields)
}

/// An `edit` slice view as `&mut [T]`: `asSlice` borrows its array mutably, `subSlice` narrows
/// a mutable view (nested views included), and a bound `&mut` slice is reborrowed.
// @sace-calls rs_local
// @sace-calls rs_expr
// @sace-calls rs_operand
// @sace-calls rs_use_views
fn rs_mut_view(cx: &mut RsCx<'_>, e: &MirExpr) -> Result<String, EmitError> {
    Ok(match &e.kind {
        MirExprKind::View { op: ViewOp::AsSlice, args } if args.len() == 1 => format!("&mut ({})[..]", rs_operand(cx, &args[0])?),
        MirExprKind::View { op: ViewOp::SubSlice, args } if args.len() == 3 => {
            super::rust_runtime::rs_use_views(&mut cx.uses);
            format!("sal_slice_sub_mut({}, {}, {})", rs_mut_view(cx, &args[0])?, rs_expr(cx, &args[1])?, rs_expr(cx, &args[2])?)
        }
        MirExprKind::Local(l) if cx.mut_slices.contains(l) => format!("&mut *{}", rs_local(l)),
        _ => rs_expr(cx, e)?,
    })
}

// @sace-calls rs_stmt
pub fn rs_block(cx: &mut RsCx<'_>, out: &mut String, body: &[MirStmt], indent: usize) -> Result<(), EmitError> {
    body.iter().try_for_each(|s| rs_stmt(cx, out, s, indent))
}

// @sace-calls rs_expr
// @sace-calls rs_ty
// @sace-calls rs_local
// @sace-calls rs_trap_message
// @sace-calls rs_match
// @sace-calls rs_array_set
// @sace-calls head
// @sace-calls lhs
// @sace-calls rs_mut_view
// @sace-calls proved_stmt
// @sace-calls proved_trap
fn rs_stmt(cx: &mut RsCx<'_>, out: &mut String, stmt: &MirStmt, indent: usize) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        MirStmt::Let { name, ty, value } => {
            if let MirType::Slice(elem) = ty
                && cx.slice_edited.contains(name)
            {
                let et = rs_ty(elem, &mut cx.uses)?;
                let v = rs_mut_view(cx, value)?;
                cx.mut_slices.insert(name.clone());
                let _ = writeln!(out, "{pad}let mut {}: &mut [{et}] = {v};", rs_local(name));
            } else {
                let m = if cx.mutated.contains(name) { "mut " } else { "" };
                let (t, v) = (rs_ty(ty, &mut cx.uses)?, rs_expr(cx, value)?);
                let _ = writeln!(out, "{pad}let {m}{}: {t} = {v};", rs_local(name));
            }
        }
        MirStmt::Assign { place, value } => {
            let v = rs_expr(cx, value)?;
            let _ = writeln!(out, "{pad}{} = {v};", lhs(cx, place));
        }
        MirStmt::If { cond, then_body, else_body } => {
            let _ = writeln!(out, "{pad}if {} {{", head(rs_expr(cx, cond)?));
            rs_block(cx, out, then_body, indent + 4)?;
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                rs_block(cx, out, else_body, indent + 4)?;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        MirStmt::While { cond, body } => {
            match cond.kind {
                MirExprKind::Bool(true) => out.push_str(&format!("{pad}loop {{\n")),
                _ => out.push_str(&format!("{pad}while {} {{\n", head(rs_expr(cx, cond)?))),
            }
            rs_block(cx, out, body, indent + 4)?;
            let _ = writeln!(out, "{pad}}}");
        }
        MirStmt::ForRange { var, start, end, body, .. } => {
            let m = if cx.mutated.contains(var) { "mut " } else { "" };
            let (s, e) = (rs_expr(cx, start)?, rs_expr(cx, end)?);
            let _ = writeln!(out, "{pad}for {m}{} in {s}..{e} {{", rs_local(var));
            rs_block(cx, out, body, indent + 4)?;
            let _ = writeln!(out, "{pad}}}");
        }
        MirStmt::Break => out.push_str(&format!("{pad}break;\n")),
        MirStmt::Continue => out.push_str(&format!("{pad}continue;\n")),
        MirStmt::ArraySet { place, index, value } => {
            let kind = if matches!(place.ty, MirType::Slice(_)) { SiteKind::SliceBounds } else { SiteKind::ArrayBounds };
            let proved = cx.proved_stmt(stmt, kind);
            rs_array_set(cx, out, (place, index, value), &pad, proved)?;
        }
        MirStmt::Match { scrutinee, arms } => rs_match(cx, out, scrutinee, arms, indent)?,
        // A certified check never fires: neither it nor its condition is emitted.
        MirStmt::TrapIf { code, .. } if cx.proved_trap(stmt, *code) => {}
        MirStmt::TrapIf { cond, code } => {
            cx.uses.uses_trap = true;
            let _ = writeln!(out, "{pad}if {} {{ sal_trap(\"{}\"); }}", head(rs_expr(cx, cond)?), rs_trap_message(*code));
        }
        MirStmt::Return(None) => out.push_str(&format!("{pad}return;\n")),
        MirStmt::Return(Some(e)) if e.ty == MirType::Unit => {
            if !matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_) | MirExprKind::Field { .. }) {
                let _ = writeln!(out, "{pad}{};", rs_expr(cx, e)?);
            }
            out.push_str(&format!("{pad}return;\n"));
        }
        MirStmt::Return(Some(e)) => {
            let _ = writeln!(out, "{pad}return {};", rs_expr(cx, e)?);
        }
        MirStmt::Expr(e) if matches!(e.kind, MirExprKind::Zero) => {}
        MirStmt::Expr(e) if e.ty == MirType::Unit => {
            let _ = writeln!(out, "{pad}{};", rs_expr(cx, e)?);
        }
        MirStmt::Expr(e) => {
            let _ = writeln!(out, "{pad}let _ = {};", rs_expr(cx, e)?);
        }
        MirStmt::Drop(_) => return Err(unsupported(TARGET, "Own<T> drops")),
    }
    Ok(())
}

/// `arraySet`: index, then value (bound to reserved `__sal_*` temporaries), then the bounds
/// check (none when `proved`) and the store — the evaluation order every `SAL-MIR` backend shares.
// @sace-calls rs_index_helper
// @sace-calls rs_ty
// @sace-calls rs_expr
// @sace-calls lhs
fn rs_array_set(cx: &mut RsCx<'_>, out: &mut String, (place, index, value): (&MirPlace, &MirExpr, &MirExpr), pad: &str, proved: bool) -> Result<(), EmitError> {
    let MirType::Int(iw) = &index.ty else {
        return Err(unsupported(TARGET, "`arraySet` with a non-integer index"));
    };
    let (elem, fixed_len) = match &place.ty {
        MirType::Array(elem, n) => (elem, Some(*n)),
        MirType::Slice(elem) => (elem, None),
        _ => return Err(unsupported(TARGET, "`arraySet` on a non-Array")),
    };
    let (it, et) = (rs_ty(&index.ty, &mut cx.uses)?, rs_ty(elem, &mut cx.uses)?);
    let (i, v) = (rs_expr(cx, index)?, rs_expr(cx, value)?);
    let target = lhs(cx, place);
    let target = if target.starts_with('*') { format!("({target})") } else { target };
    let _ = writeln!(out, "{pad}{{\n{pad}    let __sal_ai: {it} = {i};\n{pad}    let __sal_av: {et} = {v};");
    if proved {
        let _ = writeln!(out, "{pad}    {target}[(__sal_ai) as usize] = __sal_av;\n{pad}}}");
        return Ok(());
    }
    let check = rs_index_helper(&mut cx.uses, *iw);
    if let Some(n) = fixed_len {
        let _ = writeln!(out, "{pad}    {target}[{check}(__sal_ai, {n})] = __sal_av;\n{pad}}}");
    } else {
        let _ = writeln!(out, "{pad}    let __sal_len: usize = {target}.len();\n{pad}    {target}[{check}(__sal_ai, __sal_len)] = __sal_av;\n{pad}}}");
    }
    Ok(())
}

/// `match` over a cloned scrutinee value.
// @sace-calls rs_expr
// @sace-calls rs_pattern
// @sace-calls rs_block
fn rs_match(cx: &mut RsCx<'_>, out: &mut String, scrutinee: &MirExpr, arms: &[MirArm], indent: usize) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let scr = rs_expr(cx, scrutinee)?;
    let scr = if scr.contains('{') { format!("({scr})") } else { scr };
    let _ = writeln!(out, "{pad}match {scr} {{");
    for arm in arms {
        let _ = writeln!(out, "{pad}    {} => {{", rs_pattern(cx, &scrutinee.ty, &arm.pattern)?);
        rs_block(cx, out, &arm.body, indent + 8)?;
        let _ = writeln!(out, "{pad}    }}");
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

/// A pattern: variant payloads bind by field (`V { p0, p1 }` shorthand when the local keeps
/// the field's name; `..` when some fields are unbound).
// @sace-calls rs_int_lit
// @sace-calls rs_item_name
// @sace-calls rs_ident
// @sace-calls rs_local
fn rs_pattern(cx: &RsCx<'_>, ty: &MirType, pattern: &MirPattern) -> Result<String, EmitError> {
    match (pattern, ty) {
        (MirPattern::Wildcard, _) => Ok("_".to_string()),
        (MirPattern::Bool(b), _) => Ok(b.to_string()),
        (MirPattern::Int(n), MirType::Int(w)) => Ok(rs_int_lit(*n, *w)?.trim_start_matches('(').trim_end_matches(')').to_string()),
        (MirPattern::Variant { name, bindings, .. }, MirType::Choice(choice)) => {
            let variant = cx.mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.name == *name));
            let variant = variant.ok_or_else(|| unsupported(TARGET, format!("unknown variant `{name}` of `{choice}`")))?;
            let path = format!("{}::{}", rs_item_name(choice), rs_item_name(name));
            if variant.fields.is_empty() {
                return Ok(path);
            }
            let mut parts: Vec<String> = bindings
                .iter()
                .map(|b| {
                    let (field, local) = (rs_ident(&b.field), rs_local(&b.local));
                    let m = if cx.mutated.contains(&b.local) { "mut " } else { "" };
                    if field == local { format!("{m}{field}") } else { format!("{field}: {m}{local}") }
                })
                .collect();
            if bindings.len() < variant.fields.len() {
                parts.push("..".to_string());
            }
            Ok(format!("{path} {{ {} }}", parts.join(", ")))
        }
        _ => Err(unsupported(TARGET, format!("pattern `{pattern:?}` on `{ty:?}`"))),
    }
}
