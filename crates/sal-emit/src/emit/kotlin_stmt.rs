//! Kotlin functions and structured statements over `SAL-MIR`: labelled loops (`salLoop{d}@`, so
//! `break` / `continue` escape a `when`), `for .. until` ranges (bounds evaluated once), `when`
//! matches over a `val` subject (smart-cast variant payloads are copied into their bindings),
//! `TrapIf` as a guarded `throw`, and an `ensures` exit (`result` local, its checks, then
//! `return result`) as a `return run { .. }` block.

#![forbid(unsafe_code)]

use super::kotlin_agg::kt_copy_value;
use super::kotlin_expr::{cond, expr, int_lit, kt_to_method, owned, place};
use super::kotlin_names::Names;
use super::kotlin_p111::array_parts;
use super::kotlin_proved::{direct_index_stmt, trap_elided};
use super::{TARGET, kt_ident, kt_name, kt_type};
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{
    MirArm, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirPlace, MirStmt, MirType,
};
use sal_mir::elide::ProvedNodes;
use sal_mir::trap::TrapCode;
use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Per-function printing state.
pub struct FnCx<'m> {
    pub mir: &'m MirModule,
    pub names: Names,
    /// `edit` parameters: shared JVM references overwritten in place (`assignFrom` / `copyInto`).
    edit: BTreeSet<String>,
    ret: &'m MirType,
    /// Enclosing loops; loop `d` is labelled `salLoop{d}@`.
    loops: usize,
    /// Certified checks of this `SAL-MIR` (`--proofs`; empty without proofs).
    pub proved_nodes: &'m ProvedNodes,
}

// @sace-calls from_u8
// @sace-calls message
/// The exception a `TrapIf` with `code` throws (`SAL <TrapCode::message>`).
fn trap_exception(code: u8) -> Result<String, EmitError> {
    let trap = TrapCode::from_u8(code).ok_or_else(|| unsupported(TARGET, format!("trap code {code}")))?;
    let class = match trap {
        TrapCode::Overflow | TrapCode::DivZero | TrapCode::Cast => "ArithmeticException",
        TrapCode::Contract => "IllegalStateException",
        TrapCode::Bounds => "IndexOutOfBoundsException",
        TrapCode::Assert => "AssertionError",
    };
    Ok(format!("{class}(\"SAL {}\")", trap.message()))
}

// @sace-calls for_fn
// @sace-calls emit_block
/// Prints `f` (a function of `mir`), dropping the checks of `proved_nodes`.
pub fn emit_kt_fn(out: &mut String, f: &MirFunction, mir: &MirModule, proved_nodes: &ProvedNodes) -> Result<(), EmitError> {
    let names = Names::for_fn(f);
    let mut params = Vec::with_capacity(f.params.len());
    let mut rebind = Vec::new();
    for p in &f.params {
        let n = names.local(&p.name);
        params.push(format!("{n}: {}", kt_type(&p.ty)?));
        if p.mode != ParamMode::Edit && names.is_assigned(&p.name) {
            rebind.push(n);
        }
    }
    let edit = f.params.iter().filter(|p| p.mode == ParamMode::Edit).map(|p| p.name.clone()).collect();
    let vis = if f.linkage == sal_mir::mir::MirLinkage::Internal { "private " } else { "" };
    let _ = writeln!(out, "{vis}fun {}({}): {} {{", kt_name(&f.name), params.join(", "), kt_type(&f.ret)?);
    for n in rebind {
        let _ = writeln!(out, "    var {n} = {n}");
    }
    let mut cx = FnCx { mir, names, edit, ret: &f.ret, loops: 0, proved_nodes };
    emit_block(out, &f.body, 4, &mut cx)?;
    if f.ret != MirType::Unit && !matches!(f.body.last(), Some(MirStmt::Return(_))) {
        out.push_str("    throw IllegalStateException(\"SAL: missing return\")\n");
    }
    out.push_str("}\n\n");
    Ok(())
}

/// The `result` local of an `ensures` exit (`Let result; checks..; Return(result)`) ending `rest`.
// @sace-calls is_result
fn ensures_exit<'s>(rest: &'s [MirStmt], cx: &FnCx<'_>) -> Option<&'s str> {
    let (Some(MirStmt::Let { name, .. }), Some(MirStmt::Return(Some(MirExpr { kind: MirExprKind::Local(r), .. })))) = (rest.first(), rest.last()) else {
        return None;
    };
    (name == r && *cx.ret != MirType::Unit && Names::is_result(name)).then_some(name.as_str())
}

// @sace-calls ensures_exit
// @sace-calls emit_stmt
fn emit_block(out: &mut String, stmts: &[MirStmt], indent: usize, cx: &mut FnCx<'_>) -> Result<(), EmitError> {
    let mut rest = stmts;
    while let Some((stmt, tail)) = rest.split_first() {
        if let Some(result) = ensures_exit(rest, cx) {
            let pad = " ".repeat(indent);
            let _ = writeln!(out, "{pad}return run {{");
            for s in rest.split_last().map_or(rest, |(_, body)| body) {
                emit_stmt(out, s, indent + 4, cx)?;
            }
            let _ = writeln!(out, "{pad}    {}\n{pad}}}", cx.names.local(result));
            return Ok(());
        }
        emit_stmt(out, stmt, indent, cx)?;
        rest = tail;
    }
    Ok(())
}

// @sace-calls emit_assign
// @sace-calls emit_if
// @sace-calls emit_loop
// @sace-calls emit_match
// @sace-calls emit_return
// @sace-calls trap_exception
// @sace-calls direct_index_stmt
// @sace-calls trap_elided
fn emit_stmt(out: &mut String, stmt: &MirStmt, indent: usize, cx: &mut FnCx<'_>) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    match stmt {
        MirStmt::Let { name, ty, value } => {
            let kw = if cx.names.is_assigned(name) { "var" } else { "val" };
            let _ = writeln!(out, "{pad}{kw} {}: {} = {}", cx.names.local(name), kt_type(ty)?, owned(value, cx)?);
        }
        MirStmt::Assign { place: p, value } => emit_assign(out, &pad, p, value, cx)?,
        MirStmt::If { cond: c, then_body, else_body } => emit_if(out, (c, then_body.as_slice(), else_body.as_slice()), indent, false, cx)?,
        MirStmt::While { .. } | MirStmt::ForRange { .. } => emit_loop(out, stmt, indent, cx)?,
        MirStmt::Break | MirStmt::Continue => {
            let depth = cx.loops.checked_sub(1).ok_or_else(|| unsupported(TARGET, "`break` / `continue` outside a loop"))?;
            let kw = if matches!(stmt, MirStmt::Break) { "break" } else { "continue" };
            let _ = writeln!(out, "{pad}{kw}@salLoop{depth}");
        }
        MirStmt::ArraySet { place: p, index, value } => {
            let (_, len) = array_parts(&p.ty)?;
            let idx = expr(index, cx)?;
            let slot = direct_index_stmt(stmt, &idx, cx).unwrap_or_else(|| format!("salIdx(({idx}).toLong(), {len})"));
            let _ = writeln!(out, "{pad}{}[{slot}] = {}", place(p, cx), owned(value, cx)?);
        }
        MirStmt::Match { scrutinee, arms } => emit_match(out, scrutinee, arms, indent, cx)?,
        MirStmt::TrapIf { code, .. } if trap_elided(stmt, *code, cx) => {}
        MirStmt::TrapIf { cond: c, code } => {
            let _ = writeln!(out, "{pad}if ({}) throw {}", cond(c, cx)?, trap_exception(*code)?);
        }
        MirStmt::Return(value) => emit_return(out, &pad, value.as_ref(), cx)?,
        MirStmt::Expr(e) => {
            let _ = writeln!(out, "{pad}{}", expr(e, cx)?);
        }
        MirStmt::Drop(_) => return Err(unsupported(TARGET, "Own<T> drops need the SAL heap runtime")),
    }
    Ok(())
}

/// `place = value`; a whole `edit` record / array is overwritten in place so the caller sees it.
fn emit_assign(out: &mut String, pad: &str, p: &MirPlace, value: &MirExpr, cx: &FnCx<'_>) -> Result<(), EmitError> {
    let target = place(p, cx);
    let shared = p.fields.is_empty() && cx.edit.contains(&p.local);
    let _ = match &p.ty {
        MirType::Record(_) if shared => writeln!(out, "{pad}{target}.assignFrom({})", expr(value, cx)?),
        MirType::Array(..) if shared => writeln!(out, "{pad}{}.copyInto({target})", owned(value, cx)?),
        _ if shared => return Err(unsupported(TARGET, format!("scalar `edit` parameter `{}`", p.local))),
        _ => writeln!(out, "{pad}{target} = {}", owned(value, cx)?),
    };
    Ok(())
}

/// `if` with `else if` chains for a lone nested `If` in the else branch.
// @sace-calls emit_block
fn emit_if(out: &mut String, (c, then_body, else_body): (&MirExpr, &[MirStmt], &[MirStmt]), indent: usize, chained: bool, cx: &mut FnCx<'_>) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let head = if chained { "} else if" } else { "if" };
    let _ = writeln!(out, "{pad}{head} ({}) {{", cond(c, cx)?);
    emit_block(out, then_body, indent + 4, cx)?;
    if let [MirStmt::If { cond: c2, then_body: t2, else_body: e2 }] = else_body {
        return emit_if(out, (c2, t2.as_slice(), e2.as_slice()), indent, true, cx);
    }
    if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}}} else {{");
        emit_block(out, else_body, indent + 4, cx)?;
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

/// Labelled `while` / `for (v in lo until hi)`; 8/16-bit and reassigned loop variables count
/// on a fresh native counter and rebind the variable at the top of each iteration.
// @sace-calls emit_block
fn emit_loop(out: &mut String, stmt: &MirStmt, indent: usize, cx: &mut FnCx<'_>) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let label = format!("salLoop{}", cx.loops);
    let body = match stmt {
        MirStmt::While { cond: c, body } => {
            let _ = writeln!(out, "{pad}{label}@ while ({}) {{", cond(c, cx)?);
            body
        }
        MirStmt::ForRange { var, ty: ty @ MirType::Int(w), start, end, body } => {
            let (lo, hi, name) = (expr(start, cx)?, expr(end, cx)?, cx.names.local(var));
            let native = matches!(w, IntWidth::Int32 | IntWidth::Int64 | IntWidth::UInt32 | IntWidth::UInt64);
            if native && !cx.names.is_assigned(var) {
                let _ = writeln!(out, "{pad}{label}@ for ({name} in ({lo}) until ({hi})) {{");
            } else {
                let raw = cx.names.fresh("salFor");
                let kw = if cx.names.is_assigned(var) { "var" } else { "val" };
                let (lo, hi, conv) = if native { (lo, hi, String::new()) } else { (format!("({lo}).toInt()"), format!("({hi}).toInt()"), format!(".{}()", kt_to_method(*w))) };
                let _ = writeln!(out, "{pad}{label}@ for ({raw} in ({lo}) until ({hi})) {{\n{pad}    {kw} {name}: {} = {raw}{conv}", kt_type(ty)?);
            }
            body
        }
        _ => return Err(unsupported(TARGET, "loop over a non-integer range")),
    };
    cx.loops += 1;
    let res = emit_block(out, body, indent + 4, cx);
    cx.loops -= 1;
    res?;
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

/// `val __sal_mN = scrutinee` then `when (__sal_mN)`; a match without a wildcard arm throws on
/// the impossible fallthrough so the `when` stays exhaustive.
// @sace-calls emit_block
// @sace-calls kt_copy_value
fn emit_match(out: &mut String, scrutinee: &MirExpr, arms: &[MirArm], indent: usize, cx: &mut FnCx<'_>) -> Result<(), EmitError> {
    let pad = " ".repeat(indent);
    let tmp = cx.names.fresh("__sal_m");
    let _ = writeln!(out, "{pad}val {tmp} = {}\n{pad}when ({tmp}) {{", expr(scrutinee, cx)?);
    for arm in arms {
        match (&arm.pattern, &scrutinee.ty) {
            (MirPattern::Wildcard, _) => {
                let _ = writeln!(out, "{pad}    else -> {{");
            }
            (MirPattern::Bool(b), _) => {
                let _ = writeln!(out, "{pad}    {b} -> {{");
            }
            (MirPattern::Int(n), ty) => {
                let _ = writeln!(out, "{pad}    {} -> {{", int_lit(ty, *n)?);
            }
            (MirPattern::Variant { name, bindings, .. }, MirType::Choice(choice)) => {
                let _ = writeln!(out, "{pad}    is {}.{} -> {{", kt_name(choice), kt_name(name));
                for b in bindings {
                    let kw = if cx.names.is_assigned(&b.local) { "var" } else { "val" };
                    let field = kt_copy_value(&format!("{tmp}.{}", kt_ident(&b.field)), &b.ty);
                    let _ = writeln!(out, "{pad}        {kw} {}: {} = {field}", cx.names.local(&b.local), kt_type(&b.ty)?);
                }
            }
            (MirPattern::Variant { name, .. }, ty) => return Err(unsupported(TARGET, format!("variant pattern `{name}` on `{ty:?}`"))),
        }
        emit_block(out, &arm.body, indent + 8, cx)?;
        let _ = writeln!(out, "{pad}    }}");
    }
    if !arms.iter().any(|a| a.pattern == MirPattern::Wildcard) {
        let _ = writeln!(out, "{pad}    else -> throw IllegalStateException(\"SAL: unmatched value\")");
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

/// `return value` (an owned copy); a `Unit` function evaluates its value for effects first.
fn emit_return(out: &mut String, pad: &str, value: Option<&MirExpr>, cx: &FnCx<'_>) -> Result<(), EmitError> {
    match value {
        Some(e) if *cx.ret == MirType::Unit => {
            if !matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_)) {
                let _ = writeln!(out, "{pad}{}", expr(e, cx)?);
            }
            let _ = writeln!(out, "{pad}return");
        }
        Some(e) => {
            let _ = writeln!(out, "{pad}return {}", owned(e, cx)?);
        }
        None => {
            let _ = writeln!(out, "{pad}return");
        }
    }
    Ok(())
}
