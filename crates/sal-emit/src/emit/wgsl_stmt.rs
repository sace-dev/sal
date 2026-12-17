//! WGSL statements over `SAL-MIR`. Contracts and asserts arrive as `TrapIf` checks, emitted as
//! `if (cond) { sal_fault = 1u; return <zero>; }`, so a function stops at its first failed
//! `requires` / `ensures` / `assert`. Locals written after their declaration become `var`;
//! `for` ranges evaluate their bounds once and step in a `continuing` block, so `continue`
//! always advances the loop variable. A statement that called a faulting function polls
//! `sal_fault` right after it (and every loop head polls in a function that can fault), so a
//! fault unwinds to the host instead of spinning a loop on zeroed operands.

use super::TARGET;
use super::glsl_syntax::GpuLang;
use super::wgsl_call::wgsl_array_set;
use super::wgsl_check::wgsl_type_of;
use super::wgsl_expr::{WgslFn, wgsl_capture, wgsl_emit_expr, wgsl_flush, wgsl_local, wgsl_new_temp, wgsl_place_ref};
use crate::emit::{EmitError, unsupported};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirStmt, MirType, TRAP_CONTRACT};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// Placeholder line at each loop head, replaced by [`wgsl_fault_poll_text`] (or dropped) once the
/// whole function is printed and it is known whether it can fault.
pub(super) const WGSL_POLL_MARK: &str = "\u{1}sal_poll";

/// `if (sal_fault != 0u) { return <zero>; }` for a function returning `ret` (same in GLSL).
// @sace-calls zero
pub(super) fn wgsl_fault_poll_text(lang: GpuLang, mir: &MirModule, ret: &MirType) -> Result<String, EmitError> {
    let value = if *ret == MirType::Unit { String::new() } else { format!(" {}", lang.zero(mir, ret)?) };
    Ok(format!("if (sal_fault != 0u) {{ return{value}; }}"))
}

/// Polls `sal_fault` when the statement just emitted called a faulting function (`calls_before`:
/// `f.fault_calls` before it).
// @sace-calls wgsl_fault_poll_text
fn wgsl_poll_after(out: &mut String, pad: &str, f: &mut WgslFn<'_, '_>, calls_before: usize) -> Result<(), EmitError> {
    if f.fault_calls > calls_before {
        f.module.fault = true;
        let _ = writeln!(out, "{pad}{}", wgsl_fault_poll_text(f.module.lang, f.mir, &f.func.ret)?);
    }
    Ok(())
}

/// `if (cond) { sal_fault = 1u; return <zero>; }`.
// @sace-calls zero
fn wgsl_fault_check(out: &mut String, pad: &str, cond: &str, f: &mut WgslFn<'_, '_>) -> Result<(), EmitError> {
    f.module.fault = true;
    f.may_fault = true;
    let _ = writeln!(out, "{pad}if ({cond}) {{\n{pad}    sal_fault = 1u;");
    if f.func.ret == MirType::Unit {
        let _ = writeln!(out, "{pad}    return;");
    } else {
        let _ = writeln!(out, "{pad}    return {};", f.module.lang.zero(f.mir, &f.func.ret)?);
    }
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

/// An expression statement: a call stands alone, any other value is discarded with `_ =`.
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_flush
fn wgsl_expr_stmt(out: &mut String, pad: &str, f: &mut WgslFn<'_, '_>, e: &MirExpr) -> Result<(), EmitError> {
    if matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_)) && e.ty == MirType::Unit {
        return Ok(());
    }
    let value = wgsl_emit_expr(f, e)?;
    wgsl_flush(f, out, pad);
    if matches!(e.kind, MirExprKind::Call { .. }) {
        let _ = writeln!(out, "{pad}{value};");
    } else if e.ty != MirType::Unit {
        let discard = if f.module.lang == GpuLang::Glsl { "" } else { "_ = " };
        let _ = writeln!(out, "{pad}{discard}{value};");
    }
    Ok(())
}

/// `let` / `var name: T = value;` (an `old` snapshot keeps its unannotated `let`).
// @sace-calls wgsl_expr_stmt
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_flush
// @sace-calls wgsl_local
// @sace-calls wgsl_type_of
// @sace-calls decl
fn wgsl_let(out: &mut String, pad: &str, f: &mut WgslFn<'_, '_>, (name, ty, value): (&str, &MirType, &MirExpr)) -> Result<(), EmitError> {
    if *ty == MirType::Unit {
        return wgsl_expr_stmt(out, pad, f, value);
    }
    let rhs = wgsl_emit_expr(f, value)?;
    wgsl_flush(f, out, pad);
    let local = wgsl_local(f, name);
    if f.module.lang == GpuLang::Glsl {
        let _ = writeln!(out, "{pad}{} = {rhs};", GpuLang::Glsl.decl(true, &local, ty)?);
    } else if name == "old" || name.starts_with("old.") {
        let _ = writeln!(out, "{pad}let {local} = {rhs};");
    } else {
        let kw = if f.vars.contains(name) { "var" } else { "let" };
        let _ = writeln!(out, "{pad}{kw} {local}: {} = {rhs};", wgsl_type_of(ty)?);
    }
    Ok(())
}

/// `var i: T = start; let end: T = end; loop { if (!(i < end)) { break; } body continuing { i += 1 } }`
/// (GLSL: `T i = start; T end = end; for (;; i = i + 1) { if (!(i < end)) { break; } body }`).
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_flush
// @sace-calls wgsl_local
// @sace-calls wgsl_new_temp
// @sace-calls wgsl_type_of
// @sace-calls wgsl_block
// @sace-calls wgsl_poll_after
// @sace-calls decl
fn wgsl_for(out: &mut String, indent: usize, f: &mut WgslFn<'_, '_>, (var, ty, start, end, body): (&str, &MirType, &MirExpr, &MirExpr, &[MirStmt])) -> Result<(), EmitError> {
    let (pad, calls_before) = (" ".repeat(indent), f.fault_calls);
    let lang = f.module.lang;
    let first = wgsl_emit_expr(f, start)?;
    wgsl_flush(f, out, &pad);
    let name = wgsl_local(f, var);
    let _ = writeln!(out, "{pad}{} = {first};", lang.decl(true, &name, ty)?);
    let last = wgsl_emit_expr(f, end)?;
    wgsl_flush(f, out, &pad);
    let bound = wgsl_new_temp(f);
    let unsigned = *ty == MirType::Int(IntWidth::UInt32);
    let one = if unsigned { "1u" } else if lang == GpuLang::Glsl { "1" } else { "1i" };
    let _ = writeln!(out, "{pad}{} = {last};", lang.decl(false, &bound, ty)?);
    wgsl_poll_after(out, &pad, f, calls_before)?;
    let head = if lang == GpuLang::Glsl { format!("for (;; {name} = {name} + {one}) {{") } else { "loop {".to_string() };
    let _ = writeln!(out, "{pad}{head}\n{pad}    {WGSL_POLL_MARK}\n{pad}    if (!({name} < {bound})) {{ break; }}");
    wgsl_block(out, body, indent + 4, f)?;
    if lang == GpuLang::Glsl {
        let _ = writeln!(out, "{pad}}}");
    } else {
        let _ = writeln!(out, "{pad}    continuing {{\n{pad}        {name} = {name} + {one};\n{pad}    }}\n{pad}}}");
    }
    Ok(())
}

/// `while (cond)`, or `loop { setup; if (!(cond)) { break; } ... }` when the condition needs
/// setup or calls a faulting function (polled before the test).
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_flush
// @sace-calls wgsl_block
// @sace-calls wgsl_capture
// @sace-calls wgsl_poll_after
fn wgsl_while(out: &mut String, indent: usize, f: &mut WgslFn<'_, '_>, cond: &MirExpr, body: &[MirStmt]) -> Result<(), EmitError> {
    let (pad, calls_before) = (" ".repeat(indent), f.fault_calls);
    let mut cond = wgsl_emit_expr(f, cond)?;
    if f.setup.is_empty() && f.fault_calls == calls_before {
        let _ = writeln!(out, "{pad}while ({cond}) {{\n{pad}    {WGSL_POLL_MARK}");
    } else {
        if f.fault_calls > calls_before {
            let at = f.setup.len();
            wgsl_capture(f, &mut cond, Some(&MirType::Bool), at)?;
        }
        let inner = format!("{pad}    ");
        let head = if f.module.lang == GpuLang::Glsl { "for (;;) {" } else { "loop {" };
        let _ = writeln!(out, "{pad}{head}\n{inner}{WGSL_POLL_MARK}");
        wgsl_flush(f, out, &inner);
        wgsl_poll_after(out, &inner, f, calls_before)?;
        let _ = writeln!(out, "{pad}    if (!({cond})) {{ break; }}");
    }
    wgsl_block(out, body, indent + 4, f)?;
    let _ = writeln!(out, "{pad}}}");
    Ok(())
}

/// Every statement of `body` at `indent`.
// @sace-calls wgsl_emit_stmt
fn wgsl_block(out: &mut String, body: &[MirStmt], indent: usize, f: &mut WgslFn<'_, '_>) -> Result<(), EmitError> {
    body.iter().try_for_each(|stmt| wgsl_emit_stmt(out, stmt, indent, f))
}

/// `return;` / `return value;` (a `Unit` value is evaluated for its effects, then `return;`).
// @sace-calls wgsl_expr_stmt
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_flush
fn wgsl_return(out: &mut String, pad: &str, f: &mut WgslFn<'_, '_>, value: Option<&MirExpr>) -> Result<(), EmitError> {
    match value {
        Some(e) if e.ty != MirType::Unit => {
            let v = wgsl_emit_expr(f, e)?;
            wgsl_flush(f, out, pad);
            let _ = writeln!(out, "{pad}return {v};");
        }
        Some(e) => {
            wgsl_expr_stmt(out, pad, f, e)?;
            let _ = writeln!(out, "{pad}return;");
        }
        None => {
            let _ = writeln!(out, "{pad}return;");
        }
    }
    Ok(())
}

/// One `SAL-MIR` statement at `indent`.
// @sace-calls wgsl_let
// @sace-calls wgsl_place_ref
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_flush
// @sace-calls wgsl_block
// @sace-calls wgsl_while
// @sace-calls wgsl_for
// @sace-calls wgsl_array_set
// @sace-calls wgsl_fault_check
// @sace-calls wgsl_return
// @sace-calls wgsl_expr_stmt
// @sace-calls wgsl_capture
// @sace-calls wgsl_poll_after
// @sace-calls proved_stmt
pub(super) fn wgsl_emit_stmt(out: &mut String, stmt: &MirStmt, indent: usize, f: &mut WgslFn<'_, '_>) -> Result<(), EmitError> {
    let (pad, calls_before) = (" ".repeat(indent), f.fault_calls);
    match stmt {
        MirStmt::Let { name, ty, value } => wgsl_let(out, &pad, f, (name, ty, value))?,
        MirStmt::Assign { place, value } => {
            let target = wgsl_place_ref(f, place);
            let value = wgsl_emit_expr(f, value)?;
            wgsl_flush(f, out, &pad);
            let _ = writeln!(out, "{pad}{target} = {value};");
        }
        MirStmt::If { cond, then_body, else_body } => {
            let mut cond = wgsl_emit_expr(f, cond)?;
            if f.fault_calls > calls_before {
                let at = f.setup.len();
                wgsl_capture(f, &mut cond, Some(&MirType::Bool), at)?;
            }
            wgsl_flush(f, out, &pad);
            wgsl_poll_after(out, &pad, f, calls_before)?;
            let _ = writeln!(out, "{pad}if ({cond}) {{");
            wgsl_block(out, then_body, indent + 4, f)?;
            if !else_body.is_empty() {
                let _ = writeln!(out, "{pad}}} else {{");
                wgsl_block(out, else_body, indent + 4, f)?;
            }
            let _ = writeln!(out, "{pad}}}");
        }
        MirStmt::While { cond, body } => wgsl_while(out, indent, f, cond, body)?,
        MirStmt::ForRange { var, ty, start, end, body } => wgsl_for(out, indent, f, (var, ty, start, end, body))?,
        MirStmt::Break => {
            let _ = writeln!(out, "{pad}break;");
        }
        MirStmt::Continue => {
            let _ = writeln!(out, "{pad}continue;");
        }
        MirStmt::ArraySet { place, index, value } => {
            let proved = f.proved_stmt(stmt, SiteKind::ArrayBounds);
            wgsl_array_set(out, &pad, f, (place, index, value), proved)?;
        }
        MirStmt::TrapIf { code: TRAP_CONTRACT, .. } if f.proved_stmt(stmt, SiteKind::Contract) => {}
        MirStmt::TrapIf { cond, .. } => {
            let cond = wgsl_emit_expr(f, cond)?;
            wgsl_flush(f, out, &pad);
            wgsl_fault_check(out, &pad, &cond, f)?;
        }
        MirStmt::Return(value) => wgsl_return(out, &pad, f, value.as_ref())?,
        MirStmt::Expr(e) => wgsl_expr_stmt(out, &pad, f, e)?,
        MirStmt::Match { .. } | MirStmt::Drop(_) => return Err(unsupported(TARGET, "match / Own drops")),
    }
    if matches!(stmt, MirStmt::Let { .. } | MirStmt::Assign { .. } | MirStmt::ArraySet { .. } | MirStmt::TrapIf { .. } | MirStmt::Expr(_)) {
        wgsl_poll_after(out, &pad, f, calls_before)?;
    }
    Ok(())
}
