//! `SAL-MIR` statements as ES2022: `let` locals (every `SAL-MIR` name is unique per function),
//! value-semantic assignment (`salAssignObj` through a whole `edit` parameter), labelled
//! `while` / `for` loops so `break` / `continue` escape a `switch`, tag / integer / boolean
//! `switch` matches with cloned payload bindings, bounds-checked `salSet`, and `TrapIf` as
//! `salTrap(code)` (certified `--proofs` stores and `Contract` traps print via `js_proofs`).

#![forbid(unsafe_code)]

use super::super::EmitError;
use super::super::common::unsupported;
use super::js_expr::{array_len, expr, owned, place};
use super::is_composite;
use super::js_proofs::{JsCx, js_proved_stmt};
use super::js_runtime::{TARGET, int_lit, js_ident, js_local, js_tag};
use sal_mir::mir::{MirArm, MirExpr, MirPattern, MirStmt, MirType};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Per-function printing state.
pub(super) struct JsBody<'m> {
    pub(super) m: &'m JsCx<'m>,
    pub(super) out: String,
    /// `SAL-MIR` names of the `edit` parameters (assigned in place, never rebound).
    pub(super) edit_params: BTreeSet<String>,
    /// Enclosing loops; loop `d` is labelled `sal_loop{d}`.
    loop_depth: usize,
    /// Next match scrutinee temporary `$$m{n}` (no `SAL-MIR` name starts with `$$`).
    match_seq: usize,
}

impl<'m> JsBody<'m> {
    pub(super) const fn new(m: &'m JsCx<'m>, edit_params: BTreeSet<String>) -> Self {
        Self { m, out: String::new(), edit_params, loop_depth: 0, match_seq: 0 }
    }
}

fn line(st: &mut JsBody<'_>, indent: usize, text: &str) {
    let _ = writeln!(st.out, "{:indent$}{text}", "");
}

/// Prints every statement of `body` at `indent`.
// @sace-calls stmt
pub(super) fn block(st: &mut JsBody<'_>, body: &[MirStmt], indent: usize) -> Result<(), EmitError> {
    body.iter().try_for_each(|s| stmt(st, s, indent))
}

/// `sal_loop{d}: <head> {` .. `}` with the body one loop deeper.
// @sace-calls line
// @sace-calls block
fn looped(st: &mut JsBody<'_>, head: &str, body: &[MirStmt], indent: usize) -> Result<(), EmitError> {
    let depth = st.loop_depth;
    line(st, indent, &format!("sal_loop{depth}: {head} {{"));
    st.loop_depth += 1;
    let res = block(st, body, indent + 2);
    st.loop_depth = depth;
    res?;
    line(st, indent, "}");
    Ok(())
}

// @sace-calls line
// @sace-calls block
// @sace-calls looped
// @sace-calls emit_match
// @sace-calls expr
// @sace-calls owned
// @sace-calls place
// @sace-calls array_len
// @sace-calls is_composite
// @sace-calls js_local
// @sace-calls js_proved_stmt
fn stmt(st: &mut JsBody<'_>, s: &MirStmt, indent: usize) -> Result<(), EmitError> {
    let m = st.m;
    if let Some(text) = js_proved_stmt(s, m)? {
        if !text.is_empty() {
            line(st, indent, &text);
        }
        return Ok(());
    }
    match s {
        MirStmt::Let { name, value, .. } => line(st, indent, &format!("let {} = {};", js_local(name), owned(value, m)?)),
        MirStmt::Assign { place: p, value } => {
            let v = owned(value, m)?;
            if p.fields.is_empty() && is_composite(&p.ty) && st.edit_params.contains(&p.local) {
                line(st, indent, &format!("salAssignObj({}, {v});", js_local(&p.local)));
            } else if p.fields.is_empty() && matches!(p.ty, MirType::Slice(_)) && st.edit_params.contains(&p.local) {
                line(st, indent, &format!("Object.assign({}, {v});", js_local(&p.local)));
            } else {
                line(st, indent, &format!("{} = {v};", place(p)));
            }
        }
        MirStmt::If { cond, then_body, else_body } => {
            line(st, indent, &format!("if ({}) {{", expr(cond, m)?));
            block(st, then_body, indent + 2)?;
            if !else_body.is_empty() {
                line(st, indent, "} else {");
                block(st, else_body, indent + 2)?;
            }
            line(st, indent, "}");
        }
        MirStmt::While { cond, body } => looped(st, &format!("while ({})", expr(cond, m)?), body, indent)?,
        MirStmt::ForRange { var, start, end, body, .. } => {
            let (v, stop) = (js_local(var), format!("$$end{}", st.loop_depth));
            let head = format!("for (let {v} = {}, {stop} = {}; {v} < {stop}; {v} += 1n)", expr(start, m)?, expr(end, m)?);
            looped(st, &head, body, indent)?;
        }
        MirStmt::Break | MirStmt::Continue => {
            let depth = st.loop_depth.checked_sub(1).ok_or_else(|| unsupported(TARGET, "`break` / `continue` outside a loop"))?;
            let kw = if matches!(s, MirStmt::Break) { "break" } else { "continue" };
            line(st, indent, &format!("{kw} sal_loop{depth};"));
        }
        MirStmt::ArraySet { place: p, index, value } => {
            let set = match &p.ty {
                MirType::Slice(_) => format!("salSliceSet({}, {}, {});", place(p), expr(index, m)?, owned(value, m)?),
                _ => format!("salSet({}, {}, {}, {});", place(p), expr(index, m)?, owned(value, m)?, array_len(&p.ty)?),
            };
            line(st, indent, &set);
        }
        MirStmt::Match { scrutinee, arms } => emit_match(st, scrutinee, arms, indent)?,
        MirStmt::TrapIf { cond, code } => line(st, indent, &format!("if ({}) salTrap({code});", expr(cond, m)?)),
        MirStmt::Return(None) => line(st, indent, "return;"),
        MirStmt::Return(Some(value)) => line(st, indent, &format!("return {};", owned(value, m)?)),
        MirStmt::Expr(e) => line(st, indent, &format!("{};", expr(e, m)?)),
        MirStmt::Drop(_) => return Err(unsupported(TARGET, "Own<T> drops")),
    }
    Ok(())
}

/// `switch` over a choice tag (payload bindings copied out of the scrutinee), an integer, or a
/// boolean; arms never fall through, and a match without a wildcard arm traps on any other value.
// @sace-calls line
// @sace-calls block
// @sace-calls expr
// @sace-calls int_lit
// @sace-calls js_tag
// @sace-calls js_local
// @sace-calls js_ident
// @sace-calls is_composite
fn emit_match(st: &mut JsBody<'_>, scrutinee: &MirExpr, arms: &[MirArm], indent: usize) -> Result<(), EmitError> {
    let scr = format!("$$m{}", st.match_seq);
    st.match_seq += 1;
    line(st, indent, &format!("const {scr} = {};", expr(scrutinee, st.m)?));
    let on_tag = matches!(scrutinee.ty, MirType::Choice(_));
    line(st, indent, &format!("switch ({scr}{}) {{", if on_tag { ".tag" } else { "" }));
    for arm in arms {
        let head = match &arm.pattern {
            MirPattern::Variant { name, .. } if on_tag => format!("case {}: {{", js_tag(name)),
            MirPattern::Int(n) if !on_tag => format!("case {}: {{", int_lit(*n)),
            MirPattern::Bool(b) if !on_tag => format!("case {b}: {{"),
            MirPattern::Wildcard => "default: {".to_string(),
            other => return Err(unsupported(TARGET, format!("pattern `{other:?}` on `{:?}`", scrutinee.ty))),
        };
        line(st, indent + 2, &head);
        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
            for b in bindings {
                let field = format!("{scr}.{}", js_ident(&b.field));
                let value = if is_composite(&b.ty) { format!("salClone({field})") } else { field };
                line(st, indent + 4, &format!("let {} = {value};", js_local(&b.local)));
            }
        }
        block(st, &arm.body, indent + 4)?;
        line(st, indent + 4, "break;");
        line(st, indent + 2, "}");
    }
    if !arms.iter().any(|a| a.pattern == MirPattern::Wildcard) {
        line(st, indent + 2, &format!("default: salTrap({});", sal_mir::mir::TRAP_CONTRACT));
    }
    line(st, indent, "}");
    Ok(())
}
