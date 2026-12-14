//! C11 control flow over `SAL-MIR`: `while` / `for` loops (a `break` that would only leave an
//! enclosing `switch` jumps to a label after its loop), `match` as a `switch` whose `default`
//! traps (fault code 4) when no arm is a wildcard (payload variants copy their bindings out of
//! the tagged union), bounds-checked array stores, and record / variant constructors (an
//! `Array` member is filled by `memcpy` into a zeroed temporary, since C cannot initialise an
//! array member from an array value).

#![forbid(unsafe_code)]

use super::c_conv::index_helper;
use super::c_fn::{FnCx, flush};
use super::c_ops::{TARGET, c_decl, c_ident, c_int_lit_typed, c_local, c_name, c_type, strip_outer_parens};
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType};
use std::fmt::Write as _;

impl FnCx<'_> {
    /// `while` (a condition needing setup re-runs it at the loop head) and `for` ranges (bounds
    /// evaluated once, `var < end` so the step never overflows).
    // @sace-calls rv
    // @sace-calls seq
    // @sace-calls flush
    // @sace-calls fresh
    // @sace-calls c_type
    // @sace-calls c_local
    // @sace-calls strip_outer_parens
    // @sace-calls block
    pub fn loop_stmt(&mut self, s: &MirStmt, ind: usize, out: &mut String) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let mut pre = Vec::new();
        let body = match s {
            MirStmt::While { cond, body } => {
                let (c, _) = self.rv(cond, &mut pre)?;
                if pre.is_empty() {
                    let _ = writeln!(out, "{pad}while ({}) {{", strip_outer_parens(&c));
                } else {
                    let _ = writeln!(out, "{pad}for (;;) {{");
                    flush(out, &mut pre, &format!("{pad}    "));
                    let _ = writeln!(out, "{pad}    if (!({})) {{ break; }}", strip_outer_parens(&c));
                }
                body
            }
            MirStmt::ForRange { var, ty, start, end, body } => {
                let (bounds, _, _) = self.seq(&[start, end], &mut pre)?;
                flush(out, &mut pre, &pad);
                let (t, v, e) = (c_type(ty, self.uses)?, c_local(var), self.fresh());
                let _ = writeln!(out, "{pad}for ({t} {v} = {}, {e} = {}; {v} < {e}; {v}++) {{", bounds[0], bounds[1]);
                body
            }
            _ => return Ok(()),
        };
        let id = self.loops.next;
        self.loops.next += 1;
        self.loops.stack.push((id, self.loops.switch_depth, false));
        self.block(body, ind + 4, out)?;
        let used = self.loops.stack.pop().is_some_and(|(_, _, used)| used);
        let _ = writeln!(out, "{pad}}}");
        if used {
            let _ = writeln!(out, "{pad}sal_brk{id}:;");
        }
        Ok(())
    }

    /// `continue` always targets the innermost loop; `break` from inside a `switch` uses `goto`.
    pub fn jump(&mut self, is_break: bool, pad: &str, out: &mut String) -> Result<(), EmitError> {
        let depth = self.loops.switch_depth;
        let Some((id, entry_depth, used)) = self.loops.stack.last_mut() else {
            return Err(unsupported(TARGET, "`break` / `continue` outside a loop"));
        };
        let line = match (is_break, depth > *entry_depth) {
            (false, _) => "continue;".to_string(),
            (true, true) => {
                *used = true;
                format!("goto sal_brk{id};")
            }
            (true, false) => "break;".to_string(),
        };
        let _ = writeln!(out, "{pad}{line}");
        Ok(())
    }

    /// `switch` over a match scrutinee (bound to a temporary unless it is a plain path).
    // @sace-calls rv
    // @sace-calls path_str
    // @sace-calls flush
    // @sace-calls fresh
    // @sace-calls c_type
    // @sace-calls arm
    // @sace-calls trap_stmt
    pub fn match_stmt(&mut self, scrutinee: &MirExpr, arms: &[MirArm], ind: usize, out: &mut String) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let mut pre = Vec::new();
        let (v, _) = self.rv(scrutinee, &mut pre)?;
        flush(out, &mut pre, &pad);
        let scr = if self.path_str(scrutinee).is_some() {
            v
        } else {
            let tmp = self.fresh();
            let _ = writeln!(out, "{pad}{} {tmp} = {v};", c_type(&scrutinee.ty, self.uses)?);
            tmp
        };
        let subject = match &scrutinee.ty {
            MirType::Bool => format!("(int)({scr})"),
            MirType::Choice(n) if self.has_payload(n) => format!("{scr}.tag"),
            _ => scr.clone(),
        };
        let _ = writeln!(out, "{pad}switch ({subject}) {{");
        self.loops.switch_depth += 1;
        for a in arms {
            self.arm(a, &scr, &scrutinee.ty, ind + 4, out)?;
        }
        self.loops.switch_depth -= 1;
        if !arms.iter().any(|a| a.pattern == MirPattern::Wildcard) {
            let t = self.trap_stmt(4);
            let _ = writeln!(out, "{pad}    default: {t}");
        }
        let _ = writeln!(out, "{pad}}}");
        Ok(())
    }

    /// One `case` of a `match` switch over `scr` (a path or temporary of type `scr_ty`).
    // @sace-calls c_int_lit_typed
    // @sace-calls c_name
    // @sace-calls has_payload
    // @sace-calls c_local
    // @sace-calls c_ident
    // @sace-calls c_decl
    // @sace-calls block
    fn arm(&mut self, arm: &MirArm, scr: &str, scr_ty: &MirType, ind: usize, out: &mut String) -> Result<(), EmitError> {
        let (pad, inner) = (" ".repeat(ind), " ".repeat(ind + 4));
        match (&arm.pattern, scr_ty) {
            (MirPattern::Wildcard, _) => {
                let _ = writeln!(out, "{pad}default: {{");
            }
            (MirPattern::Bool(b), _) => {
                let _ = writeln!(out, "{pad}case {}: {{", i32::from(*b));
            }
            (MirPattern::Int(n), ty) => {
                let _ = writeln!(out, "{pad}case {}: {{", c_int_lit_typed(*n, ty.int_width())?);
            }
            (MirPattern::Variant { name, bindings, .. }, MirType::Choice(ch)) => {
                let (cn, vn) = (c_name(ch), c_name(name.rsplit("::").next().unwrap_or(name)));
                if self.has_payload(ch) {
                    let _ = writeln!(out, "{pad}case {cn}_TAG_{vn}: {{");
                    for b in bindings {
                        let (cb, src) = (c_local(&b.local), format!("{scr}.data.{vn}.{}", c_ident(&b.field)));
                        let decl = c_decl(&b.ty, &cb, self.uses)?;
                        let unread = if self.reads.contains(b.local.as_str()) { String::new() } else { format!(" (void){cb};") };
                        if matches!(b.ty, MirType::Array(..)) {
                            self.uses.uses_memcpy = true;
                            let _ = writeln!(out, "{inner}{decl}; memcpy({cb}, {src}, sizeof({cb}));{unread}");
                        } else {
                            let _ = writeln!(out, "{inner}{decl} = {src};{unread}");
                        }
                    }
                } else {
                    let _ = writeln!(out, "{pad}case {cn}_{vn}: {{");
                }
            }
            (pattern, ty) => return Err(unsupported(TARGET, format!("pattern `{pattern:?}` on `{ty:?}`"))),
        }
        self.block(&arm.body, ind + 4, out)?;
        if !matches!(arm.body.last(), Some(MirStmt::Return(_))) {
            let _ = writeln!(out, "{inner}break;");
        }
        let _ = writeln!(out, "{pad}}}");
        Ok(())
    }

    /// `arraySet`: index, then value (bound first unless it cannot change), then the bounds check.
    // @sace-calls seq
    // @sace-calls path_str
    // @sace-calls fresh
    // @sace-calls index_helper
    // @sace-calls place_str
    // @sace-calls flush
    pub fn array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        let MirType::Array(elem, n) = &place.ty else { return Err(unsupported(TARGET, "arraySet on a non-Array")) };
        if matches!(**elem, MirType::Array(..)) {
            return Err(unsupported(TARGET, "nested Array element access"));
        }
        let cw = index.ty.int_width().ok_or_else(|| unsupported(TARGET, "array index type"))?;
        let mut pre = Vec::new();
        let (vals, hoisted, _) = self.seq(&[index, value], &mut pre)?;
        let (i, mut v) = (vals[0].clone(), vals[1].clone());
        let stable = matches!(value.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_)) || self.path_str(value).is_some();
        if !hoisted[1] && !stable {
            let tmp = self.fresh();
            pre.push(format!("{} = {v};", c_decl(&value.ty, &tmp, self.uses)?));
            v = tmp;
        }
        flush(out, &mut pre, pad);
        let check = index_helper(self.uses, cw);
        let _ = writeln!(out, "{pad}{}[{check}({i}, {n}u)] = {v};", self.place_str(place));
        Ok(())
    }

    /// A record (`tag = None`) or variant constructor over its fields in argument order.
    // @sace-calls seq
    // @sace-calls c_name
    // @sace-calls has_payload
    // @sace-calls c_ident
    // @sace-calls fresh
    pub fn ctor(&mut self, name: &str, tag: Option<i64>, fields: &[(String, MirExpr)], pre: &mut Vec<String>) -> Result<(String, bool), EmitError> {
        let (vals, _, eff) = self.seq(&fields.iter().map(|(_, v)| v).collect::<Vec<_>>(), pre)?;
        let tname = c_name(name);
        let variant = match tag {
            None => None,
            Some(tag) => {
                let v = self.m.choices.get(name).and_then(|c| c.variants.iter().find(|v| v.tag == tag));
                let raw = &v.ok_or_else(|| unsupported(TARGET, format!("unknown variant #{tag} of `{name}`")))?.name;
                let vname = c_name(raw.rsplit("::").next().unwrap_or(raw));
                if !self.has_payload(name) {
                    return Ok((format!("{tname}_{vname}"), eff));
                }
                Some(vname)
            }
        };
        let prefix = variant.as_ref().map_or(String::new(), |v| format!(".data.{v}"));
        if fields.iter().any(|(_, v)| matches!(v.ty, MirType::Array(..))) {
            self.uses.uses_memcpy = true;
            let tmp = self.fresh();
            let mut block = format!("{tname} {tmp};\nmemset(&{tmp}, 0, sizeof({tmp}));");
            if let Some(v) = &variant {
                let _ = write!(block, "\n{tmp}.tag = {tname}_TAG_{v};");
            }
            for ((f, e), val) in fields.iter().zip(&vals) {
                let member = format!("{tmp}{prefix}.{}", c_ident(f));
                let _ = if matches!(e.ty, MirType::Array(..)) { write!(block, "\nmemcpy({member}, {val}, sizeof({member}));") } else { write!(block, "\n{member} = {val};") };
            }
            pre.push(block);
            return Ok((tmp, false));
        }
        let inits: Vec<String> = fields.iter().zip(&vals).map(|((f, _), v)| format!(".{} = {v}", c_ident(f))).collect();
        Ok((match (&variant, inits.is_empty()) {
            (None, true) => format!("({tname}){{0}}"),
            (None, false) => format!("({tname}){{ {} }}", inits.join(", ")),
            (Some(v), true) => format!("({tname}){{ .tag = {tname}_TAG_{v} }}"),
            (Some(v), false) => format!("({tname}){{ .tag = {tname}_TAG_{v}, .data = {{ .{v} = {{ {} }} }} }}", inits.join(", ")),
        }, eff))
    }
}
