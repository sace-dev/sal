//! C11 control flow over `SAL-MIR`: `while` / `for` loops (a `break` that would only leave an
//! enclosing `switch` jumps to a label after its loop), `match` as a `switch` whose `default`
//! traps (fault code 4) when no arm is a wildcard (payload variants copy their bindings out of
//! the tagged union), bounds-checked array stores, and record / variant constructors (an
//! `Array` member is filled by `memcpy` into a zeroed temporary, since C cannot initialise an
//! array member from an array value). Under `--fault=flag` every value that may raise
//! `sal_fault` is bound and the flag polled right after it ([`FnCx::fault_guard`]), so a trap
//! leaves the function at once (scrubbing in-scope secrets) instead of looping on its zero
//! result; `sliceSet` stores through a mutable `Slice<T>` view after `sliceGet`'s bounds check.

#![forbid(unsafe_code)]

use super::c_conv::index_helper;
use super::c_fn::{FnCx, flush, unit_noop};
use super::c_ops::{TARGET, c_decl, c_ident, c_int_lit_typed, c_local, c_name, c_type, strip_outer_parens};
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType};
use std::fmt::Write as _;

/// The initializer of a record / variant member: an erased `Unit` member stores `0` after its
/// value is evaluated (a C comma expression accepts a `void` left operand).
// @sace-calls unit_noop
fn member_init(e: &MirExpr, v: &str) -> String {
    match &e.ty {
        MirType::Unit if unit_noop(e) || v == "((void)0)" => "0".to_string(),
        MirType::Unit => format!("({v}, 0)"),
        _ => v.to_string(),
    }
}

impl FnCx<'_> {
    /// `if (sal_fault) { <scrubs> return <zero>; }`: leave the function once a trap raised the
    /// flag (in-scope secret locals and secret parameter copies are zeroed first).
    pub fn fault_poll(&self) -> String {
        format!("if (sal_fault) {{ {}{}return{}; }}", self.live.concat(), self.exit_scrub, self.ret_tail)
    }

    /// `--fault=flag`: binds `code` (a checked helper, bounds-checked index or view, or call
    /// that may raise `sal_fault`) to a temporary in `pre` and polls the flag right after it,
    /// so no later operand or loop iteration computes on a trap's zero result. Abort mode, where
    /// a trap never returns, keeps `code` inline.
    // @sace-calls hoist
    // @sace-calls fault_poll
    pub fn fault_guard(&mut self, ty: &MirType, code: String, pre: &mut Vec<String>) -> Result<String, EmitError> {
        if !self.uses.fault_flag {
            return Ok(code);
        }
        let value = if *ty == MirType::Unit {
            pre.push(format!("{code};"));
            "((void)0)".to_string()
        } else {
            self.hoist(ty, &code, pre, pre.len())?
        };
        pre.push(self.fault_poll());
        Ok(value)
    }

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
    // @sace-calls secret_value
    // @sace-calls zero_place
    pub fn match_stmt(&mut self, scrutinee: &MirExpr, arms: &[MirArm], ind: usize, out: &mut String) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let mut pre = Vec::new();
        let (v, _) = self.rv(scrutinee, &mut pre)?;
        flush(out, &mut pre, &pad);
        let mark = self.live.len();
        let (scr, scrub) = if self.path_str(scrutinee).is_some() {
            (v, None)
        } else {
            let tmp = self.fresh();
            let _ = writeln!(out, "{pad}{} {tmp} = {v};", c_type(&scrutinee.ty, self.uses)?);
            // A secret scrutinee copy is dead once an arm copied its bindings out of it.
            let place = MirPlace { local: tmp.clone(), fields: Vec::new(), ty: scrutinee.ty.clone() };
            let scrub = if self.secret_value(scrutinee) { Some(self.zero_place(&place)?) } else { None };
            if self.uses.fault_flag {
                self.live.extend(scrub.iter().map(|z| format!("{z} ")));
            }
            (tmp, scrub)
        };
        let subject = match &scrutinee.ty {
            MirType::Bool => format!("(int)({scr})"),
            MirType::Choice(n) if self.has_payload(n) => format!("{scr}.tag"),
            _ => scr.clone(),
        };
        let _ = writeln!(out, "{pad}switch ({subject}) {{");
        self.loops.switch_depth += 1;
        for a in arms {
            self.arm(a, (&scr, &scrutinee.ty, scrub.as_deref()), ind + 4, out)?;
        }
        self.loops.switch_depth -= 1;
        if !arms.iter().any(|a| a.pattern == MirPattern::Wildcard) {
            let t = self.trap_stmt(4);
            let _ = writeln!(out, "{pad}    default: {t}");
        }
        let _ = writeln!(out, "{pad}}}");
        self.live.truncate(mark);
        Ok(())
    }

    /// One `case` of a `match` switch over `scr` (a path or temporary of type `scr_ty`, zeroed by
    /// `scrub` once the bindings are copied out); secret bindings join the fault-exit scrubs.
    // @sace-calls c_int_lit_typed
    // @sace-calls c_name
    // @sace-calls has_payload
    // @sace-calls c_local
    // @sace-calls c_ident
    // @sace-calls c_decl
    // @sace-calls block
    // @sace-calls note_secret_local
    fn arm(&mut self, arm: &MirArm, (scr, scr_ty, scrub): (&str, &MirType, Option<&str>), ind: usize, out: &mut String) -> Result<(), EmitError> {
        let (pad, inner, mark) = (" ".repeat(ind), " ".repeat(ind + 4), self.live.len());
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
                    for b in bindings.iter().filter(|b| b.ty != MirType::Unit) {
                        let (cb, src) = (c_local(&b.local), format!("{scr}.data.{vn}.{}", c_ident(&b.field)));
                        let decl = c_decl(&b.ty, &cb, self.uses)?;
                        let unread = if self.reads.contains(b.local.as_str()) { String::new() } else { format!(" (void){cb};") };
                        if matches!(b.ty, MirType::Array(..)) {
                            self.uses.uses_memcpy = true;
                            let _ = writeln!(out, "{inner}{decl}; memcpy({cb}, {src}, sizeof({cb}));{unread}");
                        } else {
                            let _ = writeln!(out, "{inner}{decl} = {src};{unread}");
                        }
                        self.note_secret_local(&b.local, &b.ty)?;
                    }
                } else {
                    let _ = writeln!(out, "{pad}case {cn}_{vn}: {{");
                }
            }
            (pattern, ty) => return Err(unsupported(TARGET, format!("pattern `{pattern:?}` on `{ty:?}`"))),
        }
        if let Some(z) = scrub {
            let _ = writeln!(out, "{inner}{z}");
        }
        self.block(&arm.body, ind + 4, out)?;
        self.live.truncate(mark);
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
    // @sace-calls slice_set
    // @sace-calls stable_value
    // @sace-calls fault_poll
    pub fn array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        if matches!(place.ty, MirType::Slice(_)) {
            return self.slice_set(place, index, value, pad, out);
        }
        let MirType::Array(elem, n) = &place.ty else { return Err(unsupported(TARGET, format!("`arraySet` on `{:?}`", place.ty))) };
        if matches!(**elem, MirType::Array(..)) {
            return Err(unsupported(TARGET, "nested Array element access"));
        }
        let cw = index.ty.int_width().ok_or_else(|| unsupported(TARGET, "array index type"))?;
        let mut pre = Vec::new();
        let (vals, hoisted, _) = self.seq(&[index, value], &mut pre)?;
        let i = vals[0].clone();
        let v = self.stable_value(value, &vals[1], hoisted[1], &mut pre)?;
        let mut slot = format!("{}({i}, {n}u)", index_helper(self.uses, cw));
        if self.uses.fault_flag {
            // A failed check must not store through its zero index.
            let tmp = self.fresh();
            pre.push(format!("uint64_t {tmp} = {slot};"));
            pre.push(self.fault_poll());
            slot = tmp;
        }
        flush(out, &mut pre, pad);
        let _ = writeln!(out, "{pad}{}[{slot}] = {v};", self.place_str(place));
        Ok(())
    }

    /// The stored value of an `arraySet` / `sliceSet`: bound to a temporary (before the bounds
    /// check) unless it was hoisted or no effect can change it.
    // @sace-calls path_str
    // @sace-calls fresh
    // @sace-calls c_decl
    fn stable_value(&mut self, value: &MirExpr, v: &str, hoisted: bool, pre: &mut Vec<String>) -> Result<String, EmitError> {
        let stable = matches!(value.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_)) || self.path_str(value).is_some();
        if hoisted || stable {
            return Ok(v.to_string());
        }
        let tmp = self.fresh();
        pre.push(format!("{} = {v};", c_decl(&value.ty, &tmp, self.uses)?));
        Ok(tmp)
    }

    /// `sliceSet` on a mutable `Slice<T>` view: index (bound once), then value, then the bounds
    /// check `sliceGet` applies (trap 5 unless `0 <= i < len`), then a store through the view's
    /// base. A C view keeps a `const` base for `read` slices too, so the store casts it back:
    /// every mutable view borrows a mutable array (`asEditSlice` / `subSliceEdit` of `edit`).
    // @sace-calls seq
    // @sace-calls fresh
    // @sace-calls stable_value
    // @sace-calls trap_stmt
    // @sace-calls place_str
    // @sace-calls c_type
    // @sace-calls flush
    fn slice_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        let MirType::Slice(elem) = &place.ty else { return Err(unsupported(TARGET, "sliceSet on a non-Slice")) };
        // Registers the view typedef (and rejects non-scalar elements) before the store.
        c_type(&place.ty, self.uses)?;
        let et = c_type(elem, self.uses)?;
        let mut pre = Vec::new();
        let (vals, hoisted, _) = self.seq(&[index, value], &mut pre)?;
        let at = self.fresh();
        // `seq` hoisted the index if the value needed setup, so binding it here keeps the order.
        pre.push(format!("int64_t {at} = (int64_t)({});", vals[0]));
        let v = self.stable_value(value, &vals[1], hoisted[1], &mut pre)?;
        flush(out, &mut pre, pad);
        let (view, fail) = (self.place_str(place), self.trap_stmt(5));
        let _ = writeln!(out, "{pad}if ((uint64_t){at} >= (uint64_t){view}.len) {{ {fail} }}");
        let _ = writeln!(out, "{pad}(({et} *){view}.base)[{at}] = {v};");
        Ok(())
    }

    /// A record (`tag = None`) or variant constructor over its fields in argument order.
    // @sace-calls seq
    // @sace-calls c_name
    // @sace-calls has_payload
    // @sace-calls c_ident
    // @sace-calls fresh
    // @sace-calls member_init
    // @sace-calls note_secret_temp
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
                let _ = if matches!(e.ty, MirType::Array(..)) { write!(block, "\nmemcpy({member}, {val}, sizeof({member}));") } else { write!(block, "\n{member} = {};", member_init(e, val)) };
            }
            pre.push(block);
            self.note_secret_temp(&tmp, &if variant.is_some() { MirType::Choice(name.to_string()) } else { MirType::Record(name.to_string()) }, &mut [])?;
            return Ok((tmp, false));
        }
        let inits: Vec<String> = fields.iter().zip(&vals).map(|((f, e), v)| format!(".{} = {}", c_ident(f), member_init(e, v))).collect();
        Ok((match (&variant, inits.is_empty()) {
            (None, true) => format!("({tname}){{0}}"),
            (None, false) => format!("({tname}){{ {} }}", inits.join(", ")),
            (Some(v), true) => format!("({tname}){{ .tag = {tname}_TAG_{v} }}"),
            (Some(v), false) => format!("({tname}){{ .tag = {tname}_TAG_{v}, .data = {{ .{v} = {{ {} }} }} }}", inits.join(", ")),
        }, eff))
    }
}
