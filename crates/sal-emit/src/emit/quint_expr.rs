//! `FIR` expressions as Quint for `sal emit quint`. An expression that cannot fault is a plain
//! Quint term; one that can is a `SalR[T]` computation: a `Check` is
//! `if (not(cond)) SalFault("<site>") else ..`, and every faulting operand is bound left to
//! right with `match .. { | SalOk(x) => .. | SalFault(f) => SalFault(f) }` before its node.
//! Loops and quantifiers are in [`super::quint_loop`].

use super::quint_loop::{quint_loop_expr, quint_loop_let, quint_mentions, quint_operands, quint_quant, quint_rebuild, quint_strip_ret, quint_tail_steps};
use super::quint_names::{QuintLocals, QuintNames};
use super::quint_ops::{quint_atom, quint_const_true, quint_logic, quint_negate, quint_prim};
use super::quint_types::quint_default;
use super::{EmitError, QuintFaulty, QuintHelper, quint_unsupported};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FaultKind, FirArm, FirBind, FirExpr, FirLit, FirModule, FirPattern, FirPrim, FirType, FirVar, ObligationSite, SiteId};
use std::collections::BTreeSet;

/// Per-function lowering state.
pub(super) struct QuintCx<'a> {
    pub(super) fir: &'a FirModule,
    pub(super) names: &'a QuintNames,
    pub(super) faulty: &'a QuintFaulty,
    /// The SAL function (or law) whose obligation sites the fault strings name.
    pub(super) owner: &'a str,
    pub(super) sites: &'a [ObligationSite],
    /// The function's whole result (`edit` outputs included): a loop's `return` slot.
    pub(super) ret: FirType,
    pub(super) locals: QuintLocals,
    pub(super) uses: BTreeSet<QuintHelper>,
    /// Conditions of the enclosing checks (proving the guarded operations in range).
    pub(super) guards: Vec<FirExpr>,
    /// Enclosing loops: the accumulator of each loop whose body exits early, else `None`.
    pub(super) frames: Vec<Option<String>>,
    pub(super) next_var: u32,
}

/// Indents every line of `s` after the first by `n` spaces.
pub(super) fn quint_indent(s: &str, n: usize) -> String {
    s.replace('\n', &format!("\n{}", " ".repeat(n)))
}

/// `{ val ..  tail }`, or just `tail` without bindings; a `tail` block is merged in.
// @sace-calls quint_indent
pub(super) fn quint_block(lines: &[String], tail: &str) -> String {
    if lines.is_empty() {
        return tail.to_string();
    }
    let mut body: Vec<String> = lines.iter().map(|l| format!("  {}", quint_indent(l, 2))).collect();
    // Exactly one block (every body line indented): its lines are already at this depth.
    match tail.strip_prefix("{\n").and_then(|t| t.strip_suffix("\n}")) {
        Some(inner) if inner.lines().all(|l| l.starts_with("  ")) => body.push(inner.to_string()),
        _ => body.push(format!("  {}", quint_indent(tail, 2))),
    }
    format!("{{\n{}\n}}", body.join("\n"))
}

/// `match m { | SalOk(t) => rest | SalFault(salF) => SalFault(salF) }`.
// @sace-calls quint_indent
pub(super) fn quint_bind_fault(m: &str, t: &str, rest: &str) -> String {
    format!("match {} {{\n  | SalOk({t}) => {}\n  | SalFault(salF) => SalFault(salF)\n}}", quint_indent(m, 2), quint_indent(rest, 2))
}

impl QuintCx<'_> {
    /// A fresh synthetic variable named `name` (an emitter temporary).
    // @sace-calls quint_bind_temp
    pub(super) fn quint_fresh(&mut self, name: &str, ty: Option<FirType>) -> FirVar {
        self.next_var += 1;
        let v = FirVar((1 << 30) + self.next_var);
        self.locals.quint_bind_temp(v, name, ty);
        v
    }

    /// `"<site kind>@<owner>#s<site>"`, the fault a failed check at `site` yields.
    fn quint_site(&self, site: SiteId, fault: FaultKind) -> String {
        let kind = self.sites.iter().find(|s| s.id == site).map_or_else(|| format!("{fault:?}"), |s| format!("{:?}", s.kind));
        format!("{kind}@{}#s{}", self.owner, site.0)
    }
}

/// `val` lines binding `binds` to `src` (a tuple's components when there are several).
// @sace-calls quint_bind
pub(super) fn quint_destructure(cx: &mut QuintCx<'_>, binds: &[FirBind], src: &str) -> Vec<String> {
    match binds {
        [] => Vec::new(),
        [one] => vec![format!("val {} = {src}", cx.locals.quint_bind(cx.names, one))],
        many => many.iter().enumerate().map(|(i, b)| format!("val {} = {src}._{}", cx.locals.quint_bind(cx.names, b), i + 1)).collect(),
    }
}

/// `e` as a plain Quint term (`e` cannot fault; a call to a faulting function renders as the
/// `SalR` call itself).
// @sace-calls quint_spine
// @sace-calls quint_match
// @sace-calls quint_prim
// @sace-calls quint_default
// @sace-calls quint_loop_expr
// @sace-calls quint_quant
// @sace-calls quint_step_tuple
// @sace-calls quint_call
// @sace-calls quint_ctor
// @sace-calls quint_name
// @sace-calls quint_atom
// @sace-calls quint_field
// @sace-calls quint_logic
pub(super) fn quint_pure(cx: &mut QuintCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    Ok(match e {
        FirExpr::Lit(FirLit::Unit) => "()".to_string(),
        FirExpr::Lit(FirLit::Bool(b)) => b.to_string(),
        FirExpr::Lit(FirLit::Int(v, _)) => v.to_string(),
        FirExpr::Lit(FirLit::Dec(..)) => return Err(quint_unsupported("`Decimal` (no exact Quint model of Decimal128)")),
        FirExpr::Var(v) => cx.locals.quint_name(*v)?.to_string(),
        FirExpr::Default(t) => quint_default(cx.fir, cx.names, t)?,
        FirExpr::Let { .. } | FirExpr::Ret(_) => quint_spine(cx, e, false)?,
        FirExpr::Check { .. } => return Err(quint_unsupported("internal: a check in a fault-free context")),
        FirExpr::Ite { cond, then_e, else_e } => {
            let c = quint_pure(cx, cond)?;
            match (&**then_e, &**else_e) {
                (t, FirExpr::Lit(FirLit::Bool(false))) => format!("{} and {}", quint_logic(&c, "and"), quint_logic(&quint_pure(cx, t)?, "and")),
                (FirExpr::Lit(FirLit::Bool(true)), f) => format!("{} or {}", quint_logic(&c, "or"), quint_logic(&quint_pure(cx, f)?, "or")),
                _ => format!("if ({c}) {} else {}", quint_pure(cx, then_e)?, quint_pure(cx, else_e)?),
            }
        }
        FirExpr::Match { scrutinee, arms } => quint_match(cx, scrutinee, arms, false)?,
        FirExpr::Call { .. } | FirExpr::Requires { .. } => quint_call(cx, e)?,
        FirExpr::Ctor { .. } => quint_ctor(cx, e)?,
        FirExpr::Field { base, field } => format!("{}.{}", quint_atom(&quint_pure(cx, base)?), cx.names.quint_field(field)),
        FirExpr::With { base, field, value } => format!("{{ ...{}, {}: {} }}", quint_atom(&quint_pure(cx, base)?), cx.names.quint_field(field), quint_pure(cx, value)?),
        FirExpr::Tuple(xs) | FirExpr::Array(xs) => {
            let parts: Result<Vec<_>, _> = xs.iter().map(|x| quint_pure(cx, x)).collect();
            let parts = parts?;
            match (e, parts.as_slice()) {
                (FirExpr::Array(_), _) => format!("[{}]", parts.join(", ")),
                (_, [one]) => one.clone(),
                _ => format!("({})", parts.join(", ")),
            }
        }
        FirExpr::Prim { op: op @ (FirPrim::LoopNext | FirPrim::LoopBreak | FirPrim::LoopReturn), args } => quint_step_tuple(cx, *op, args)?,
        FirExpr::Prim { op, args } => {
            let rendered: Result<Vec<_>, _> = args.iter().map(|x| quint_pure(cx, x)).collect();
            quint_prim(&mut cx.uses, &cx.guards, *op, args, &rendered?)?
        }
        FirExpr::ForRange { .. } => quint_loop_expr(cx, e, false)?,
        FirExpr::Forall { .. } | FirExpr::Exists { .. } => quint_quant(cx, e, false)?,
        FirExpr::While { .. } => return Err(quint_unsupported("`while` loops (unbounded; use a `for` range)")),
    })
}

/// A loop-step constructor at the tail of an exiting loop body, as the loop's
/// `(status, state, result)` accumulator: `0` next, `1` break, `2` return.
// @sace-calls quint_pure
fn quint_step_tuple(cx: &mut QuintCx<'_>, op: FirPrim, args: &[FirExpr]) -> Result<String, EmitError> {
    let Some(Some(frame)) = cx.frames.last().cloned() else { return Err(quint_unsupported("a loop step outside an exiting loop body")) };
    let [arg] = args else { return Err(quint_unsupported("malformed loop step")) };
    if op == FirPrim::LoopReturn {
        let value = if let FirExpr::Ret(x) = arg { quint_pure(cx, x)? } else { quint_pure(cx, arg)? };
        return Ok(format!("(2, {frame}._2, {value})"));
    }
    let status = i32::from(op != FirPrim::LoopNext);
    Ok(format!("({status}, {}, {frame}._3)", quint_pure(cx, arg)?))
}

/// A call (structural equality for mono's `__sal_eq_<T>` helpers) or `requires` clause.
// @sace-calls quint_def
// @sace-calls quint_atom
fn quint_call(cx: &mut QuintCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    let (head, args) = match e {
        FirExpr::Call { callee, args } if callee.starts_with("__sal_eq_") && args.len() == 2 => {
            let (a, b) = (quint_pure(cx, &args[0])?, quint_pure(cx, &args[1])?);
            return Ok(format!("{} == {}", quint_atom(&a), quint_atom(&b)));
        }
        FirExpr::Call { callee, args } => (cx.names.quint_def(callee, None)?.to_string(), args),
        FirExpr::Requires { callee, clause, args } => (cx.names.quint_def(callee, Some(("requires", *clause)))?.to_string(), args),
        _ => return Err(quint_unsupported("internal: not a call")),
    };
    let parts: Result<Vec<_>, _> = args.iter().map(|x| quint_pure(cx, x)).collect();
    let parts = parts?;
    Ok(if parts.is_empty() { head } else { format!("{head}({})", parts.join(", ")) })
}

/// A record literal or a choice constructor (its fields as one record payload).
// @sace-calls quint_field
// @sace-calls quint_pure
fn quint_ctor(cx: &mut QuintCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    let FirExpr::Ctor { ty, variant, fields } = e else { return Err(quint_unsupported("internal: not a constructor")) };
    let mut parts = Vec::new();
    for (f, x) in fields {
        parts.push(format!("{}: {}", cx.names.quint_field(f), quint_pure(cx, x)?));
    }
    let record = format!("{{ {} }}", parts.join(", "));
    match (ty, variant) {
        (FirType::Choice(n), Some((v, _))) => {
            let ctor = cx.names.quint_ctor(Some(n), v)?;
            Ok(if fields.is_empty() { ctor.to_string() } else { format!("{ctor}({record})") })
        }
        (_, None) if !fields.is_empty() => Ok(record),
        _ => Err(quint_unsupported("internal: malformed constructor")),
    }
}

/// A spine of `let`s, checks and `return`s ending in a value (a `SalR` when `monadic`).
// @sace-calls quint_destructure
// @sace-calls quint_loop_let
// @sace-calls quint_tail_steps
// @sace-calls quint_monadic
// @sace-calls quint_pure
// @sace-calls quint_bind_fault
// @sace-calls quint_site
// @sace-calls quint_fresh
// @sace-calls quint_temp
// @sace-calls quint_mentions
// @sace-calls quint_can_fault
// @sace-calls quint_const_true
// @sace-calls quint_strip_ret
// @sace-calls quint_negate
fn quint_spine(cx: &mut QuintCx<'_>, e: &FirExpr, monadic: bool) -> Result<String, EmitError> {
    let mut lines = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            FirExpr::Ret(x) => cur = x,
            FirExpr::Let { binds, value, body } if matches!(&**value, FirExpr::ForRange { body: lb, .. } if quint_tail_steps(lb)) => {
                return Ok(quint_block(&lines, &quint_loop_let(cx, binds, value, body, monadic)?));
            }
            FirExpr::Let { binds, value, body } if matches!((binds.as_slice(), quint_strip_ret(body)), ([b], FirExpr::Var(v)) if b.var == *v) => {
                let tail = if monadic { quint_monadic(cx, value)? } else { quint_pure(cx, value)? };
                return Ok(quint_block(&lines, &tail));
            }
            FirExpr::Let { binds, value, body } if monadic && cx.faulty.quint_can_fault(value) => {
                let m = quint_monadic(cx, value)?;
                let t = cx.locals.quint_temp("T");
                let inner = quint_destructure(cx, binds, &t);
                let rest = quint_spine(cx, body, true)?;
                return Ok(quint_block(&lines, &quint_bind_fault(&m, &t, &quint_block(&inner, &rest))));
            }
            FirExpr::Let { binds, value, body } => {
                // A dead binding of a pure value (a `match` break slot, ...) is dropped.
                if binds.iter().any(|b| quint_mentions(body, b.var)) {
                    let v = quint_pure(cx, value)?;
                    if binds.len() > 1 && !matches!(&**value, FirExpr::Var(_)) {
                        let t = cx.locals.quint_temp("T");
                        lines.push(format!("val {t} = {v}"));
                        lines.extend(quint_destructure(cx, binds, &t));
                    } else {
                        lines.extend(quint_destructure(cx, binds, &v));
                    }
                }
                cur = body;
            }
            FirExpr::Check { site, cond, fault, then } if monadic => {
                let msg = cx.quint_site(*site, *fault);
                if cx.faulty.quint_can_fault(cond) {
                    let m = quint_monadic(cx, cond)?;
                    let t = cx.locals.quint_temp("C");
                    let v = cx.quint_fresh(&t, Some(FirType::Bool));
                    let rest = quint_spine(cx, &FirExpr::Check { site: *site, cond: Box::new(FirExpr::Var(v)), fault: *fault, then: then.clone() }, true)?;
                    return Ok(quint_block(&lines, &quint_bind_fault(&m, &t, &rest)));
                }
                let c = if quint_const_true(cond) { None } else { Some(quint_pure(cx, cond)?) };
                cx.guards.push((**cond).clone());
                let rest = quint_spine(cx, then, true);
                cx.guards.pop();
                let rest = rest?;
                let tail = c.map_or_else(|| rest.clone(), |c| format!("if ({}) SalFault(\"{msg}\") else {rest}", quint_negate(&c)));
                return Ok(quint_block(&lines, &tail));
            }
            other => {
                let tail = if monadic { quint_monadic(cx, other)? } else { quint_pure(cx, other)? };
                return Ok(quint_block(&lines, &tail));
            }
        }
    }
}

/// `e` as a `SalR[T]` computation.
// @sace-calls quint_operands
// @sace-calls quint_rebuild
// @sace-calls quint_type_of
// @sace-calls quint_fresh
// @sace-calls quint_temp
// @sace-calls quint_can_fault
// @sace-calls quint_pure
pub(super) fn quint_monadic(cx: &mut QuintCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    cx.uses.insert(QuintHelper::Result);
    if !cx.faulty.quint_can_fault(e) {
        return Ok(format!("SalOk({})", quint_pure(cx, e)?));
    }
    match e {
        FirExpr::Let { .. } | FirExpr::Check { .. } | FirExpr::Ret(_) => return quint_spine(cx, e, true),
        FirExpr::ForRange { .. } => return quint_loop_expr(cx, e, true),
        FirExpr::Forall { .. } | FirExpr::Exists { .. } => return quint_quant(cx, e, true),
        FirExpr::While { .. } => return Err(quint_unsupported("`while` loops (unbounded; use a `for` range)")),
        _ => {}
    }
    let ops = quint_operands(e).unwrap_or_default();
    if ops.iter().any(|x| cx.faulty.quint_can_fault(x)) {
        let mut binds = Vec::new();
        let mut new = Vec::new();
        for x in ops {
            if cx.faulty.quint_can_fault(x) {
                let m = quint_monadic(cx, x)?;
                let t = cx.locals.quint_temp("T");
                let ty = quint_type_of(cx, x);
                new.push(FirExpr::Var(cx.quint_fresh(&t, ty)));
                binds.push((t, m));
            } else {
                new.push(x.clone());
            }
        }
        let mut out = quint_monadic(cx, &quint_rebuild(e, new))?;
        for (t, m) in binds.into_iter().rev() {
            out = quint_bind_fault(&m, &t, &out);
        }
        return Ok(out);
    }
    match e {
        FirExpr::Ite { cond, then_e, else_e } => {
            let c = quint_pure(cx, cond)?;
            let (t, f) = (quint_monadic(cx, then_e)?, quint_monadic(cx, else_e)?);
            Ok(format!("if ({c}) {t} else {f}"))
        }
        FirExpr::Match { scrutinee, arms } => quint_match(cx, scrutinee, arms, true),
        FirExpr::Call { .. } | FirExpr::Requires { .. } => quint_pure(cx, e),
        _ => Err(quint_unsupported("internal: an unexpected faulting node")),
    }
}

/// The `FIR` type of `e`, when it is evident.
// @sace-calls quint_var_type
pub(super) fn quint_type_of(cx: &QuintCx<'_>, e: &FirExpr) -> Option<FirType> {
    match e {
        FirExpr::Var(v) => cx.locals.quint_var_type(*v).cloned(),
        FirExpr::Lit(FirLit::Int(_, w)) => Some(FirType::Int(*w)),
        FirExpr::Lit(FirLit::Bool(_)) => Some(FirType::Bool),
        FirExpr::Default(t) | FirExpr::Ctor { ty: t, .. } => Some(t.clone()),
        FirExpr::Call { callee, .. } => cx.fir.function(callee).filter(|f| f.params.iter().all(|p| !p.edit)).map(|f| f.ret.clone()),
        FirExpr::Field { base, field } => match quint_type_of(cx, base)? {
            FirType::Record(n) => cx.fir.records.get(&n)?.fields.iter().find(|(f, _)| f == field).map(|(_, t)| t.clone()),
            _ => None,
        },
        FirExpr::Let { body, .. } | FirExpr::Ret(body) => quint_type_of(cx, body),
        _ => None,
    }
}

/// A `match`: a Quint `match` over a choice, an `if` chain over integer / `Bool` patterns.
// @sace-calls quint_type_of
// @sace-calls quint_ctor
// @sace-calls quint_temp
// @sace-calls quint_bind
// @sace-calls quint_atom
// @sace-calls quint_block
// @sace-calls quint_field
// @sace-calls quint_indent
fn quint_match(cx: &mut QuintCx<'_>, scrutinee: &FirExpr, arms: &[FirArm], monadic: bool) -> Result<String, EmitError> {
    let s = quint_pure(cx, scrutinee)?;
    let lower = |cx: &mut QuintCx<'_>, body: &FirExpr| if monadic { quint_monadic(cx, body) } else { quint_pure(cx, body) };
    if !arms.iter().any(|a| matches!(a.pattern, FirPattern::Variant { .. })) {
        let (mut lines, mut name) = (Vec::new(), s.clone());
        if !matches!(scrutinee, FirExpr::Var(_)) {
            name = cx.locals.quint_temp("M");
            lines.push(format!("val {name} = {s}"));
        }
        // `UInt128` patterns above `i128::MAX` are stored as their two's-complement bits.
        let wide = quint_type_of(cx, scrutinee) == Some(FirType::Int(IntWidth::UInt128));
        let mut out: Option<String> = None;
        for arm in arms.iter().rev() {
            let body = lower(cx, &arm.body)?;
            out = Some(match (&arm.pattern, out) {
                (FirPattern::Int(n), Some(rest)) if wide => format!("if ({name} == {}) {body} else {rest}", n.cast_unsigned()),
                (FirPattern::Int(n), Some(rest)) => format!("if ({name} == {n}) {body} else {rest}"),
                (FirPattern::Bool(true), Some(rest)) => format!("if ({name}) {body} else {rest}"),
                (FirPattern::Bool(false), Some(rest)) => format!("if (not({name})) {body} else {rest}"),
                _ => body,
            });
        }
        return Ok(quint_block(&lines, &out.ok_or_else(|| quint_unsupported("a `match` without arms"))?));
    }
    let choice = match quint_type_of(cx, scrutinee) {
        Some(FirType::Choice(n)) => Some(n),
        _ => None,
    };
    let mut out = Vec::new();
    for arm in arms {
        let (pattern, lines) = match &arm.pattern {
            FirPattern::Variant { name, binds, .. } => {
                let ctor = cx.names.quint_ctor(choice.as_deref(), name)?.to_string();
                let owner = choice.clone().or_else(|| cx.fir.choices.values().find(|c| c.variants.iter().any(|v| &v.name == name)).map(|c| c.name.clone()));
                let has_fields = owner.and_then(|c| cx.fir.choices.get(&c)?.variants.iter().find(|v| &v.name == name).map(|v| !v.fields.is_empty())).unwrap_or(!binds.is_empty());
                if binds.is_empty() {
                    (if has_fields { format!("{ctor}(_)") } else { ctor }, Vec::new())
                } else {
                    let p = cx.locals.quint_temp("P");
                    let lines = binds.iter().map(|(f, b)| format!("val {} = {p}.{}", cx.locals.quint_bind(cx.names, b), cx.names.quint_field(f))).collect();
                    (format!("{ctor}({p})"), lines)
                }
            }
            FirPattern::Wildcard => ("_".to_string(), Vec::new()),
            FirPattern::Int(_) | FirPattern::Bool(_) => return Err(quint_unsupported("a `match` mixing variant and literal patterns")),
        };
        let body = lower(cx, &arm.body)?;
        out.push(format!("  | {pattern} => {}", quint_indent(&quint_block(&lines, &body), 2)));
    }
    Ok(format!("match {} {{\n{}\n}}", quint_atom(&s), out.join("\n")))
}
