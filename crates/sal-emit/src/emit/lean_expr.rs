//! `FIR` expressions as Lean 4 terms for `sal emit lean`. A pure subexpression is a plain term;
//! everything else is an `Except SalRt.SalFault T` computation sequenced with `SalRt.bind`
//! (never `do` / `pure`): a `Check` is `if ok then .. else .error .fault`, a call is the callee's
//! own computation, and a `for` loop is the structural `SalRt.forRange` fold.

#![forbid(unsafe_code)]

use super::lean_names::{LeanFir, LeanVars, lean_bind_local, lean_ident, lean_ref, lean_temp, lean_var_name};
use super::lean_ops::{lean_literal_match, lean_prim, lean_type_of};
use super::lean_types::{int_lean, int_tag, lean_ctor, lean_default, lean_pattern, lean_type};
use super::{EmitError, lean_unsupported};
use sal_mir::fir::{FaultKind, FirArm, FirBind, FirExpr, FirLit, FirModule, FirPattern, FirType};
use std::collections::BTreeSet;

/// The result monad of extracted code.
pub(super) const LEAN_M: &str = "Except SalRt.SalFault";

/// Per-function emission state.
pub(super) struct LeanExprCx<'a> {
    pub(super) fir: &'a LeanFir<'a>,
    pub(super) vars: LeanVars,
}

/// `true` for the structural-equality helpers mono synthesizes (`__sal_eq_<T>`): Lean's derived
/// `DecidableEq` is exactly structural equality, so they are emitted as `decide (a = b)` (always
/// `_root_.Decidable.decide`: a user function `decide` must not capture it).
pub(super) fn lean_is_eq_helper(callee: &str) -> bool {
    callee.starts_with("__sal_eq_")
}

/// The direct subexpressions of `e`.
pub(super) fn lean_children(e: &FirExpr) -> Vec<&FirExpr> {
    match e {
        FirExpr::Call { args, .. } | FirExpr::Requires { args, .. } | FirExpr::Tuple(args) | FirExpr::Array(args) => args.iter().collect(),
        FirExpr::Prim { args, .. } => args.iter().collect(),
        FirExpr::Let { value, body, .. } => vec![value, body],
        FirExpr::Ite { cond, then_e, else_e } => vec![cond, then_e, else_e],
        FirExpr::Match { scrutinee, arms } => std::iter::once(&**scrutinee).chain(arms.iter().map(|a| &a.body)).collect(),
        FirExpr::Ctor { fields, .. } => fields.iter().map(|(_, x)| x).collect(),
        FirExpr::Field { base, .. } | FirExpr::Ret(base) => vec![base],
        FirExpr::With { base, value, .. } => vec![base, value],
        FirExpr::Check { cond, then, .. } => vec![cond, then],
        FirExpr::Forall { lo, hi, body, .. } | FirExpr::Exists { lo, hi, body, .. } => vec![lo, hi, body],
        FirExpr::While { cond, invariants, decreases, body, init, .. } => [&**cond, &**body].into_iter().chain(init).chain(invariants).chain(decreases.as_deref()).collect(),
        FirExpr::ForRange { start, end, init, body, invariants, .. } => [&**start, &**end, &**body].into_iter().chain(init.iter()).chain(invariants).collect(),
        FirExpr::Lit(_) | FirExpr::Var(_) | FirExpr::Default(_) => Vec::new(),
    }
}

/// Every user function `e` calls, and the functions whose `requires` clauses it checks.
pub(super) fn lean_callees(e: &FirExpr, out: &mut BTreeSet<String>) {
    if let FirExpr::Call { callee, .. } | FirExpr::Requires { callee, .. } = e
        && !lean_is_eq_helper(callee)
    {
        out.insert(callee.clone());
    }
    lean_children(e).into_iter().for_each(|x| lean_callees(x, out));
}

/// `true` when `e` can raise a fault by itself (a check, a `requires` call, a loop).
pub(super) fn lean_has_checks(e: &FirExpr) -> bool {
    matches!(e, FirExpr::Check { .. } | FirExpr::Requires { .. } | FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } | FirExpr::ForRange { .. })
        || lean_children(e).into_iter().any(lean_has_checks)
}

/// The literal a call to a constant helper returns: a function with no parameters, no
/// `requires` and a literal body (`pageSize()`). Such calls are emitted as the literal, so a
/// proof never sequences a constant through `SalRt.bind` into a checked operation (which
/// overflows the kernel's recursion depth).
pub(super) fn lean_const_call<'f>(fir: &'f FirModule, e: &FirExpr) -> Option<&'f FirLit> {
    let FirExpr::Call { callee, args } = e else { return None };
    let f = fir.function(callee).filter(|f| args.is_empty() && f.params.is_empty() && f.requires.is_empty())?;
    let mut body = &f.body;
    while let FirExpr::Ret(x) = body {
        body = x;
    }
    if let FirExpr::Lit(l) = body { Some(l) } else { None }
}

// @sace-calls lean_const_call
/// `true` when `e` is a plain Lean term (no fault, no call other than structural equality and
/// constant helpers).
fn lean_is_pure(fir: &FirModule, e: &FirExpr) -> bool {
    if lean_loop::step_tag(e).is_some() {
        return false;
    }
    match e {
        FirExpr::Call { callee, .. } if !lean_is_eq_helper(callee) => lean_const_call(fir, e).is_some(),
        FirExpr::Requires { .. } | FirExpr::Check { .. } | FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } | FirExpr::ForRange { .. } => false,
        _ => lean_children(e).into_iter().all(|x| lean_is_pure(fir, x)),
    }
}

/// Length of the leading balanced `( .. )` group of `s`.
fn lean_balanced_prefix(s: &str) -> usize {
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
    }
    s.len() + 1
}

/// `s` usable as an application argument: parenthesized unless it is one token or already
/// bracketed as a whole. A prefix-operator term (`-x`, `!b`, `~~~x`) is always parenthesized:
/// `f -x` parses as the subtraction `f - x`.
#[must_use]
pub(super) fn lean_arg(s: &str) -> String {
    let bracketed = s.starts_with('(') && s.ends_with(')') && lean_balanced_prefix(s) == s.len();
    let prefix_op = s.starts_with(['-', '!', '~', '¬']);
    if !prefix_op && (bracketed || !s.contains([' ', '\n'])) { s.to_string() } else { format!("({s})") }
}

/// `s` with every continuation line indented by `n` more spaces.
#[must_use]
pub(super) fn lean_indent(s: &str, n: usize) -> String {
    s.replace('\n', &format!("\n{}", " ".repeat(n)))
}

/// A multi-line computation in a nested position, parenthesized.
fn lean_wrap(s: &str) -> String {
    if s.contains('\n') { format!("({})", lean_indent(s, 1)) } else { s.to_string() }
}

/// The `SalRt.SalFault` constructor of a fault kind.
const fn lean_fault(f: FaultKind) -> &'static str {
    match f {
        FaultKind::Overflow => "SalRt.SalFault.overflow",
        FaultKind::DivZero => "SalRt.SalFault.divZero",
        FaultKind::Cast => "SalRt.SalFault.cast",
        FaultKind::Bounds => "SalRt.SalFault.bounds",
        FaultKind::Contract => "SalRt.SalFault.contract",
        FaultKind::Assert => "SalRt.SalFault.assert",
    }
}

/// A pure operand as an application argument.
fn lean_expr_arg(cx: &mut LeanExprCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    Ok(lean_arg(&lean_pure(cx, e)?))
}

fn lean_args(cx: &mut LeanExprCx<'_>, xs: &[FirExpr]) -> Result<Vec<String>, EmitError> {
    xs.iter().map(|x| lean_expr_arg(cx, x)).collect()
}

/// Binds `binds` and renders the binding pattern (`_`, `v`, or `(a, b)`).
// @sace-calls lean_bind_local
fn lean_bind_pattern(cx: &mut LeanExprCx<'_>, binds: &[FirBind]) -> String {
    let names: Vec<String> = binds.iter().map(|b| lean_bind_local(&mut cx.vars, b)).collect();
    match names.as_slice() {
        [] => "_".to_string(),
        [one] => one.clone(),
        many => format!("({})", many.join(", ")),
    }
}

/// The Lean type of the value bound by `binds`.
// @sace-calls lean_type
fn lean_binds_type(fir: &LeanFir<'_>, binds: &[FirBind]) -> Result<String, EmitError> {
    match binds {
        [one] => lean_type(fir, &one.ty),
        many => lean_type(fir, &FirType::Tuple(many.iter().map(|b| b.ty.clone()).collect())),
    }
}

/// An array literal of rendered pure elements: `Array.replicate n v` when all `n >= 2` render
/// identically (a `[v; N]` repeat, which MIR expands to `N` copies: a `#[v, v, ...]` of 256
/// or more elements exceeds Lean's maximum recursion depth), else `#[a, b, ...]`.
fn lean_array_lit(xs: &[String]) -> String {
    match xs.split_first() {
        Some((v, rest)) if !rest.is_empty() && rest.iter().all(|x| x == v) => format!("(Array.replicate {} {v})", xs.len()),
        _ => format!("#[{}]", xs.join(", ")),
    }
}

/// `e` as a pure Lean term.
// @sace-calls int_lean
// @sace-calls lean_args
// @sace-calls lean_array_lit
// @sace-calls lean_bind_pattern
// @sace-calls lean_binds_type
// @sace-calls lean_const_call
// @sace-calls lean_ctor
// @sace-calls lean_default
// @sace-calls lean_expr_arg
// @sace-calls lean_ident
// @sace-calls lean_is_eq_helper
// @sace-calls lean_match
// @sace-calls lean_prim
// @sace-calls lean_unsupported
// @sace-calls lean_var_name
pub(super) fn lean_pure(cx: &mut LeanExprCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    match e {
        FirExpr::Lit(FirLit::Unit) => Ok("()".to_string()),
        FirExpr::Lit(FirLit::Bool(b)) => Ok(b.to_string()),
        FirExpr::Lit(FirLit::Int(v, w)) => Ok(format!("({v} : {})", int_lean(*w))),
        FirExpr::Var(v) => Ok(lean_var_name(&cx.vars, *v)),
        FirExpr::Default(t) => lean_default(cx.fir, t),
        FirExpr::Ret(x) => lean_pure(cx, x),
        FirExpr::Let { binds, value, body } => {
            if binds.is_empty() {
                return lean_pure(cx, body);
            }
            let value = lean_pure(cx, value)?;
            let ty = lean_binds_type(cx.fir, binds)?;
            let pat = lean_bind_pattern(cx, binds);
            let head = if binds.len() == 1 { format!("{pat} : {ty}") } else { pat };
            Ok(format!("let {head} := {value}; {}", lean_pure(cx, body)?))
        }
        FirExpr::Ite { cond, then_e, else_e } => Ok(format!(
            "if {} then {} else {}",
            lean_pure(cx, cond)?,
            lean_expr_arg(cx, then_e)?,
            lean_expr_arg(cx, else_e)?
        )),
        FirExpr::Match { scrutinee, arms } => lean_match(cx, scrutinee, arms, false),
        FirExpr::Call { .. } if let Some(lit) = lean_const_call(cx.fir, e) => lean_pure(cx, &FirExpr::Lit(*lit)),
        FirExpr::Call { callee, args } if lean_is_eq_helper(callee) => match lean_args(cx, args)?.as_slice() {
            [a, b] => Ok(format!("_root_.Decidable.decide ({a} = {b})")),
            _ => Err(lean_unsupported(format!("`{callee}` with {} arguments", args.len()))),
        },
        FirExpr::Ctor { ty, variant, fields } => {
            let mut rendered = Vec::new();
            for (f, x) in fields {
                rendered.push((f.clone(), lean_expr_arg(cx, x)?));
            }
            lean_ctor(cx.fir, ty, variant.as_ref(), &rendered)
        }
        FirExpr::Field { base, field } => Ok(format!("{}.{}", lean_expr_arg(cx, base)?, lean_ident(field))),
        FirExpr::With { base, field, value } => {
            Ok(format!("{{ {} with {} := {} }}", lean_expr_arg(cx, base)?, lean_ident(field), lean_pure(cx, value)?))
        }
        FirExpr::Tuple(xs) if xs.is_empty() => Ok("()".to_string()),
        FirExpr::Tuple(xs) => Ok(format!("({})", lean_args(cx, xs)?.join(", "))),
        FirExpr::Array(xs) => Ok(lean_array_lit(&lean_args(cx, xs)?)),
        FirExpr::Prim { op, args } => {
            let xs = lean_args(cx, args)?;
            lean_prim(cx, *op, args, &xs)
        }
        FirExpr::Call { .. } | FirExpr::Requires { .. } | FirExpr::Check { .. } | FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } | FirExpr::ForRange { .. } => {
            Err(lean_unsupported("a faulting operation in a pure operand position"))
        }
    }
}

/// `e` as an `Except SalRt.SalFault _` computation (its value is the function's result).
// @sace-calls annotated_loop
// @sace-calls lean_quant
// @sace-calls lean_arg
// @sace-calls lean_args
// @sace-calls lean_condition
// @sace-calls lean_ref
// @sace-calls lean_fault
// @sace-calls lean_for_range
// @sace-calls lean_indent
// @sace-calls lean_is_pure
// @sace-calls lean_let
// @sace-calls lean_match
// @sace-calls lean_pure
// @sace-calls lean_unsupported
// @sace-calls lean_wrap
pub(super) fn lean_monadic(cx: &mut LeanExprCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    if let FirExpr::Prim { args, .. } = e && let Some(tag) = lean_loop::step_tag(e) {
        let [arg] = args.as_slice() else { return Err(lean_unsupported("malformed loop step")) };
        let value = lean_indent(&lean_monadic(cx, arg)?, 2);
        return Ok(format!("SalRt.bind ({value}) fun «$v» => .ok (SalRt.LoopStep.{tag} «$v»)"));
    }
    if lean_is_pure(cx.fir, e) {
        return Ok(format!(".ok {}", lean_arg(&lean_pure(cx, e)?)));
    }
    match e {
        FirExpr::Ret(x) => lean_monadic(cx, x),
        FirExpr::Let { binds, value, body } => lean_let(cx, binds, value, body),
        FirExpr::Ite { cond, then_e, else_e } => {
            let (pre, c) = lean_condition(cx, cond)?;
            let (t, f) = (lean_monadic(cx, then_e)?, lean_monadic(cx, else_e)?);
            Ok(format!("{pre}if {c} then\n  {}\nelse\n  {}", lean_indent(&lean_wrap(&t), 2), lean_indent(&lean_wrap(&f), 2)))
        }
        FirExpr::Check { cond, fault, then, .. } => {
            let (pre, c) = lean_condition(cx, cond)?;
            let t = lean_monadic(cx, then)?;
            Ok(format!("{pre}if {c} then\n  {}\nelse .error {}", lean_indent(&lean_wrap(&t), 2), lean_fault(*fault)))
        }
        FirExpr::Match { scrutinee, arms } => lean_match(cx, scrutinee, arms, true),
        FirExpr::Call { callee, args } => Ok([lean_ref(cx.fir, callee)].into_iter().chain(lean_args(cx, args)?).collect::<Vec<_>>().join(" ")),
        FirExpr::Requires { callee, clause, args } => {
            let head = format!("{}.requires_{clause}", lean_ref(cx.fir, callee));
            Ok([head].into_iter().chain(lean_args(cx, args)?).collect::<Vec<_>>().join(" "))
        }
        FirExpr::Forall { var, lo, hi, body } | FirExpr::Exists { var, lo, hi, body } =>
            lean_quant(cx, var, lo, hi, body, matches!(e, FirExpr::Forall { .. })),
        FirExpr::ForRange { var, start, end, state, init, body, invariants, .. } if invariants.is_empty()
            && !state.iter().any(|b| matches!(b.ty, FirType::Slice(_))) =>
            lean_for_range(cx, var, (start, end), state, init, body),
        FirExpr::While { .. } | FirExpr::ForRange { .. } => lean_loop::annotated_loop(cx, e, None),
        _ => Err(lean_unsupported("a faulting operand inside a constructor or operator")),
    }
}

/// A (non-pure) `Let`: `let v : T := e` for a pure value, `SalRt.bind (e : M T) fun v =>` otherwise.
fn lean_let(cx: &mut LeanExprCx<'_>, binds: &[FirBind], value: &FirExpr, body: &FirExpr) -> Result<String, EmitError> {
    if matches!(value, FirExpr::ForRange { .. } | FirExpr::While { .. }) && lean_loop::exiting(value) {
        return lean_loop::annotated_loop(cx, value, Some((binds, body)));
    }
    if lean_is_pure(cx.fir, value) {
        if binds.is_empty() {
            return lean_monadic(cx, body);
        }
        let v = lean_pure(cx, value)?;
        let ty = lean_binds_type(cx.fir, binds)?;
        let pat = lean_bind_pattern(cx, binds);
        let head = if binds.len() == 1 { format!("let {pat} : {ty} := {v}") } else { format!("let {pat} := {v}") };
        return Ok(format!("{head}\n{}", lean_monadic(cx, body)?));
    }
    let v = lean_monadic(cx, value)?;
    let value = if binds.is_empty() {
        lean_arg(&lean_wrap(&v))
    } else {
        format!("({} : {LEAN_M} {})", lean_indent(&v, 1), lean_binds_type(cx.fir, binds)?)
    };
    let pat = lean_bind_pattern(cx, binds);
    Ok(format!("SalRt.bind {value} fun {pat} =>\n{}", lean_monadic(cx, body)?))
}

/// A condition as `(prefix, term)`: a faulting condition (a `requires` call) is first bound.
// @sace-calls lean_indent
// @sace-calls lean_is_pure
// @sace-calls lean_monadic
// @sace-calls lean_pure
// @sace-calls lean_temp
fn lean_condition(cx: &mut LeanExprCx<'_>, cond: &FirExpr) -> Result<(String, String), EmitError> {
    if lean_is_pure(cx.fir, cond) {
        return Ok((String::new(), lean_pure(cx, cond)?));
    }
    let c = lean_monadic(cx, cond)?;
    let t = lean_temp(&mut cx.vars);
    Ok((format!("SalRt.bind ({} : {LEAN_M} Bool) fun {t} =>\n", lean_indent(&c, 1)), t))
}

/// A match: choices as a Lean `match` (every arm parenthesized), integers and booleans as an
/// `if` chain. `monadic` selects computation or pure-term arms.
// @sace-calls lean_arg
// @sace-calls lean_expr_arg
// @sace-calls lean_indent
// @sace-calls lean_literal_match
// @sace-calls lean_monadic
// @sace-calls lean_pattern
// @sace-calls lean_pure
// @sace-calls lean_type_of
// @sace-calls lean_wrap
fn lean_match(cx: &mut LeanExprCx<'_>, scrutinee: &FirExpr, arms: &[FirArm], monadic: bool) -> Result<String, EmitError> {
    let s = lean_expr_arg(cx, scrutinee)?;
    let ty = lean_type_of(cx, scrutinee);
    let mut rendered = Vec::new();
    for arm in arms {
        let pat = match &ty {
            Some(FirType::Choice(choice)) => lean_pattern(cx.fir, &mut cx.vars, choice, &arm.pattern)?,
            _ => String::new(),
        };
        let body = if monadic { lean_monadic(cx, &arm.body)? } else { lean_pure(cx, &arm.body)? };
        rendered.push((&arm.pattern, pat, body));
    }
    if !matches!(ty, Some(FirType::Choice(_))) {
        let arms: Vec<(&FirPattern, String)> = rendered.into_iter().map(|(p, _, b)| (p, b)).collect();
        return lean_literal_match(&s, ty.as_ref(), &arms, monadic);
    }
    let mut out = format!("match {s} with");
    for (_, pat, body) in rendered {
        out.push_str(&format!("\n| {pat} =>\n  {}", lean_indent(&lean_wrap(&lean_arg(&body)), 2)));
    }
    Ok(if monadic { out } else { format!("({out})") })
}

/// `for var in start..end` over `state`: `SalRt.forRange` with the trip count.
// @sace-calls int_lean
// @sace-calls int_tag
// @sace-calls lean_args
// @sace-calls lean_bind_local
// @sace-calls lean_bind_pattern
// @sace-calls lean_expr_arg
// @sace-calls lean_indent
// @sace-calls lean_monadic
// @sace-calls lean_temp
// @sace-calls lean_type
// @sace-calls lean_unsupported
fn lean_for_range(
    cx: &mut LeanExprCx<'_>,
    var: &FirBind,
    (start, end): (&FirExpr, &FirExpr),
    state: &[FirBind],
    init: &[FirExpr],
    body: &FirExpr,
) -> Result<String, EmitError> {
    let FirType::Int(w) = var.ty else { return Err(lean_unsupported("a non-integer loop variable")) };
    let (tag, ty) = (int_tag(w), int_lean(w));
    let (lo, hi) = (lean_expr_arg(cx, start)?, lean_expr_arg(cx, end)?);
    let init = match init {
        [] => "()".to_string(),
        [one] => lean_expr_arg(cx, one)?,
        many => format!("({})", lean_args(cx, many)?.join(", ")),
    };
    let (i, st) = (lean_temp(&mut cx.vars), lean_temp(&mut cx.vars));
    let v = lean_bind_local(&mut cx.vars, var);
    let of_int = if w.is_signed() { format!("{ty}.ofInt {i}") } else { format!("{ty}.ofNat {i}.toNat") };
    let mut head = format!("let {v} : {ty} := {of_int}\n");
    match state {
        [] => {}
        [one] => {
            let s = lean_bind_local(&mut cx.vars, one);
            head.push_str(&format!("let {s} : {} := {st}\n", lean_type(cx.fir, &one.ty)?));
        }
        many => {
            let pat = lean_bind_pattern(cx, many);
            head.push_str(&format!("let {pat} := {st}\n"));
        }
    }
    let body = lean_monadic(cx, body)?;
    Ok(format!(
        "SalRt.forRange (SalRt.tripCount (SalRt.val{tag} {lo}) (SalRt.val{tag} {hi})) (SalRt.val{tag} {lo}) {init}\n  (fun {i} {st} =>\n    {})",
        lean_indent(&format!("{head}{body}"), 4)
    ))
}

fn lean_quant(cx: &mut LeanExprCx<'_>, var: &FirBind, lo: &FirExpr, hi: &FirExpr, body: &FirExpr, all: bool) -> Result<String, EmitError> {
    let FirType::Int(w) = var.ty else { return Err(lean_unsupported("non-integer quantifier")) };
    let ty = int_lean(w);
    let bits = super::lean_types::int_bits(w);
    let (l, h) = (lean_expr_arg(cx, lo)?, lean_expr_arg(cx, hi)?);
    let v = lean_bind_local(&mut cx.vars, var);
    let p = lean_indent(&lean_monadic(cx, body)?, 4);
    let (val, cast, fit) = if w.is_signed() {
        (format!("{ty}.toInt"), format!("{ty}.ofInt"),
         format!("have := {ty}.le_toInt {l}; have := {ty}.toInt_lt {h}; apply {ty}.toInt_ofInt_of_le <;> omega"))
    } else {
        (format!("(fun «$a» : {ty} => («$a».toNat : Int))"), format!("(fun «$i» => {ty}.ofNat «$i».toNat)"),
         format!("have := {ty}.toNat_lt {h}; change ((«$i».toNat % 2^{bits} : Nat) : Int) = «$i»; rw [Nat.mod_eq_of_lt (show «$i».toNat < 2^{bits} by omega)]; omega"))
    };
    Ok(format!("«$SalProof».«$vc».quant {val} {cast} {l} {h}\n  (fun {v} =>\n    {p}) {all} (by intro; simp) (by intro «$i» «$a» «$b»; {fit})"))
}

#[path = "lean_loop.rs"]
pub(super) mod lean_loop;
