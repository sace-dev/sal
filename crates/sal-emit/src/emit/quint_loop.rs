//! `for` loops and bounded quantifiers as Quint folds for `sal emit quint`, plus the `FIR` tree
//! walks the extraction shares.
//!
//! `for i in lo..hi` over state `s` is `range(lo, hi).foldl(init, (acc, i) => body)`. A body
//! that can fault folds a `SalR` (a fault skips every later iteration). Loop `invariant`s are
//! `Contract` checks at every loop head, like the native backends' `for_head`: before each
//! iteration and once more at the exit test (`i = max(lo, hi)`, also for an empty range), so
//! such a loop folds over `lo..=max(lo, hi)` and that last step only checks. A body that ends in
//! `break` / `return` steps folds a `(status, state, result)` accumulator (status `0` running,
//! `1` broken out, `2` returned) and skips the iterations after an exit; the `let` around the
//! loop then returns `result` when the status is `2`. Quantifiers with a faulting predicate
//! evaluate it in ascending order and stop at the first fault or decisive result (the Lean
//! extraction's `bounded`); otherwise they are Quint's `forall` / `exists` over `lo.to(hi - 1)`.

use super::quint_expr::{QuintCx, quint_bind_fault, quint_block, quint_destructure, quint_indent, quint_monadic, quint_pure};
use super::quint_ops::quint_atom;
use super::quint_names::QuintNames;
use super::quint_types::{quint_default, quint_type};
use super::{EmitError, quint_unsupported};
use sal_mir::TrapCode;
use sal_mir::fir::{FirBind, FirCmp, FirExpr, FirFn, FirLit, FirPattern, FirPrim, FirType, FirVar};

fn quint_is_step(e: &FirExpr, ret_only: bool) -> bool {
    matches!(e, FirExpr::Prim { op: FirPrim::LoopReturn, .. }) || (!ret_only && matches!(e, FirExpr::Prim { op: FirPrim::LoopNext | FirPrim::LoopBreak, .. }))
}

/// `true` when a tail of loop body `e` is a loop step (`next` / `break` / `return`).
pub(super) fn quint_tail_steps(e: &FirExpr) -> bool {
    quint_tails(e, false)
}

/// `true` when some tail of `e` is a loop step (only `return` when `ret_only`), counting a
/// `return` that escapes a nested loop bound by a spine `let`.
// @sace-calls quint_is_step
fn quint_tails(e: &FirExpr, ret_only: bool) -> bool {
    match e {
        _ if quint_is_step(e, ret_only) => true,
        FirExpr::Let { value, body, .. } => {
            let nested = ret_only && matches!(&**value, FirExpr::ForRange { body: lb, .. } if quint_tails(lb, true));
            nested || quint_tails(body, ret_only)
        }
        FirExpr::Check { then: x, .. } | FirExpr::Ret(x) => quint_tails(x, ret_only),
        FirExpr::Ite { then_e, else_e, .. } => quint_tails(then_e, ret_only) || quint_tails(else_e, ret_only),
        FirExpr::Match { arms, .. } => arms.iter().any(|a| quint_tails(&a.body, ret_only)),
        _ => false,
    }
}

/// A `for` loop as a fold: `(fold, exits, faulty)` where the fold yields the final state
/// (`exits`: the `(status, state, result)` accumulator), as a `SalR` when `faulty`.
// @sace-calls quint_tail_steps
// @sace-calls quint_default
// @sace-calls quint_destructure
// @sace-calls quint_bind
// @sace-calls quint_temp
// @sace-calls quint_can_fault
// @sace-calls quint_indent
// @sace-calls quint_head_checks
fn quint_fold(cx: &mut QuintCx<'_>, e: &FirExpr) -> Result<(String, bool, bool), EmitError> {
    let FirExpr::ForRange { var, start, end, state, init, body, invariants, clause_sites } = e else { return Err(quint_unsupported("internal: not a `for` loop")) };
    if [&**start, &**end].into_iter().chain(init).any(|x| cx.faulty.quint_can_fault(x)) {
        return Err(quint_unsupported("a `for` loop whose bounds or initial state can fault"));
    }
    let checked = quint_head_checks(var, end, state, invariants, clause_sites, body)?;
    let body = checked.as_ref().unwrap_or(&**body);
    let (exits, faulty) = (quint_tail_steps(body), cx.faulty.quint_can_fault(body));
    let (lo, hi) = (quint_pure(cx, start)?, quint_pure(cx, end)?);
    // With head checks the fold also visits the exit test `i = max(lo, hi)`.
    let hi = if checked.is_some() { format!("if ({0} > {1}) {0} + 1 else {1} + 1", quint_atom(&hi), quint_atom(&lo)) } else { hi };
    let inits: Result<Vec<_>, _> = init.iter().map(|x| quint_pure(cx, x)).collect();
    let inits = inits?;
    let seed = match inits.as_slice() {
        [] => "()".to_string(),
        [one] => one.clone(),
        many => format!("({})", many.join(", ")),
    };
    let acc = cx.locals.quint_temp("Acc");
    let i = cx.locals.quint_bind(cx.names, var);
    let frame = if faulty { cx.locals.quint_temp("St") } else { acc.clone() };
    let lines = quint_destructure(cx, state, &if exits { format!("{frame}._2") } else { frame.clone() });
    cx.frames.push(exits.then(|| frame.clone()));
    let step = if faulty { quint_monadic(cx, body) } else { quint_pure(cx, body) };
    cx.frames.pop();
    let mut step = quint_block(&lines, &step?);
    if exits {
        step = format!("if ({frame}._1 != 0) {acc} else {step}");
    }
    if faulty {
        step = format!("match {acc} {{\n  | SalOk({frame}) => {}\n  | SalFault(_) => {acc}\n}}", quint_indent(&step, 2));
    }
    let seed = if exits { format!("(0, {seed}, {})", quint_default(cx.fir, cx.names, &cx.ret)?) } else { seed };
    let seed = if faulty { format!("SalOk({seed})") } else { seed };
    let fold = format!("range({lo}, {hi}).foldl({seed}, ({acc}, {i}) =>\n  {})", quint_indent(&step, 2));
    Ok((fold, exits, faulty))
}

/// A loop body with clause checks at its head: each `(invariant, site)` of a `for` loop is a
/// `Contract` check on the current state, then the body runs only while `var < end` (the exit
/// test keeps the state). `None` without clauses (the synthetic `true` of an unannotated
/// exiting loop has no site).
fn quint_head_checks(var: &FirBind, end: &FirExpr, state: &[FirBind], invariants: &[FirExpr], sites: &[sal_mir::fir::SiteId], body: &FirExpr) -> Result<Option<FirExpr>, EmitError> {
    if sites.is_empty() {
        return Ok(None);
    }
    if sites.len() != invariants.len() {
        return Err(quint_unsupported("internal: loop clauses without obligation sites"));
    }
    let FirType::Int(w) = var.ty else { return Err(quint_unsupported("internal: a non-integer `for` variable")) };
    let keep = FirExpr::Tuple(state.iter().map(|b| FirExpr::Var(b.var)).collect());
    let keep = if quint_tail_steps(body) { FirExpr::Prim { op: FirPrim::LoopNext, args: vec![keep] } } else { keep };
    let done = FirExpr::Prim { op: FirPrim::Cmp(FirCmp::Ge, Some(w)), args: vec![FirExpr::Var(var.var), end.clone()] };
    let mut out = FirExpr::Ite { cond: Box::new(done), then_e: Box::new(keep), else_e: Box::new(body.clone()) };
    for (inv, site) in invariants.iter().zip(sites).rev() {
        out = FirExpr::Check { site: *site, cond: Box::new(inv.clone()), fault: TrapCode::Contract, then: Box::new(out) };
    }
    Ok(Some(out))
}

/// `v` returned from the function: through the enclosing exiting loop's accumulator, if any.
fn quint_return(cx: &QuintCx<'_>, v: &str, monadic: bool) -> Result<String, EmitError> {
    let value = match cx.frames.last() {
        None => v.to_string(),
        Some(Some(frame)) => format!("(2, {frame}._2, {v})"),
        Some(None) => return Err(quint_unsupported("an early `return` through a loop that cannot exit")),
    };
    Ok(if monadic { format!("SalOk({value})") } else { value })
}

/// `let binds = <exiting loop> in body`: returns the loop's result when it returned early.
// @sace-calls quint_fold
// @sace-calls quint_return
// @sace-calls quint_tails
// @sace-calls quint_temp
pub(super) fn quint_loop_let(cx: &mut QuintCx<'_>, binds: &[FirBind], value: &FirExpr, body: &FirExpr, monadic: bool) -> Result<String, EmitError> {
    let (fold, _, faulty) = quint_fold(cx, value)?;
    let l = cx.locals.quint_temp("Loop");
    let returns = matches!(value, FirExpr::ForRange { body: lb, .. } if quint_tails(lb, true));
    let lines = quint_destructure(cx, binds, &format!("{l}._2"));
    let rest = if monadic { quint_monadic(cx, body)? } else { quint_pure(cx, body)? };
    let mut cont = quint_block(&lines, &rest);
    if returns {
        cont = format!("if ({l}._1 == 2) {} else {cont}", quint_return(cx, &format!("{l}._3"), monadic)?);
    }
    Ok(if faulty { quint_bind_fault(&fold, &l, &cont) } else { quint_block(&[format!("val {l} = {fold}")], &cont) })
}

/// A `for` loop outside a spine `let`: its final state.
// @sace-calls quint_fold
// @sace-calls quint_temp
// @sace-calls quint_atom
// @sace-calls quint_tails
pub(super) fn quint_loop_expr(cx: &mut QuintCx<'_>, e: &FirExpr, monadic: bool) -> Result<String, EmitError> {
    if matches!(e, FirExpr::ForRange { body, .. } if quint_tails(body, true)) {
        return Err(quint_unsupported("an early `return` from a `for` loop outside a `let`"));
    }
    let (fold, exits, faulty) = quint_fold(cx, e)?;
    Ok(match (exits, faulty, monadic) {
        (false, true, _) | (false, false, false) => fold,
        (false, false, true) => format!("SalOk({fold})"),
        (true, false, false) => format!("{}._2", quint_atom(&fold)),
        (true, false, true) => format!("SalOk({}._2)", quint_atom(&fold)),
        (true, true, _) => {
            let l = cx.locals.quint_temp("Loop");
            quint_bind_fault(&fold, &l, &format!("SalOk({l}._2)"))
        }
    })
}

/// `forall` / `exists` over `lo..hi` (sequential and fault-aware when the predicate can fault).
// @sace-calls quint_bind
// @sace-calls quint_temp
// @sace-calls quint_can_fault
// @sace-calls quint_atom
// @sace-calls quint_indent
pub(super) fn quint_quant(cx: &mut QuintCx<'_>, e: &FirExpr, monadic: bool) -> Result<String, EmitError> {
    let (FirExpr::Forall { var, lo, hi, body } | FirExpr::Exists { var, lo, hi, body }) = e else {
        return Err(quint_unsupported("internal: not a quantifier"));
    };
    let all = matches!(e, FirExpr::Forall { .. });
    if cx.faulty.quint_can_fault(lo) || cx.faulty.quint_can_fault(hi) {
        return Err(quint_unsupported("a quantifier whose bounds can fault"));
    }
    let (from, until) = (quint_pure(cx, lo)?, quint_pure(cx, hi)?);
    let name = cx.locals.quint_bind(cx.names, var);
    if !cx.faulty.quint_can_fault(body) {
        let pred = quint_pure(cx, body)?;
        let kind = if all { "forall" } else { "exists" };
        let quant = format!("{}.to({} - 1).{kind}({name} => {})", quint_atom(&from), quint_atom(&until), quint_indent(&pred, 2));
        return Ok(if monadic { format!("SalOk({quant})") } else { quant });
    }
    let (acc, held) = (cx.locals.quint_temp("Q"), cx.locals.quint_temp("B"));
    let pred = quint_monadic(cx, body)?;
    let cont = if all { format!("if ({held}) {pred} else {acc}") } else { format!("if ({held}) {acc} else {pred}") };
    let step = format!("match {acc} {{\n  | SalOk({held}) => {}\n  | SalFault(_) => {acc}\n}}", quint_indent(&cont, 2));
    Ok(format!("range({from}, {until}).foldl(SalOk({all}), ({acc}, {name}) =>\n  {})", quint_indent(&step, 2)))
}

/// Fails closed on everything in `f` the extraction cannot model (`while` loops, `Decimal` and
/// `Slice` types, values and operations), before lowering drops any dead binding.
// @sace-calls quint_validate
pub(super) fn quint_validate_fn(names: &QuintNames, f: &FirFn) -> Result<(), EmitError> {
    for p in &f.params {
        quint_type(names, &p.bind.ty)?;
    }
    quint_type(names, &f.ret)?;
    for c in f.requires.iter().chain(&f.ensures) {
        c.params.iter().try_for_each(|b| quint_type(names, &b.ty).map(drop))?;
        quint_validate(names, &c.body)?;
    }
    quint_validate(names, &f.body)
}

// @sace-calls quint_type
fn quint_validate(names: &QuintNames, e: &FirExpr) -> Result<(), EmitError> {
    let mut binds: Vec<&FirBind> = Vec::new();
    match e {
        FirExpr::While { .. } => return Err(quint_unsupported("`while` loops (unbounded; use a `for` range)")),
        FirExpr::Lit(FirLit::Dec(..)) => return Err(quint_unsupported("`Decimal` (no exact Quint model of Decimal128)")),
        FirExpr::Prim { op: FirPrim::DecAdd | FirPrim::DecSub | FirPrim::DecMul | FirPrim::DecNeg | FirPrim::DecFromInt(_) | FirPrim::DecCmp(_), .. }
        | FirExpr::Prim { op: FirPrim::DecAddOk | FirPrim::DecSubOk | FirPrim::DecMulOk, .. } => {
            return Err(quint_unsupported("`Decimal` (no exact Quint model of Decimal128)"));
        }
        FirExpr::Prim { op: FirPrim::AsSlice | FirPrim::SliceLen | FirPrim::SliceIndexOk | FirPrim::SliceGet | FirPrim::SliceSet | FirPrim::SubSliceOk | FirPrim::SubSlice, .. } => {
            return Err(quint_unsupported("`Slice` views (borrowed, runtime-length)"));
        }
        FirExpr::Default(t) | FirExpr::Ctor { ty: t, .. } => drop(quint_type(names, t)?),
        FirExpr::Let { binds: bs, .. } => binds.extend(bs),
        FirExpr::ForRange { var, state, .. } => binds.extend(std::iter::once(var).chain(state)),
        FirExpr::Forall { var, .. } | FirExpr::Exists { var, .. } => binds.push(var),
        FirExpr::Match { arms, .. } => {
            for a in arms {
                if let FirPattern::Variant { binds: bs, .. } = &a.pattern {
                    binds.extend(bs.iter().map(|(_, b)| b));
                }
            }
        }
        _ => {}
    }
    binds.iter().try_for_each(|b| quint_type(names, &b.ty).map(drop))?;
    let mut res = Ok(());
    e.for_each_child(&mut |c| {
        if res.is_ok() {
            res = quint_validate(names, c);
        }
    });
    res
}

/// `true` when `v` occurs in `e`.
pub(super) fn quint_mentions(e: &FirExpr, v: FirVar) -> bool {
    let mut any = matches!(e, FirExpr::Var(x) if *x == v);
    e.for_each_child(&mut |c| any = any || quint_mentions(c, v));
    any
}

pub(super) fn quint_strip_ret(e: &FirExpr) -> &FirExpr {
    if let FirExpr::Ret(x) = e { quint_strip_ret(x) } else { e }
}

/// The operands evaluated before node `e` itself (a branch condition, a match scrutinee,
/// call arguments, fields, elements); `None` for every other node.
pub(super) fn quint_operands(e: &FirExpr) -> Option<Vec<&FirExpr>> {
    Some(match e {
        FirExpr::Ite { cond, .. } => vec![&**cond],
        FirExpr::Match { scrutinee, .. } => vec![&**scrutinee],
        FirExpr::Call { args, .. } | FirExpr::Requires { args, .. } | FirExpr::Tuple(args) | FirExpr::Array(args) | FirExpr::Prim { args, .. } => args.iter().collect(),
        FirExpr::Ctor { fields, .. } => fields.iter().map(|(_, x)| x).collect(),
        FirExpr::Field { base, .. } => vec![&**base],
        FirExpr::With { base, value, .. } => vec![&**base, &**value],
        _ => return None,
    })
}

/// `e` with its operands (see [`quint_operands`]) replaced, in order, by `new`.
pub(super) fn quint_rebuild(e: &FirExpr, new: Vec<FirExpr>) -> FirExpr {
    let mut it = new.into_iter();
    let mut next = || Box::new(it.next().unwrap_or(FirExpr::Lit(FirLit::Unit)));
    match e {
        FirExpr::Ite { then_e, else_e, .. } => FirExpr::Ite { cond: next(), then_e: then_e.clone(), else_e: else_e.clone() },
        FirExpr::Match { arms, .. } => FirExpr::Match { scrutinee: next(), arms: arms.clone() },
        FirExpr::Call { callee, args } => FirExpr::Call { callee: callee.clone(), args: args.iter().map(|_| *next()).collect() },
        FirExpr::Requires { callee, clause, args } => FirExpr::Requires { callee: callee.clone(), clause: *clause, args: args.iter().map(|_| *next()).collect() },
        FirExpr::Tuple(xs) => FirExpr::Tuple(xs.iter().map(|_| *next()).collect()),
        FirExpr::Array(xs) => FirExpr::Array(xs.iter().map(|_| *next()).collect()),
        FirExpr::Prim { op, args } => FirExpr::Prim { op: *op, args: args.iter().map(|_| *next()).collect() },
        FirExpr::Ctor { ty, variant, fields } => FirExpr::Ctor { ty: ty.clone(), variant: variant.clone(), fields: fields.iter().map(|(f, _)| (f.clone(), *next())).collect() },
        FirExpr::Field { field, .. } => FirExpr::Field { base: next(), field: field.clone() },
        FirExpr::With { field, .. } => FirExpr::With { base: next(), field: field.clone(), value: next() },
        other => other.clone(),
    }
}
