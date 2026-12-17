//! The state-machine harness of `sal emit quint`. A module with `init() returns S`,
//! `step(s: S[, a: A]) returns S` and `inv(s: S) returns Bool` also gets a main Quint module
//! that imports the extracted one as `S`:
//!
//! * `var state` (the SAL state) and `var fault` (`""` until a SAL check fails, then the
//!   failed obligation site, sticky);
//! * `action init` runs `init()`; `action step` picks an action `a` of type `A`
//!   nondeterministically from `salActions` (every `Bool`, unit and variant, and the integers
//!   of `QuintEmitOptions::int_domain` each width admits) and runs `step(state, a)`; each
//!   call checks its function's `requires` clauses before and its `ensures` clauses after;
//! * `val inv` holds while no check failed and `inv(state)` is `true`.
//!
//! The harness is ready for `quint run <file>.qnt --invariant=inv` and
//! `quint verify <file>.qnt --invariant=inv`. When all three functions exist but their
//! signatures do not fit, emission fails closed instead of silently dropping the harness.

use super::quint_names::QuintNames;
use super::quint_types::{quint_default, quint_domain, quint_type};
use super::{EmitError, QuintEmitOptions, QuintFaulty, QuintHelper, quint_unsupported};
use sal_mir::fir::{FirFn, FirModule, FirType};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// The `init` / `step` / `inv` triple of a state-machine module.
pub(super) struct QuintMachine<'a> {
    init: &'a FirFn,
    step: &'a FirFn,
    inv: &'a FirFn,
    state: FirType,
    action: Option<FirType>,
}

/// The module's state machine: `None` unless `init`, `step` and `inv` all exist.
///
/// # Errors
/// [`EmitError::Unsupported`] when they exist with signatures a harness cannot drive.
pub(super) fn quint_machine(fir: &FirModule) -> Result<Option<QuintMachine<'_>>, EmitError> {
    let (Some(init), Some(step), Some(inv)) = (fir.function("init"), fir.function("step"), fir.function("inv")) else {
        return Ok(None);
    };
    let state = init.ret.clone();
    let plain = |f: &FirFn| f.params.iter().all(|p| !p.edit);
    let fits = init.params.is_empty()
        && plain(step)
        && plain(inv)
        && state != FirType::Unit
        && matches!(step.params.as_slice(), [s] | [s, _] if s.bind.ty == state)
        && step.ret == state
        && matches!(inv.params.as_slice(), [s] if s.bind.ty == state)
        && inv.ret == FirType::Bool;
    if !fits {
        return Err(quint_unsupported(
            "a state machine whose `init` / `step` / `inv` are not `init() returns S`, `step(s: S[, a: A]) returns S` and `inv(s: S) returns Bool` (no `edit` parameters)",
        ));
    }
    let action = step.params.get(1).map(|p| p.bind.ty.clone());
    Ok(Some(QuintMachine { init, step, inv, state, action }))
}

/// `val` lines checking the `kind` clauses of `f` on `args`, ending in `salPre<n>` /
/// `salPost<n>`: `""` while every clause holds, else the first failed one.
// @sace-calls quint_clause
// @sace-calls quint_def
fn quint_clause_checks(names: &QuintNames, faulty: &QuintFaulty, f: &FirFn, kind: &str, args: &str, uses: &mut BTreeSet<QuintHelper>) -> Result<(Vec<String>, String), EmitError> {
    let clauses = if kind == "requires" { &f.requires } else { &f.ensures };
    let stem = if kind == "requires" { "salPre" } else { "salPost" };
    let label = if kind == "requires" { "Requires" } else { "Ensures" };
    let (mut lines, mut last) = (Vec::new(), "\"\"".to_string());
    for (i, c) in clauses.iter().enumerate() {
        let def = names.quint_def(&f.name, Some((kind, c.index)))?;
        // A clause over no parameters (a `requires` of `init`) is a `pure val`.
        let call = if args.is_empty() { def.to_string() } else { format!("{def}({args})") };
        let site = format!("\"{label}@{}.{kind}_{}\"", f.name, c.index);
        let check = if faulty.quint_clause(&f.name, kind, c.index) {
            uses.insert(QuintHelper::Clause);
            format!("salClause({call}, {site})")
        } else {
            format!("if ({call}) \"\" else {site}")
        };
        let name = format!("{stem}{i}");
        lines.push(if i == 0 { format!("val {name} = {check}") } else { format!("val {name} = if ({last} != \"\") {last} else {check}") });
        last = name;
    }
    Ok((lines, last))
}

/// `(state, fault)` of calling `f` as `call` on `args`: its `requires` clauses first, then
/// the call, then its `ensures` clauses over `args` and the result `salN`. A failed clause or
/// check yields `fallback` and the failed site.
// @sace-calls quint_clause_checks
// @sace-calls quint_block
// @sace-calls quint_fn
// @sace-calls quint_indent
fn quint_checked_call(names: &QuintNames, faulty: &QuintFaulty, f: &FirFn, args: &str, call: &str, fallback: &str, uses: &mut BTreeSet<QuintHelper>) -> Result<String, EmitError> {
    let (lines, pre) = quint_clause_checks(names, faulty, f, "requires", args, uses)?;
    let post_args = if args.is_empty() { "salN".to_string() } else { format!("{args}, salN") };
    let (posts, post) = quint_clause_checks(names, faulty, f, "ensures", &post_args, uses)?;
    let post_body = super::quint_expr::quint_block(&posts, &format!("(salN, {post})"));
    let run = if faulty.quint_fn(&f.name) {
        uses.insert(QuintHelper::Result);
        let ok = super::quint_expr::quint_indent(&post_body, 2);
        format!("match {call} {{\n  | SalOk(salN) => {ok}\n  | SalFault(salF) => ({fallback}, salF)\n}}")
    } else {
        super::quint_expr::quint_block(&[format!("val salN = {call}")], &post_body)
    };
    let body = if lines.is_empty() { run } else { format!("if ({pre} != \"\") ({fallback}, {pre}) else {run}") };
    Ok(super::quint_expr::quint_block(&lines, &body))
}

/// The pure module's harness support: `SalState`, `salIntDomain` / `salActions`, `salInit`
/// and `salStep` (each: requires, call, ensures) and `salHolds` (`inv`, false when it faults).
// @sace-calls quint_checked_call
// @sace-calls quint_domain
// @sace-calls quint_default
// @sace-calls quint_def
// @sace-calls quint_fn
// @sace-calls quint_indent
// @sace-calls quint_type
pub(super) fn quint_support_defs(
    fir: &FirModule,
    names: &QuintNames,
    faulty: &QuintFaulty,
    m: &QuintMachine<'_>,
    opts: &QuintEmitOptions,
    uses: &mut BTreeSet<QuintHelper>,
    out: &mut String,
) -> Result<(), EmitError> {
    let s_ty = quint_type(names, &m.state)?;
    let _ = writeln!(out, "  // State-machine support for the harness module below.\n  type SalState = {s_ty}");
    if let Some(a) = &m.action {
        let dom = quint_domain(fir, names, a, opts.int_domain, &mut 0)?;
        let (lo, hi) = opts.int_domain;
        let _ = writeln!(out, "  // Every action `step` may take (integer payloads in {lo}..={hi}, within each width).");
        let _ = writeln!(out, "  pure val salActions: Set[{}] = {dom}", quint_type(names, a)?);
    }
    let init = names.quint_def(&m.init.name, None)?;
    let zero = quint_default(fir, names, &m.state)?;
    let body = quint_checked_call(names, faulty, m.init, "", init, &zero, uses)?;
    let _ = writeln!(out, "  pure val salInit: (SalState, str) =\n    {}", super::quint_expr::quint_indent(&body, 4));
    let (params, args) = match &m.action {
        Some(a) => (format!("salS: SalState, salA: {}", quint_type(names, a)?), "salS, salA".to_string()),
        None => ("salS: SalState".to_string(), "salS".to_string()),
    };
    let step = names.quint_def(&m.step.name, None)?;
    let body = quint_checked_call(names, faulty, m.step, &args, &format!("{step}({args})"), "salS", uses)?;
    let _ = writeln!(out, "  pure def salStep({params}): (SalState, str) =\n    {}", super::quint_expr::quint_indent(&body, 4));
    let inv = names.quint_def(&m.inv.name, None)?;
    if faulty.quint_fn(&m.inv.name) {
        let _ = writeln!(out, "  pure def salHolds(salS: SalState): bool = match {inv}(salS) {{ | SalOk(salB) => salB | SalFault(_) => false }}");
    } else {
        let _ = writeln!(out, "  pure def salHolds(salS: SalState): bool = {inv}(salS)");
    }
    Ok(())
}

/// The main module `main` driving the extracted module `pure_name` (see the module docs).
pub(super) fn quint_harness_module(main: &str, pure_name: &str, source: &str, m: &QuintMachine<'_>, out: &mut String) {
    let _ = writeln!(out, "\n// State machine over `init` / `step` / `inv` of `{source}`:");
    let _ = writeln!(out, "//   quint run {main}.qnt --invariant=inv      (random simulation)");
    let _ = writeln!(out, "//   quint verify {main}.qnt --invariant=inv   (Apalache bounded model checking)");
    let _ = writeln!(out, "module {main} {{\n  import {pure_name} as S\n");
    out.push_str("  var state: S::SalState\n");
    out.push_str("  // \"\" while every SAL check holds, else the first failed obligation site (sticky).\n");
    out.push_str("  var fault: str\n\n");
    out.push_str("  action init = all {\n    state' = S::salInit._1,\n    fault' = S::salInit._2\n  }\n\n");
    out.push_str("  action step = {\n");
    if m.action.is_some() {
        out.push_str("    nondet a = oneOf(S::salActions)\n    val outcome = S::salStep(state, a)\n");
    } else {
        out.push_str("    val outcome = S::salStep(state)\n");
    }
    out.push_str("    all {\n      state' = outcome._1,\n      fault' = if (fault == \"\") outcome._2 else fault\n    }\n  }\n\n");
    out.push_str("  val inv = fault == \"\" and S::salHolds(state)\n}\n");
}
