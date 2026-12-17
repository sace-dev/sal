//! Quint (`.qnt`) extraction over `FIR`: `sal emit quint` writes SAL's pure fragment as one
//! Quint module of `pure def`s, ready for `quint typecheck` / `quint run` / `quint verify`.
//!
//! Records are Quint record types, choices are sum types (a variant's fields are one record
//! payload), fixed arrays are `List`s, and every `Int*` / `UInt*` is an unbounded `int`. Each
//! check SAL performs (overflow, division, casts, shifts, bounds, callee `requires`) is an
//! explicit range test (`salInInt64(a + b)`, ...): a function that can fail one returns
//! `SalR[T]` and a failed check is `SalFault("<site kind>@<function>#s<site>")`, so a model
//! checker sees exactly the faults the native backends trap on. Contract clauses become
//! `<f>_requires_<i>` / `<f>_ensures_<i>` predicates and a `law`'s clauses likewise.
//!
//! A module with `init() returns S`, `step(s: S[, a: A]) returns S` and `inv(s: S) returns
//! Bool` also gets a state-machine harness (see [`quint_harness`]). Anything `FIR` cannot
//! represent (effects, heap, `Own`, strings, floats, `extern`) and anything Quint cannot model
//! exactly (`Decimal`, `Slice`, `while`, recursion) fails closed with [`EmitError`].

#![forbid(unsafe_code)]
#![warn(clippy::pedantic)]

use super::EmitError;
use quint_names::QuintNames;
use quint_types::{quint_type, quint_type_decls};
use sal_core::ast::Module;
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirBind, FirClause, FirExpr, FirFn, FirModule, FirType, lower_module_to_fir};
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[path = "quint_expr.rs"]
mod quint_expr;

#[path = "quint_harness.rs"]
mod quint_harness;

#[path = "quint_loop.rs"]
mod quint_loop;

#[path = "quint_names.rs"]
mod quint_names;

#[path = "quint_ops.rs"]
mod quint_ops;

#[path = "quint_types.rs"]
mod quint_types;

pub const TARGET: &str = "quint";

/// Options for [`emit_quint`] / [`emit_quint_from_module`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuintEmitOptions {
    /// Main Quint module (the `.qnt` file stem `quint` resolves it by; see [`quint_module_name`]).
    pub module: String,
    /// Source file named in the header comment.
    pub source: String,
    /// Inclusive range of integer action payloads the harness explores (each width keeps the
    /// values it admits).
    pub int_domain: (i64, i64),
}

impl Default for QuintEmitOptions {
    fn default() -> Self {
        Self { module: "sal_model".to_string(), source: String::new(), int_domain: (-3, 3) }
    }
}

/// A runtime helper the extraction uses (the prelude emits just these).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum QuintHelper {
    Result,
    InRange(IntWidth),
    Wrap,
    Quot,
    Rem,
    FloorDiv,
    BitOp,
    Rot,
    BitCount,
    Clause,
}

/// Which functions and contract clauses can fail a check (they return `SalR[T]`).
#[derive(Debug, Default)]
pub(super) struct QuintFaulty {
    fns: BTreeSet<String>,
    clauses: BTreeSet<String>,
}

impl QuintFaulty {
    /// `true` when evaluating `e` can fail a check.
    pub(super) fn quint_can_fault(&self, e: &FirExpr) -> bool {
        let mut any = match e {
            FirExpr::Check { .. } => true,
            // Each loop clause is a `Contract` check at every loop head (see `quint_loop`).
            FirExpr::ForRange { clause_sites, .. } => !clause_sites.is_empty(),
            FirExpr::Call { callee, .. } => self.fns.contains(callee),
            FirExpr::Requires { callee, clause, .. } => self.clauses.contains(&format!("{callee}#requires#{clause}")),
            _ => false,
        };
        if !any {
            e.for_each_child(&mut |c| any = any || self.quint_can_fault(c));
        }
        any
    }

    pub(super) fn quint_fn(&self, name: &str) -> bool {
        self.fns.contains(name)
    }

    pub(super) fn quint_clause(&self, owner: &str, kind: &str, index: u32) -> bool {
        self.clauses.contains(&format!("{owner}#{kind}#{index}"))
    }
}

pub(super) fn quint_unsupported(construct: impl Into<String>) -> EmitError {
    EmitError::Unsupported { target: TARGET, construct: construct.into() }
}

/// A Quint module identifier from `raw` (other characters become `_`; a keyword or built-in
/// gets a trailing `_`).
// @sace-calls quint_reserved
fn quint_module_ident(raw: &str) -> String {
    let id: String = raw.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    if id.is_empty() {
        "sal_model".to_string()
    } else if id.starts_with(|c: char| c.is_ascii_digit()) {
        format!("m_{id}")
    } else if quint_names::quint_reserved(&id) {
        format!("{id}_")
    } else {
        id
    }
}

/// The main module name for the `.qnt` file of `path` (its stem, as an identifier), so that
/// `quint run <stem>.qnt` finds it without `--main`.
#[must_use]
pub fn quint_module_name(path: &str) -> String {
    let stem = std::path::Path::new(path).file_stem().map_or_else(String::new, |s| s.to_string_lossy().into_owned());
    quint_module_ident(&stem)
}

/// Lowers `module` (tree-shaken to `entries` when given) to `FIR` and emits it as Quint.
///
/// # Errors
/// [`EmitError::Unsupported`] for anything `FIR` or the Quint extraction cannot represent.
// @sace-calls emit_quint
pub fn emit_quint_from_module(module: &Module, entries: Option<&[&str]>, opts: &QuintEmitOptions) -> Result<String, EmitError> {
    let fir = lower_module_to_fir(module, entries).map_err(|e| quint_unsupported(e.to_string()))?;
    emit_quint(&fir, opts)
}

/// Emits `fir` as Quint source (see the module documentation).
///
/// # Errors
/// [`EmitError::Unsupported`] for anything the Quint extraction cannot represent.
// @sace-calls quint_new
// @sace-calls quint_fn_order
// @sace-calls quint_fn_defs
// @sace-calls quint_clause_defs
// @sace-calls quint_fn
// @sace-calls quint_clause
// @sace-calls quint_machine
// @sace-calls quint_support_defs
// @sace-calls quint_harness_module
// @sace-calls quint_prelude
// @sace-calls quint_type_decls
// @sace-calls quint_module_ident
// @sace-calls quint_validate_fn
pub fn emit_quint(fir: &FirModule, opts: &QuintEmitOptions) -> Result<String, EmitError> {
    let names = QuintNames::quint_new(fir);
    // Validate everything first: lowering drops dead bindings, which must not hide anything.
    let shells: Vec<FirFn> = fir.laws.iter().map(sal_mir::fir::FirLaw::as_fn_shell).collect();
    for f in fir.functions.iter().filter(|f| !f.name.starts_with("__sal_eq_")).chain(&shells) {
        quint_loop::quint_validate_fn(&names, f)?;
    }
    let mut faulty = QuintFaulty::default();
    let mut uses = BTreeSet::new();
    let mut defs = String::new();
    for f in quint_fn_order(fir)? {
        quint_fn_defs(fir, &names, &mut faulty, f, &mut uses, &mut defs)?;
    }
    for shell in &shells {
        quint_clause_defs(fir, &names, &mut faulty, shell, &mut uses, &mut defs)?;
    }
    let machine = quint_harness::quint_machine(fir)?;
    let main = quint_module_ident(&opts.module);
    let pure_name = if machine.is_some() { format!("{main}_sal") } else { main.clone() };
    let mut support = String::new();
    if let Some(m) = &machine {
        quint_harness::quint_support_defs(fir, &names, &faulty, m, opts, &mut uses, &mut support)?;
    }
    let mut types = String::new();
    quint_type_decls(fir, &names, &mut types)?;
    let source = opts.source.replace(['\r', '\n'], " ");
    let mut out = format!("// Generated by `sal emit quint` from `{source}`. Do not edit.\n");
    out.push_str("// SAL's pure fragment over unbounded `int`s: every check SAL performs is an explicit range\n");
    out.push_str("// test, and a function that can fail one returns `SalR[T]` (`SalFault` names the site).\n");
    let parts = [quint_ops::quint_prelude(&uses), types, defs, support];
    let parts: Vec<&str> = parts.iter().map(|p| p.trim_end_matches('\n')).filter(|p| !p.is_empty()).collect();
    let _ = writeln!(out, "module {pure_name} {{\n{}\n}}", parts.join("\n\n"));
    if let Some(m) = &machine {
        quint_harness::quint_harness_module(&main, &pure_name, &source, m, &mut out);
    }
    Ok(out)
}

/// Every function (callee first; `__sal_eq_<T>` helpers are emitted as `==`). Quint rejects
/// recursive definitions, so recursion fails closed.
fn quint_fn_order(fir: &FirModule) -> Result<Vec<&FirFn>, EmitError> {
    // @sace-calls quint_callees
    fn visit<'a>(fir: &'a FirModule, f: &'a FirFn, active: &mut BTreeSet<String>, done: &mut BTreeSet<String>, order: &mut Vec<&'a FirFn>) -> Result<(), EmitError> {
        if done.contains(&f.name) {
            return Ok(());
        }
        let mut deps = BTreeSet::new();
        quint_callees(&f.body, &mut deps);
        f.requires.iter().for_each(|c| quint_callees(&c.body, &mut deps));
        if !active.insert(f.name.clone()) || deps.contains(&f.name) {
            return Err(quint_unsupported(format!("recursive function `{}` (Quint definitions cannot recurse)", f.name)));
        }
        f.ensures.iter().for_each(|c| quint_callees(&c.body, &mut deps));
        for d in deps.iter().filter(|d| **d != f.name) {
            let g = fir.function(d).ok_or_else(|| quint_unsupported(format!("call to unknown function `{d}`")))?;
            visit(fir, g, active, done, order)?;
        }
        active.remove(&f.name);
        done.insert(f.name.clone());
        order.push(f);
        Ok(())
    }
    let (mut active, mut done, mut order) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for f in fir.functions.iter().filter(|f| !f.name.starts_with("__sal_eq_")) {
        visit(fir, f, &mut active, &mut done, &mut order)?;
    }
    Ok(order)
}

/// Adds every function `e` calls (or whose `requires` clause it checks) to `out`.
fn quint_callees(e: &FirExpr, out: &mut BTreeSet<String>) {
    match e {
        FirExpr::Call { callee, .. } | FirExpr::Requires { callee, .. } if !callee.starts_with("__sal_eq_") => {
            out.insert(callee.clone());
        }
        _ => {}
    }
    e.for_each_child(&mut |c| quint_callees(c, out));
}

/// One `pure def` (or `pure val` without parameters) named `name` computing `body`.
// @sace-calls quint_bind
// @sace-calls quint_monadic
// @sace-calls quint_pure
// @sace-calls quint_indent
fn quint_def(cx: &mut quint_expr::QuintCx<'_>, name: &str, params: &[FirBind], ret: &FirType, body: &FirExpr, faulty: bool, out: &mut String) -> Result<(), EmitError> {
    let mut ps = Vec::new();
    for p in params {
        let ty = quint_type(cx.names, &p.ty)?;
        ps.push(format!("{}: {ty}", cx.locals.quint_bind(cx.names, p)));
    }
    let value = if faulty { quint_expr::quint_monadic(cx, body)? } else { quint_expr::quint_pure(cx, body)? };
    let ty = quint_type(cx.names, ret)?;
    let ty = if faulty { format!("SalR[{ty}]") } else { ty };
    let head = if ps.is_empty() { format!("pure val {name}: {ty}") } else { format!("pure def {name}({}): {ty}", ps.join(", ")) };
    let _ = writeln!(out, "  {head} =\n    {}\n", quint_expr::quint_indent(&value, 4));
    Ok(())
}

/// A fresh lowering context for a definition owned by `owner` returning `ret`.
fn quint_cx<'a>(fir: &'a FirModule, names: &'a QuintNames, faulty: &'a QuintFaulty, owner: &'a FirFn, ret: FirType) -> quint_expr::QuintCx<'a> {
    quint_expr::QuintCx {
        fir,
        names,
        faulty,
        owner: &owner.name,
        sites: &owner.sites,
        ret,
        locals: quint_names::QuintLocals::default(),
        uses: BTreeSet::new(),
        guards: Vec::new(),
        frames: Vec::new(),
        next_var: 0,
    }
}

/// The contract clauses of `f` (`kind` `requires` or `ensures`) as Boolean predicates.
// @sace-calls quint_cx
// @sace-calls quint_def
// @sace-calls quint_can_fault
fn quint_clauses(fir: &FirModule, names: &QuintNames, faulty: &mut QuintFaulty, f: &FirFn, kind: &str, uses: &mut BTreeSet<QuintHelper>, out: &mut String) -> Result<(), EmitError> {
    let clauses: &[FirClause] = if kind == "requires" { &f.requires } else { &f.ensures };
    for c in clauses {
        let fails = faulty.quint_can_fault(&c.body);
        let name = names.quint_def(&f.name, Some((kind, c.index)))?.to_string();
        let mut cx = quint_cx(fir, names, faulty, f, FirType::Bool);
        quint_def(&mut cx, &name, &c.params, &FirType::Bool, &c.body, fails, out)?;
        uses.extend(cx.uses);
        if fails {
            faulty.clauses.insert(format!("{}#{kind}#{}", f.name, c.index));
        }
    }
    Ok(())
}

fn quint_clause_defs(fir: &FirModule, names: &QuintNames, faulty: &mut QuintFaulty, f: &FirFn, uses: &mut BTreeSet<QuintHelper>, out: &mut String) -> Result<(), EmitError> {
    quint_clauses(fir, names, faulty, f, "requires", uses, out)?;
    quint_clauses(fir, names, faulty, f, "ensures", uses, out)
}

/// `f`'s `requires` predicates, `f` itself (its result and `edit` outputs as a tuple), then its
/// `ensures` predicates over the parameters and the result.
// @sace-calls quint_clauses
// @sace-calls quint_cx
// @sace-calls quint_def
// @sace-calls quint_can_fault
fn quint_fn_defs(fir: &FirModule, names: &QuintNames, faulty: &mut QuintFaulty, f: &FirFn, uses: &mut BTreeSet<QuintHelper>, out: &mut String) -> Result<(), EmitError> {
    quint_clauses(fir, names, faulty, f, "requires", uses, out)?;
    let edits: Vec<FirType> = f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()).collect();
    let ret = if edits.is_empty() { f.ret.clone() } else { FirType::Tuple(std::iter::once(f.ret.clone()).chain(edits).collect()) };
    let fails = faulty.quint_can_fault(&f.body);
    if fails {
        faulty.fns.insert(f.name.clone());
    }
    let params: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    let name = names.quint_def(&f.name, None)?.to_string();
    let mut cx = quint_cx(fir, names, faulty, f, ret.clone());
    quint_def(&mut cx, &name, &params, &ret, &f.body, fails, out)?;
    uses.extend(cx.uses);
    quint_clauses(fir, names, faulty, f, "ensures", uses, out)
}
