//! Lean 4 (v4.36) extraction over `FIR`: `sal emit lean` writes one self-contained `.lean` file
//! — the proved `SalRt` prelude, the module's types and functions as total Lean definitions,
//! and every proof obligation as a kernel-checked theorem (see [`lean_thm`]).
//!
//! Functions are `def f .. : Except SalRt.SalFault T` built from `SalRt.bind` (never `do`,
//! pure`, `partial`, `unsafe`); contract clauses are `def f.requires_<i>` /
//! `def f.ensures_<i>` returning `Except SalRt.SalFault Bool`, and a `law` `L` becomes
//! `def L.requires_<i>` / `def L.ensures_<i>` over the law's parameters. The output never
//! contains `sorry`, `native_decide` or `bv_decide`. Module declarations are referenced by
//! absolute name, Lean core names the module could shadow are qualified (`_root_.Decidable.decide`)
//! or rejected, and every theorem lives under `«$SalProof»`, which no SAL name reaches.

#![forbid(unsafe_code)]

#[path = "lean_expr.rs"]
mod lean_expr;

#[path = "lean_names.rs"]
mod lean_names;

#[path = "lean_ops.rs"]
mod lean_ops;

#[path = "lean_thm.rs"]
mod lean_thm;

#[path = "lean_types.rs"]
mod lean_types;

use super::EmitError;
use lean_expr::{LEAN_M, LeanExprCx, lean_callees, lean_indent, lean_is_eq_helper, lean_monadic};
use lean_names::{LeanFir, LeanVars, lean_bind_param, lean_decl_name, lean_ident};
pub use lean_names::{LEAN_PROOF_NS, lean_proof_name};
use lean_types::{LEAN_CORE_TYPES, lean_type};
pub use lean_thm::lean_goal::{LeanGoal, LeanGoalPlan, LeanGoalSet, LeanLoopCandidates};
use sal_core::ast::Module;
use sal_mir::fir::{FirBind, FirClause, FirExpr, FirFn, FirLaw, FirModule, FirType, SitePart, lower_module_to_fir};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Target name in diagnostics.
pub const TARGET: &str = "lean";

/// Options of [`emit_lean`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanEmitOptions {
    /// Lean namespace of the module (default `SalExtract`).
    pub namespace: String,
    /// Source file named in the header comment.
    pub source: String,
    /// Emit every automatic obligation as an unproved `def .._obligation : Prop`.
    pub allow_unproved: bool,
    /// Theorems (relative to the namespace) to emit as unproved obligations instead, e.g. the
    /// ones a previous Lean run rejected (`--prove --allow-unproved` keeps the rest proved).
    pub unproved: BTreeSet<String>,
    /// Append `#print axioms` for every theorem (what `sal emit lean --prove` checks).
    pub axiom_check: bool,
    /// Unique token `#print`ed right before the `#print axioms` block, so `--prove` reads only
    /// the real axiom reports (characters outside `[A-Za-z0-9_]` are dropped; empty prints none).
    pub axiom_marker: String,
}

/// A generated Lean file and its obligations.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanEmitted {
    /// The `.lean` source.
    pub source: String,
    /// Theorems (relative to the namespace), in file order.
    pub theorems: Vec<String>,
    /// The 1-based `(first, last)` source lines of each theorem of `theorems`.
    pub theorem_lines: Vec<(usize, usize)>,
    /// The Lean namespace (as written) the module's declarations live in.
    pub namespace: String,
    /// Unproved obligation definitions (relative to the namespace).
    pub obligations: Vec<String>,
    /// The obligation sites each whole-function or law theorem of `theorems` discharges, by
    /// theorem; helper lemmas (rules, slice lengths, per-site goals) discharge nothing here.
    pub targets: BTreeMap<String, LeanTheoremTarget>,
}

/// What a theorem of [`LeanEmitted::theorems`] discharges, decided where the emitter makes it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum LeanTheoremTarget {
    /// `f.«$total»` of a function with annotated loops: every body and `ensures` site of `f`.
    FnTotal(String),
    /// `f.noFault`: every body site of `f`.
    FnNoFault(String),
    /// `f.ensures_<i>_holds`: every site of `ensures` clause `i` of `f`.
    FnEnsures(String, u32),
    /// A law theorem (`L`, or `L.holds_<i>`): every site of the law's `ensures` clause `i`.
    LawEnsures(String, u32),
}

impl LeanTheoremTarget {
    /// The function or law whose sites the theorem discharges.
    #[must_use]
    pub fn owner(&self) -> &str {
        match self {
            Self::FnTotal(o) | Self::FnNoFault(o) | Self::FnEnsures(o, _) | Self::LawEnsures(o, _) => o,
        }
    }

    /// Whether the theorem discharges the owner's sites in `part`.
    #[must_use]
    pub fn covers(&self, part: SitePart) -> bool {
        match self {
            Self::FnTotal(_) => matches!(part, SitePart::Body | SitePart::Ensures(_)),
            Self::FnNoFault(_) => part == SitePart::Body,
            Self::FnEnsures(_, i) | Self::LawEnsures(_, i) => part == SitePart::Ensures(*i),
        }
    }
}

/// The `SalRt` prelude parts in import (inlining) order, read straight from the proved sources
/// `proofs/SAL/Extract/Rt/*.lean` (built and axiom-audited by `lake`): the single source of
/// truth, never a copy (`tests/lean_rt_embed.rs` checks the order against `Rt.lean`).
const LEAN_RT_PARTS: [&str; 11] = [
    include_str!("../../../../proofs/SAL/Extract/Rt/Core.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/Seq.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/Slice.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/Signed.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/Unsigned.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/Wide.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/CastWide.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/CastSigned.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/CastUnsigned.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/LeadingWidth.lean"),
    include_str!("../../../../proofs/SAL/Extract/Rt/Tactic.lean"),
];

/// The quantifier rules (`«$SalProof».«$vc».bounded` ..) an extraction inlines when it uses them.
const LEAN_QUANT_RULES: &str = include_str!("lean_quant.lean");

/// The loop rules (`«$SalProof».«$vc».wp` ..) an extraction inlines when it uses them.
const LEAN_LOOP_RULES: &str = include_str!("lean_loop.lean");

/// Appends the inlined prelude (`import` lines dropped, so the file checks with bare `lean`).
fn lean_rt_prelude(out: &mut String) {
    for part in LEAN_RT_PARTS {
        for line in part.lines().filter(|l| !l.starts_with("import ")) {
            out.push_str(line);
            out.push('\n');
        }
        out.push('\n');
    }
}

// @sace-calls lean_rt_prelude
/// Everything fixed an extraction may inline: the `SalRt` prelude every file starts with, then
/// the quantifier and loop rule files (`lean_quant.lean`, `lean_loop.lean`). The proof cache
/// binds its hash, so an edit to any of them invalidates every cached `kernel` verdict.
#[must_use]
pub fn lean_rt_prelude_text() -> String {
    let mut out = String::new();
    lean_rt_prelude(&mut out);
    out.push_str(&[LEAN_QUANT_RULES, LEAN_LOOP_RULES].join("\n"));
    out
}

/// `s` as single-line comment text: line breaks and every other control or non-space whitespace
/// character become `?`, so a crafted source path can never end the `--` comment and inject Lean.
fn lean_comment_text(s: &str) -> String {
    s.chars().map(|c| if c == ' ' || !(c.is_control() || c.is_whitespace()) { c } else { '?' }).collect()
}

pub(super) fn lean_unsupported(construct: impl Into<String>) -> EmitError {
    EmitError::Unsupported { target: TARGET, construct: construct.into() }
}

/// Lowers `module` (tree-shaken to `entries` when given) to `FIR` and emits it as Lean.
///
/// # Errors
/// [`EmitError::Unsupported`] for anything `FIR` v1 or the Lean extraction cannot represent.
// @sace-calls inject_lean_refined_contracts
// @sace-calls emit_lean
pub fn emit_lean_from_module(module: &Module, entries: Option<&[&str]>, opts: &LeanEmitOptions) -> Result<LeanEmitted, EmitError> {
    let refined = super::lean_refined::inject_lean_refined_contracts(module);
    let fir = lower_module_to_fir(&refined, entries).map_err(|e| lean_unsupported(e.to_string()))?;
    emit_lean(&fir, opts)
}

/// Emits `fir` as one self-contained Lean 4 file.
///
/// # Errors
/// [`EmitError::Unsupported`] for recursion, recursive types, names that shadow Lean core
/// types or malformed contracts.
// @sace-calls lean_emit_with
pub fn emit_lean(fir: &FirModule, opts: &LeanEmitOptions) -> Result<LeanEmitted, EmitError> {
    lean_emit_with(fir, opts, None).map(|(e, _)| e)
}

/// [`emit_lean`] plus the per-site goals `plan` selects (the whole-function obligations only
/// with `plan.standard`), for `sal prove --lean` (see [`lean_thm::lean_goal`]).
///
/// # Errors
/// As [`emit_lean`].
// @sace-calls lean_emit_with
pub fn emit_lean_goals(fir: &FirModule, opts: &LeanEmitOptions, plan: &LeanGoalPlan) -> Result<(LeanEmitted, LeanGoalSet), EmitError> {
    lean_emit_with(fir, opts, Some(plan))
}

// @sace-calls lean_rules
// @sace-calls lean_comment_text
// @sace-calls lean_decl_name
// @sace-calls lean_check_names
// @sace-calls lean_check_collisions
// @sace-calls lean_fn_defs
// @sace-calls lean_fn_order
// @sace-calls lean_law_defs
// @sace-calls lean_obligations
// @sace-calls lean_goal_items
// @sace-calls lean_rt_prelude
// @sace-calls lean_type_decls
fn lean_emit_with(fir: &FirModule, opts: &LeanEmitOptions, plan: Option<&LeanGoalPlan>) -> Result<(LeanEmitted, LeanGoalSet), EmitError> {
    let ns = if opts.namespace.is_empty() { "SalExtract".to_string() } else { lean_decl_name(&opts.namespace) };
    let mut out = format!("-- Generated by `sal emit lean` from `{}`. Do not edit.\n\n", lean_comment_text(&opts.source));
    lean_rt_prelude(&mut out);
    out.push_str("set_option autoImplicit false\nset_option linter.unusedVariables false\n");
    out.push_str("set_option linter.unusedSimpArgs false\nset_option maxHeartbeats 400000\n\n");
    let _ = writeln!(out, "namespace {ns}\n");
    lean_check_names(fir)?;
    let fir = &LeanFir { fir, ns: &ns };
    lean_types::lean_type_decls(fir, &mut out)?;
    let fns = lean_fn_order(fir)?;
    let mut defs = String::new();
    for f in &fns {
        lean_fn_defs(fir, f, &mut defs)?;
    }
    for law in &fir.laws {
        lean_law_defs(fir, law, &mut defs)?;
    }
    let mut emitted = LeanEmitted { namespace: ns.clone(), ..LeanEmitted::default() };
    if defs.contains("«$SalProof».«$vc».quant") {
        lean_rules(LEAN_QUANT_RULES, &mut out, &mut emitted);
    }
    if defs.contains("«$SalProof».«$vc».loop") || defs.contains("SalRt.exitLoop") {
        lean_rules(LEAN_LOOP_RULES, &mut out, &mut emitted);
    }
    out.push_str(&defs);
    // A retry is a fresh Lean file. Re-emit topologically ordered contracts
    // before synthetic sites and induction steps that depend on them.
    if plan.is_none_or(|p| p.standard || fns.iter().any(|f| !f.ensures.is_empty())) {
        let empty = BTreeSet::new();
        let skip = plan.map_or(&empty, |p| &p.skip_theorems);
        lean_thm::lean_obligations(fir, &fns, opts, plan.is_some(), skip, &mut out, &mut emitted)?;
    }
    let goals = match plan {
        Some(p) => lean_thm::lean_goal::lean_goal_items(fir, &fns, p, &mut out, &mut emitted)?,
        None => LeanGoalSet::default(),
    };
    let _ = writeln!(out, "end {ns}");
    lean_check_collisions(fir, &emitted)?;
    if opts.axiom_check && !emitted.theorems.is_empty() {
        out.push('\n');
        let marker: String = opts.axiom_marker.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        if !marker.is_empty() {
            let _ = writeln!(out, "#print \"{marker}\"");
        }
        for t in &emitted.theorems {
            let _ = writeln!(out, "#print axioms {ns}.{t}");
        }
    }
    emitted.source = out;
    Ok((emitted, goals))
}

/// Functions in definition order (callees first); recursion is rejected.
// @sace-calls lean_callees
// @sace-calls lean_is_eq_helper
// @sace-calls lean_unsupported
// @sace-calls visit
fn lean_fn_order(fir: &FirModule) -> Result<Vec<&FirFn>, EmitError> {
    // @sace-calls lean_callees
    // @sace-calls lean_is_eq_helper
    // @sace-calls lean_unsupported
    fn visit<'a>(
        fir: &'a FirModule,
        f: &'a FirFn,
        active: &mut BTreeSet<String>,
        done: &mut BTreeSet<String>,
        order: &mut Vec<&'a FirFn>,
    ) -> Result<(), EmitError> {
        if done.contains(&f.name) {
            return Ok(());
        }
        let mut deps = BTreeSet::new();
        lean_callees(&f.body, &mut deps);
        f.requires.iter().for_each(|c| lean_callees(&c.body, &mut deps));
        // The body and `requires` precede `def f`'s end, and a `def` cannot name itself (no
        // `partial` / termination proof): fail closed instead of emitting `Unknown identifier`.
        if !active.insert(f.name.clone()) || deps.contains(&f.name) {
            return Err(lean_unsupported(format!("recursive function `{}`", f.name)));
        }
        f.ensures.iter().for_each(|c| lean_callees(&c.body, &mut deps));
        for d in deps.iter().filter(|d| **d != f.name) {
            let g = fir.function(d).ok_or_else(|| lean_unsupported(format!("call to unknown function `{d}`")))?;
            visit(fir, g, active, done, order)?;
        }
        active.remove(&f.name);
        done.insert(f.name.clone());
        order.push(f);
        Ok(())
    }
    let (mut active, mut done, mut order) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for f in fir.functions.iter().filter(|f| !lean_is_eq_helper(&f.name)) {
        visit(fir, f, &mut active, &mut done, &mut order)?;
    }
    Ok(order)
}

/// `def name (p : T) .. : Except SalRt.SalFault ret :=` + body.
// @sace-calls lean_bind_param
// @sace-calls lean_indent
// @sace-calls lean_monadic
// @sace-calls lean_type
fn lean_def(fir: &LeanFir<'_>, name: &str, params: &[FirBind], ret: &FirType, body: &FirExpr, out: &mut String) -> Result<(), EmitError> {
    let mut cx = LeanExprCx { fir, vars: LeanVars::default() };
    let mut head = format!("def {name}");
    for p in params {
        let n = lean_bind_param(&mut cx.vars, p);
        let _ = write!(head, " ({n} : {})", lean_type(fir, &p.ty)?);
    }
    let body = lean_monadic(&mut cx, body)?;
    let _ = writeln!(out, "{head} : {LEAN_M} {} :=\n  {}\n", lean_type(fir, ret)?, lean_indent(&body, 2));
    Ok(())
}

/// Contract clause `kind_<index>` of `owner`.
fn lean_clause_def(fir: &LeanFir<'_>, owner: &str, kind: &str, c: &FirClause, out: &mut String) -> Result<(), EmitError> {
    lean_def(fir, &format!("{owner}.{kind}_{}", c.index), &c.params, &FirType::Bool, &c.body, out)
}

// @sace-calls bind
/// Function `f` (its result type extended by its `edit` parameters) and its contract clauses.
// @sace-calls lean_clause_def
// @sace-calls lean_decl_name
// @sace-calls lean_def
fn lean_fn_defs(fir: &LeanFir<'_>, f: &FirFn, out: &mut String) -> Result<(), EmitError> {
    let name = lean_decl_name(&f.name);
    let _ = writeln!(out, "-- source: fn `{}`", f.name);
    for c in &f.requires {
        lean_clause_def(fir, &name, "requires", c, out)?;
    }
    let edits: Vec<FirType> = f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()).collect();
    let ret = if edits.is_empty() { f.ret.clone() } else { FirType::Tuple([vec![f.ret.clone()], edits].concat()) };
    let params: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    lean_def(fir, &name, &params, &ret, &f.body, out)?;
    for c in &f.ensures {
        lean_clause_def(fir, &name, "ensures", c, out)?;
    }
    Ok(())
}

/// The clauses of `law` as definitions over its parameters.
// @sace-calls lean_clause_def
// @sace-calls lean_decl_name
fn lean_law_defs(fir: &LeanFir<'_>, law: &FirLaw, out: &mut String) -> Result<(), EmitError> {
    let name = lean_decl_name(&law.name);
    let _ = writeln!(out, "-- source: law `{}`", law.name);
    for c in &law.requires {
        lean_clause_def(fir, &name, "requires", c, out)?;
    }
    for c in &law.ensures {
        lean_clause_def(fir, &name, "ensures", c, out)?;
    }
    Ok(())
}

/// Lean core names the extraction refers to unqualified, beyond [`LEAN_CORE_TYPES`].
const LEAN_CORE_NAMES: &[&str] = &["Decidable", "DecidableEq", "Inhabited", "Repr"];

/// Rejects a module with a function, law, record or choice any of whose `::` components is a
/// Lean core name the extraction refers to unqualified (`Int64`, `Option`, `SalRt`, ..): inside
/// that namespace (or the module's), the declaration would capture the core name.
// @sace-calls lean_unsupported
fn lean_check_names(fir: &FirModule) -> Result<(), EmitError> {
    let names = fir.functions.iter().map(|f| &f.name).chain(fir.laws.iter().map(|l| &l.name)).chain(fir.records.keys()).chain(fir.choices.keys());
    for name in names {
        if let Some(c) = name.split("::").find(|c| LEAN_CORE_TYPES.contains(c) || LEAN_CORE_NAMES.contains(c)) {
            return Err(lean_unsupported(format!("the name `{name}` (`{c}` would shadow a Lean core name)")));
        }
    }
    Ok(())
}

/// Every Lean declaration the module's own items take (functions, contract clauses, types,
/// constructors and fields), relative to the module namespace.
// @sace-calls lean_decl_name
// @sace-calls lean_ident
// @sace-calls lean_is_eq_helper
fn lean_user_decls(fir: &FirModule) -> Vec<String> {
    let mut out = Vec::new();
    let clauses = |owner: &str, req: &[FirClause], ens: &[FirClause], out: &mut Vec<String>| {
        out.extend(req.iter().map(|c| format!("{owner}.requires_{}", c.index)));
        out.extend(ens.iter().map(|c| format!("{owner}.ensures_{}", c.index)));
    };
    for f in fir.functions.iter().filter(|f| !lean_is_eq_helper(&f.name)) {
        let n = lean_decl_name(&f.name);
        clauses(&n, &f.requires, &f.ensures, &mut out);
        out.push(n);
    }
    for l in &fir.laws {
        clauses(&lean_decl_name(&l.name), &l.requires, &l.ensures, &mut out);
    }
    for r in fir.records.values() {
        let n = lean_decl_name(&r.name);
        out.extend(r.fields.iter().map(|(f, _)| format!("{n}.{}", lean_ident(f))).chain([format!("{n}.mk"), n.clone()]));
    }
    for c in fir.choices.values() {
        let n = lean_decl_name(&c.name);
        out.extend(c.variants.iter().map(|v| format!("{n}.{}", lean_ident(&v.name))).chain([n.clone()]));
    }
    out
}

/// Fails closed unless the module's declarations are pairwise distinct, none lies under
/// `«$SalProof»`, and every generated theorem / obligation lies under it, distinct from each
/// other and from every module declaration (a theorem must never share a name with a `def`).
// @sace-calls lean_user_decls
// @sace-calls lean_ident
// @sace-calls lean_unsupported
fn lean_check_collisions(fir: &FirModule, emitted: &LeanEmitted) -> Result<(), EmitError> {
    let proof = format!("{}.", lean_ident(LEAN_PROOF_NS));
    let mut user = BTreeSet::new();
    for n in lean_user_decls(fir) {
        if n.starts_with(&proof) || !user.insert(n.clone()) {
            return Err(lean_unsupported(format!("two declarations named `{n}` in the Lean extraction")));
        }
    }
    let mut generated = BTreeSet::new();
    for t in emitted.theorems.iter().chain(&emitted.obligations) {
        if !t.starts_with(&proof) || user.contains(t) || !generated.insert(t) {
            return Err(lean_unsupported(format!("internal error: generated proof name `{t}` collides with another declaration")));
        }
    }
    Ok(())
}

/// Include only rules referenced by this extraction. Register each proof separately
/// so the kernel gate checks its name, span and transitive axioms just like a SAL law.
fn lean_rules(rules: &str, out: &mut String, emitted: &mut LeanEmitted) {
    for block in rules.trim().split("\n\n") {
        if let Some(name) = block.strip_prefix("theorem ").and_then(|s| s.split_whitespace().next()) {
            let start = out.lines().count() + 1;
            emitted.theorems.push(name.to_string());
            emitted.theorem_lines.push((start, start + block.lines().count() - 1));
        }
        let _ = writeln!(out, "{block}\n");
    }
}
