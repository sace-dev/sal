//! Multi-body `target(...)` override verification in `sal-prove`.
//!
//! When a function declares a `default` implementation together with one or more `target(X)`
//! override bodies, EVERY body must satisfy the shared `requires` / `ensures` contract and be
//! free of faulting checks. This module reads [`FnDecl::target_overrides`] (or explicit
//! [`TargetOverrideBody`] maps), expands each override into a companion verification function
//! sharing the exact signature and contracts, runs the standard `sal-prove` pipeline over all
//! variants, and aggregates per-function verdicts so any failing target override fails
//! verification.

use crate::engine::{ProveInput, ProveOptions, prove_module};
use crate::obligation::ObligationVerdict;
use crate::report::ProveReport;
use sal_core::TargetId;
use sal_core::ast::{FnDecl, Item, Module, Stmt};
use sal_mir::fir::lower_spec_to_fir_partial;
use sal_mir::spec::lower_module_to_spec_mir;
use std::collections::BTreeMap;

/// A single target-specific override body belonging to a function.
#[derive(Debug, Clone, PartialEq)]
pub struct TargetOverrideBody {
    pub target: TargetId,
    pub body: Vec<Stmt>,
}

/// Identifies one verification variant (`default` or `target(X)`) of a base function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OverrideVariant {
    /// Qualified name of the base function.
    pub base_fn: String,
    /// `None` for the `default` body; `Some(target)` for a `target(X)` override.
    pub target: Option<TargetId>,
    /// Qualified function name in the expanded verification module.
    pub synth_name: String,
}

/// Aggregated verification counts for a single variant (`default` or `target(X)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantVerdict {
    pub target: Option<TargetId>,
    pub synth_name: String,
    pub proved: usize,
    pub refuted: usize,
    pub unknown: usize,
    pub skipped: bool,
    pub refuted_obligations: Vec<String>,
}

impl VariantVerdict {
    /// `true` when this variant has at least one refuted obligation.
    #[must_use]
    pub const fn is_refuted(&self) -> bool {
        self.refuted > 0
    }

        /// `true` when every obligation of this variant was proved (none skipped, refuted, or unknown).
    #[must_use]
    pub const fn is_fully_proved(&self) -> bool {
        !self.skipped && self.refuted == 0 && self.unknown == 0
    }
}

/// Verification summary across `default` and all `target(X)` override bodies of one function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OverrideReportSummary {
    pub base_fn: String,
    pub variants: Vec<VariantVerdict>,
}

impl OverrideReportSummary {
    /// `true` if the `default` body OR ANY `target(X)` override body was refuted.
    #[must_use]
    pub fn any_refuted(&self) -> bool {
        self.variants.iter().any(VariantVerdict::is_refuted)
    }

    /// `true` iff `default` AND every `target(X)` override body have zero refuted and zero unknown obligations.
    #[must_use]
    pub fn all_proved(&self) -> bool {
        self.variants.iter().all(VariantVerdict::is_fully_proved)
    }

    /// Every variant (`None` for `default`, `Some(t)` for `target(t)`) with at least one refuted obligation.
    #[must_use]
    pub fn failing_targets(&self) -> Vec<Option<TargetId>> {
        self.variants.iter().filter(|v| v.is_refuted()).map(|v| v.target).collect()
    }
}

/// Stable lowercase identifier tag for a [`TargetId`].
#[must_use]
pub const fn target_tag(target: TargetId) -> &'static str {
    target.keyword()
}

/// Synthesizes the verification function name for a `target(X)` override of `base_fn`,
/// matching [`sal_core::target_override_spec_name`].
#[must_use]
pub fn override_synth_name(base_fn: &str, target: TargetId) -> String {
    sal_core::target_override_spec_name(base_fn, target)
}

/// Extracts every [`FnDecl::target_overrides`] declared in `module` into a map keyed by
/// qualified function name.
#[must_use]
pub fn collect_ast_target_overrides(module: &Module) -> BTreeMap<String, Vec<TargetOverrideBody>> {
    let mut out = BTreeMap::new();
    for item in &module.items {
        let Item::Fn(f) = item else { continue };
        if f.target_overrides.is_empty() {
            continue;
        }
        let qual = sal_core::qualify_idempotent(&f.sig.namespace, &f.sig.name);
        let bodies = f
            .target_overrides
            .iter()
            .map(|ov| TargetOverrideBody { target: ov.target, body: ov.body.clone() })
            .collect();
        out.insert(qual, bodies);
    }
    out
}

/// Expands a single function and its `target(X)` override bodies into verification [`FnDecl`]s.
///
/// The `default` body retains its original name so callers continue to resolve against the
/// shared contract; each `target(X)` override gets a sibling [`FnDecl`] carrying the exact
/// same signature and `requires` / `ensures` contracts.
// @sace-calls override_synth_name
#[must_use]
pub fn expand_fn_overrides(base: &FnDecl, overrides: &[TargetOverrideBody]) -> Vec<(OverrideVariant, FnDecl)> {
    let base_qual = sal_core::qualify_idempotent(&base.sig.namespace, &base.sig.name);
    let mut out = Vec::with_capacity(1 + overrides.len());
    let mut default_decl = base.clone();
    default_decl.target_overrides.clear();
    out.push((
        OverrideVariant { base_fn: base_qual.clone(), target: None, synth_name: base_qual.clone() },
        default_decl,
    ));
    for ov in overrides {
        let mut synth = base.clone();
        synth.sig.name = override_synth_name(&base.sig.name, ov.target);
        synth.body.clone_from(&ov.body);
        synth.target_overrides.clear();
        let synth_qual = sal_core::qualify_idempotent(&synth.sig.namespace, &synth.sig.name);
        out.push((
            OverrideVariant { base_fn: base_qual.clone(), target: Some(ov.target), synth_name: synth_qual },
            synth,
        ));
    }
    out
}

/// Clones `module` and appends synthesized verification [`FnDecl`]s for every function present
/// in `overrides_by_fn` (keyed by qualified name or bare function name).
// @sace-calls expand_fn_overrides
#[must_use]
pub fn expand_module_overrides(
    module: &Module,
    overrides_by_fn: &BTreeMap<String, Vec<TargetOverrideBody>>,
) -> (Module, Vec<OverrideVariant>) {
    let mut expanded = module.clone();
    let mut variants = Vec::new();
    let mut extra_items = Vec::new();

    for item in &mut expanded.items {
        let Item::Fn(f) = item else { continue };
        let qual = sal_core::qualify_idempotent(&f.sig.namespace, &f.sig.name);
        let Some(overrides) = overrides_by_fn.get(&qual).or_else(|| overrides_by_fn.get(&f.sig.name)) else {
            f.target_overrides.clear();
            continue;
        };
        for (variant, decl) in expand_fn_overrides(f, overrides) {
            if variant.target.is_some() {
                extra_items.push(Item::Fn(decl));
            }
            variants.push(variant);
        }
        f.target_overrides.clear();
    }

    expanded.items.extend(extra_items);
    (expanded, variants)
}

/// Groups obligations in `report` back to each base function's `default` and `target(X)` variants.
#[must_use]
pub fn summarize_override_report(report: &ProveReport, variants: &[OverrideVariant]) -> Vec<OverrideReportSummary> {
    let mut grouped: BTreeMap<String, Vec<VariantVerdict>> = BTreeMap::new();
    for v in variants {
        let mut proved = 0usize;
        let mut refuted = 0usize;
        let mut unknown = 0usize;
        let mut refuted_obligations = Vec::new();
        for res in report.results.iter().filter(|r| r.obligation.owner == v.synth_name) {
            match &res.verdict {
                ObligationVerdict::Proved(_) => proved += 1,
                ObligationVerdict::Refuted { .. } => {
                    refuted += 1;
                    refuted_obligations.push(res.obligation.id());
                }
                ObligationVerdict::Unknown(_) => unknown += 1,
            }
        }
        let skipped = report.skipped.iter().any(|(name, _)| name == &v.synth_name);
        grouped.entry(v.base_fn.clone()).or_default().push(VariantVerdict {
            target: v.target,
            synth_name: v.synth_name.clone(),
            proved,
            refuted,
            unknown,
            skipped,
            refuted_obligations,
        });
    }
    grouped
        .into_iter()
        .map(|(base_fn, variants)| OverrideReportSummary { base_fn, variants })
        .collect()
}

/// Lowers `module` with refined `Item::TypeAlias` contracts and `target(...)` override bodies
/// expanded, runs [`prove_module`], and returns both the full [`ProveReport`] and per-function
/// override summaries.
///
/// # Errors
/// Returns an error if lowering the expanded module to spec MIR fails.
// @sace-calls expand_module_overrides
// @sace-calls lower_refined_module_contracts
// @sace-calls summarize_override_report
pub fn prove_module_with_overrides(
    module: &Module,
    overrides_by_fn: &BTreeMap<String, Vec<TargetOverrideBody>>,
    entries: Option<&[&str]>,
    opts: &ProveOptions,
) -> Result<(ProveReport, Vec<OverrideReportSummary>), String> {
    let (expanded, variants) = expand_module_overrides(module, overrides_by_fn);
    let refined = crate::refined_module::lower_refined_module_contracts(&expanded);
    let entry_names: Option<Vec<String>> = entries.map(|es| {
        let mut names: Vec<String> = es.iter().map(|s| (*s).to_string()).collect();
        for v in &variants {
            if v.target.is_some() && es.iter().any(|e| *e == v.base_fn) {
                names.push(v.synth_name.clone());
            }
        }
        names
    });
    let entry_refs: Option<Vec<&str>> = entry_names.as_ref().map(|ns| ns.iter().map(String::as_str).collect());
    let spec = lower_module_to_spec_mir(&refined, entry_refs.as_deref()).map_err(|e| format!("{e:?}"))?;
    let (fir, fir_skipped) = lower_spec_to_fir_partial(&spec);
    let skipped: Vec<(String, String)> = fir_skipped.into_iter().map(|(n, e)| (n, e.to_string())).collect();
    let input = ProveInput { fir: &fir, skipped: &skipped, laws: &[] };
    let report = prove_module(input, None, opts);
    let summaries = summarize_override_report(&report, &variants);
    Ok((report, summaries))
}

/// Verifies every function in `module` across its `default` body AND every AST
/// [`FnDecl::target_overrides`] body against the shared `requires` / `ensures` contract and
/// any refined `Item::TypeAlias` predicates.
///
/// # Errors
/// Returns an error if lowering the expanded module to spec MIR fails.
// @sace-calls collect_ast_target_overrides
// @sace-calls prove_module_with_overrides
pub fn prove_module_all_targets(
    module: &Module,
    entries: Option<&[&str]>,
    opts: &ProveOptions,
) -> Result<(ProveReport, Vec<OverrideReportSummary>), String> {
    let overrides = collect_ast_target_overrides(module);
    prove_module_with_overrides(module, &overrides, entries, opts)
}
