//! End-to-end `Item::TypeAlias` refinement extraction and contract injection for `sal-prove`.
//!
//! Delegates namespace resolution, alias-chain predicate conjoining, `edit`-parameter post-state
//! `ensures`, `Option`/`Result` payload contracts, and nested alias erasure to
//! `sal_mir::refined`, then lowers to `FIR` / SMT and runs [`crate::prove_module`].

use crate::engine::{ProveInput, ProveOptions, prove_module};
use crate::refined::RefinedIntSpec;
use crate::report::ProveReport;
use sal_core::ast::Module;
use sal_mir::fir::lower_spec_to_fir_partial;
use sal_mir::refined::{collect_refined_alias_specs, lower_refined_spec_module};
use sal_mir::spec::lower_module_to_spec_mir;
use std::collections::BTreeMap;

/// Collects every refined `Item::TypeAlias` (including chained and unrefined aliases of
/// refined aliases) in `module`, keyed strictly by resolved canonical name.
#[must_use]
pub fn collect_refined_type_aliases(module: &Module) -> BTreeMap<String, RefinedIntSpec> {
    let resolved = sal_core::checker::resolve_module(module);
    collect_refined_alias_specs(&resolved)
        .0
        .into_iter()
        .map(|(name, (base, pred))| (name.clone(), RefinedIntSpec::custom(name, base, pred)))
        .collect()
}

/// Resolves `module`, injects parameter `requires`, `edit`-parameter post-state `ensures`,
/// return `ensures`, and `Option`/`Result` payload contracts for every refined `Item::TypeAlias`,
/// and normalizes refined signature & nested compound types to their underlying hardware integer
/// widths so `SAL-MIR` / `FIR` / SMT verify them directly.
#[must_use]
pub fn lower_refined_module_contracts(module: &Module) -> Module {
    lower_refined_spec_module(module)
}

/// Lowers `module` with `target(...)` overrides expanded and refined `Item::TypeAlias`
/// contracts injected, builds `FIR`, and runs [`prove_module`].
///
/// # Errors
/// Returns an error if lowering the refined module to spec MIR fails.
// @sace-calls lower_refined_module_contracts
// @sace-calls prove_module
pub fn prove_module_with_refinements(
    module: &Module,
    entries: Option<&[&str]>,
    opts: &ProveOptions,
) -> Result<ProveReport, String> {
    let expanded = sal_core::expand_module_target_overrides_for_spec(module);
    let refined = lower_refined_module_contracts(&expanded);
    let spec = lower_module_to_spec_mir(&refined, entries).map_err(|e| format!("{e:?}"))?;
    let (fir, fir_skipped) = lower_spec_to_fir_partial(&spec);
    let skipped: Vec<(String, String)> = fir_skipped.into_iter().map(|(n, e)| (n, e.to_string())).collect();
    let input = ProveInput { fir: &fir, skipped: &skipped, laws: &[] };
    Ok(prove_module(input, None, opts))
}
