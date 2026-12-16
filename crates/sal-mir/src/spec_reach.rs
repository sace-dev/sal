//! Entry resolution and transitive `target(...)` override reachability for [`crate::spec`].

use crate::mir::{MirError, lower_module_to_mir};
use crate::spec::MirLaw;
use sal_core::ast::{Item, Module};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct SpecOverrideIndex {
    pub fn_names: BTreeSet<String>,
    pub law_names: BTreeSet<String>,
    pub target_overridden: BTreeSet<String>,
    pub overrides_of: BTreeMap<String, Vec<String>>,
}

/// Indexes functions, laws, and `target(...)` override companions across `expanded` (recording
/// any base functions that declared overrides before expansion as well).
pub(crate) fn index_spec_overrides(original: &Module, expanded: &Module) -> SpecOverrideIndex {
    let mut target_overridden: BTreeSet<String> = original
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) if !f.target_overrides.is_empty() => {
                Some(sal_core::qualify_idempotent(&f.sig.namespace, &f.sig.name))
            }
            _ => None,
        })
        .collect();
    let (mut fn_names, mut law_names) = (BTreeSet::new(), BTreeSet::new());
    let mut overrides_of: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for item in &expanded.items {
        match item {
            Item::Fn(f) => {
                let n = sal_core::qualify_idempotent(&f.sig.namespace, &f.sig.name);
                if let Some(base) = sal_core::target_override_base_name(&n) {
                    target_overridden.insert(base.to_string());
                    overrides_of.entry(base.to_string()).or_default().push(n.clone());
                }
                fn_names.insert(n);
            }
            Item::Law(l) => {
                law_names.insert(sal_core::qualify_idempotent(&l.namespace, &l.name));
            }
            _ => {}
        }
    }
    SpecOverrideIndex { fn_names, law_names, target_overridden, overrides_of }
}

/// Resolves `--entry` roots against `idx`, attaching direct `target(...)` override companions.
pub(crate) fn resolve_spec_entries(
    idx: &SpecOverrideIndex,
    entries: &[&str],
) -> Result<(Vec<String>, BTreeSet<String>), MirError> {
    let all: BTreeSet<&str> = idx.fn_names.iter().chain(&idx.law_names).map(String::as_str).collect();
    let (mut fns, mut laws) = (Vec::new(), BTreeSet::new());
    for &entry in entries {
        let name = crate::mir::resolve_entry(entry, all.iter().copied())?.to_string();
        if idx.law_names.contains(&name) {
            laws.insert(name.clone());
        }
        if idx.fn_names.contains(&name) {
            if let Some(cs) = idx.overrides_of.get(&name) {
                fns.extend(cs.iter().cloned());
            }
            fns.push(name);
        }
    }
    Ok((fns, laws))
}

/// Computes the transitive reachability fixed point from `selected_fns` and `laws`, expanding
/// every reached function's `#target_` companion overrides until convergence.
pub(crate) fn spec_reachable_fixpoint(
    module: &Module,
    selected_fns: &[String],
    laws: &[MirLaw],
    overrides_of: &BTreeMap<String, Vec<String>>,
) -> Result<BTreeSet<String>, MirError> {
    let mut root_set: BTreeSet<String> = selected_fns.iter().cloned().collect();
    root_set.extend(laws.iter().flat_map(|l| l.requires.iter().chain(&l.ensures)).cloned());
    loop {
        let roots: Vec<&str> = root_set.iter().map(String::as_str).collect();
        let reached: BTreeSet<String> =
            lower_module_to_mir(module, Some(&roots))?.functions.into_iter().map(|f| f.name).collect();
        let before = root_set.len();
        for name in &reached {
            if let Some(companions) = overrides_of.get(name) {
                root_set.extend(companions.iter().cloned());
            }
        }
        if root_set.len() == before {
            return Ok(reached);
        }
    }
}
