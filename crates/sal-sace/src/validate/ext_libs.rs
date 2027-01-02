//! Optional read-only external SAL library pool (`SAL_SACE_LIB_DIRS`) for cross-repo validation.
//!
//! When a downstream SACE repository (such as `sal-demos`) references symbols from `stdlib` or
//! external SAL packages (`sal::ui`), `SAL_SACE_LIB_DIRS` (colon-separated on Unix, semicolon on
//! Windows) points to directories of `.sal` sources. Snapshot symbols always win; external symbols
//! only fill unresolved dependencies and are never added to `target_ids`.

use super::{ref_candidates, uses};
use crate::refs::symbol_refs;
use sace_model::SymbolId;
use sal_core::{Item, Module, expand_uses_in_files_owned, parse_module, qualify};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Environment variable listing external `.sal` library directories (`std::env::split_paths`).
const LIB_DIRS_ENV: &str = "SAL_SACE_LIB_DIRS";

/// Indexed read-only external `.sal` library items with `use` declarations already expanded.
#[derive(Debug, Default)]
pub(super) struct ExternalLibPool {
    items: BTreeMap<String, Item>,
    variant_to_choice: BTreeMap<String, String>,
}

fn is_test_filename(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    name == "tests.sal"
        || name == "tests.spur"
        || name.starts_with("tests_")
        || name.ends_with("_test.sal")
        || name.ends_with("_test.spur")
        || name.ends_with("_tests.spur")
}

fn collect_sal_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            if path.file_name().and_then(|n| n.to_str()) != Some("tests") {
                collect_sal_files(&path, out);
            }
        } else if matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("sal" | "spur")
        ) && !is_test_filename(&path)
        {
            out.push(path);
        }
    }
}

fn index_expanded_items(items: Vec<Item>) -> ExternalLibPool {
    let mut pool = ExternalLibPool::default();
    for item in items {
        if matches!(item, Item::Use(_) | Item::Test(_) | Item::Law(_)) {
            continue;
        }
        let qname = item.qualified_name();
        if let Item::Choice(ref choice) = item {
            for variant in &choice.variants {
                let vname = qualify(&choice.namespace, &variant.name);
                pool.variant_to_choice.entry(vname).or_insert_with(|| qname.clone());
            }
        }
        pool.items.entry(qname).or_insert(item);
    }
    pool
}

/// Loads and expands all non-test `.sal` files under `dirs` into a read-only pool.
// @sace-calls collect_sal_files
// @sace-calls index_expanded_items
pub(super) fn load_external_pool(dirs: &[PathBuf]) -> ExternalLibPool {
    let mut paths = Vec::new();
    for dir in dirs {
        collect_sal_files(dir, &mut paths);
    }
    if paths.is_empty() {
        return ExternalLibPool::default();
    }
    let mut files: Vec<Module> = Vec::with_capacity(paths.len());
    for path in &paths {
        if let Ok(src) = fs::read_to_string(path)
            && let Ok(module) = parse_module(&src)
        {
            files.push(module);
        }
    }
    let items = match expand_uses_in_files_owned(files) {
        Ok(m) => m.items,
        Err(_) => Vec::new(),
    };
    index_expanded_items(items)
}

pub(super) fn env_pool() -> &'static ExternalLibPool {
    static POOL: OnceLock<ExternalLibPool> = OnceLock::new();
    POOL.get_or_init(|| {
        let Some(raw) = std::env::var_os(LIB_DIRS_ENV) else {
            return ExternalLibPool::default();
        };
        let dirs: Vec<PathBuf> = std::env::split_paths(&raw)
            .filter(|p| !p.as_os_str().is_empty())
            .collect();
        load_external_pool(&dirs)
    })
}

/// Fills `context_items` with transitive external-library items for `unresolved` names.
/// Snapshot-defined symbols in `existing_names` are never overwritten.
pub(super) fn fill_unresolved_from_pool(
    pool: &ExternalLibPool,
    unresolved: BTreeSet<String>,
    existing_names: &BTreeSet<String>,
    context_items: &mut BTreeMap<SymbolId, Item>,
) {
    if pool.items.is_empty() || unresolved.is_empty() {
        return;
    }
    let mut frontier = unresolved;
    let mut visited = BTreeSet::new();
    while !frontier.is_empty() {
        let mut next = BTreeSet::new();
        for name in frontier {
            if !visited.insert(name.clone()) || existing_names.contains(&name) {
                continue;
            }
            let resolved_key = if pool.items.contains_key(&name) {
                Some(name)
            } else {
                pool.variant_to_choice.get(&name).cloned()
            };
            let Some(qname) = resolved_key else {
                continue;
            };
            if existing_names.contains(&qname) {
                continue;
            }
            let Some(item) = pool.items.get(&qname) else {
                continue;
            };
            let syn_id: SymbolId = format!("sal:extlib:{qname}");
            if context_items.contains_key(&syn_id) {
                continue;
            }
            for r in symbol_refs(item) {
                next.extend(ref_candidates(item.namespace_path(), &r.name));
            }
            uses::collect_method_deps(item, &[], &mut next);
            context_items.insert(syn_id, item.clone());
        }
        frontier = next;
    }
}
