//! Derived writes for SAL: re-bind unchanged callers of symbols a transaction deletes.
//!
//! Moving `helper` from one namespace to another (or deleting a duplicate that an imported
//! sibling also defines) writes the old id as dead and the new id as live, while untouched
//! callers keep `refs` pointing at the old id. Without a derived write, SACE's commit check
//! rejects those callers with `dangling resolved reference`. Here each such caller is
//! re-resolved against `snapshot + writes`: a caller that now binds to the replacement gets
//! its new edge, and a caller whose callee is truly gone gets an `Unresolved` edge, so the
//! engine re-checks it with SAL's typechecker (it joins the checked set) and the unbound name
//! is still rejected. Bodies, contracts and versions are never touched.

use crate::LANGUAGE;
use crate::validate::inspect_symbol_edges;
use sace_model::{DependencyEdge, Snapshot, SymbolId, SymbolVersion};
use std::collections::{BTreeMap, BTreeSet};

/// Every live SAL symbol outside `writes` with an edge to a symbol `writes` marks dead, its
/// `refs` re-resolved against `snapshot + writes`. Empty (and allocation-free beyond the dead
/// set) when `writes` deletes nothing.
///
/// Edges to live symbols are kept even if re-resolution misses them, so a partial
/// (closure-slice) `snapshot` can only add edges, never drop a still-valid dependency.
/// A caller whose body no longer parses is left as is (its dangling edge still fails closed).
// @sace-calls inspect_symbol_edges
pub(crate) fn rebind_dead_ref_callers(
    snapshot: &Snapshot,
    writes: &BTreeMap<SymbolId, SymbolVersion>,
) -> BTreeMap<SymbolId, SymbolVersion> {
    let dead: BTreeSet<&str> = writes
        .iter()
        .filter(|(_, sv)| !sv.alive)
        .map(|(id, _)| id.as_str())
        .collect();
    if dead.is_empty() {
        return BTreeMap::new();
    }
    let callers: Vec<(&SymbolId, &SymbolVersion)> = snapshot
        .live_symbols()
        .filter(|(id, sv)| {
            sv.language == LANGUAGE
                && !writes.contains_key(*id)
                && sv.refs.iter().any(|e| dead.contains(e.to.as_str()))
        })
        .collect();
    if callers.is_empty() {
        return BTreeMap::new();
    }

    let mut overlay = snapshot.clone();
    for (id, sv) in writes {
        overlay.symbols.insert(id.clone(), sv.clone());
    }

    let mut derived = BTreeMap::new();
    for (id, sv) in callers {
        let Ok((fresh, _contract)) = inspect_symbol_edges(&overlay, sv) else {
            continue;
        };
        let mut refs: BTreeSet<DependencyEdge> = sv
            .refs
            .iter()
            .filter(|e| !dead.contains(e.to.as_str()))
            .cloned()
            .collect();
        refs.extend(fresh);
        if refs != sv.refs {
            let mut next = sv.clone();
            next.refs = refs;
            next.rehash();
            derived.insert(id.clone(), next);
        }
    }
    derived
}
