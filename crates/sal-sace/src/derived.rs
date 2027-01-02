//! What the stored edges of SAL symbols miss.
//!
//! Derived writes re-bind unchanged callers of symbols a transaction deletes.
//!
//! Moving `helper` from one namespace to another (or deleting a duplicate that an imported
//! sibling also defines) writes the old id as dead and the new id as live, while untouched
//! callers keep `refs` pointing at the old id. Without a derived write, SACE's commit check
//! rejects those callers with `dangling resolved reference`. Here each such caller is
//! re-resolved against `snapshot + writes`: a caller that now binds to the replacement gets
//! its new edge, and a caller whose callee is truly gone gets an `Unresolved` edge, so the
//! engine re-checks it with SAL's typechecker (it joins the checked set) and the unbound name
//! is still rejected. Bodies, contracts and versions are never touched.
//!
//! The other way round, a change may name symbols that no stored edge leads to yet. SACE checks a
//! change against a slice of the repository: the changed files, and what the stored edges reach
//! from there. A call added just now has no edge, so when nothing else leads to the file of the
//! function it calls, the checker would report that function as unknown.
//! [`analysis_seed_patterns`] names the text that declares it, and SACE adds the files with that
//! text to the slice.

use crate::LANGUAGE;
use crate::refs::symbol_refs;
use crate::validate::inspect_symbol_edges;
use sace_model::{DependencyEdge, EdgeKind, Snapshot, SymbolId, SymbolVersion};
use sal_core::parse_item;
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
    rebind_dead_ref_callers_for(snapshot, writes, LANGUAGE)
}

pub(crate) fn rebind_dead_ref_callers_for(
    snapshot: &Snapshot,
    writes: &BTreeMap<SymbolId, SymbolVersion>,
    language: &str,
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
            sv.language == language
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

/// The words that declare a type, before its name.
const TYPE_KEYWORDS: [&str; 5] = ["record", "choice", "unit", "type", "flags"];

/// What may stand before a variant on its line in a `choice`.
const VARIANT_INDENTS: [&str; 8] = ["", "  ", "   ", "    ", "      ", "        ", "\t", "\t\t"];

fn is_type_name(name: &str) -> bool {
    name.starts_with(char::is_uppercase)
}

/// The text that declares `name`, as a function when it starts with a small letter.
// @sace-calls is_type_name
fn push_declarations(name: &str, out: &mut BTreeSet<String>) {
    let mut segments = name.rsplit("::");
    let last = segments.next().unwrap_or(name);
    if !is_type_name(last) {
        out.extend(["(", "<"].map(|next| format!("function {last}{next}")));
        return;
    }
    out.extend(TYPE_KEYWORDS.map(|keyword| format!("{keyword} {last}")));
    // `Type::Variant`, or a variant alone.
    match segments.next().filter(|parent| is_type_name(parent)) {
        Some(parent) => {
            out.insert(format!("choice {parent}"));
        }
        None => out.extend(VARIANT_INDENTS.map(|indent| format!("\n{indent}{last}"))),
    }
}

/// Text in the bodies of the symbols that `symbol` names without having an edge to them.
///
/// Names that have one are left out: SACE also takes a change to a symbol found this way for a
/// change of what `symbol` was checked against.
// @sace-calls symbol_refs
// @sace-calls push_declarations
pub(crate) fn analysis_seed_patterns(symbol: &SymbolVersion) -> Vec<String> {
    let Ok(item) = parse_item(&symbol.body) else {
        return Vec::new();
    };
    let last = |name: &str| name.rsplit([':', '#']).next().unwrap_or(name).to_owned();
    let names: BTreeSet<String> = symbol_refs(&item).into_iter().map(|r| r.name).collect();
    let resolved: Vec<String> = symbol
        .refs
        .iter()
        .filter(|edge| edge.kind != EdgeKind::Unresolved)
        .map(|edge| last(&edge.to))
        .collect();
    let mut out = BTreeSet::new();
    for name in &names {
        let end = last(name);
        // An alias hides which edge belongs to which name, so they are counted.
        let named = names.iter().filter(|other| last(other) == end).count();
        if resolved.iter().filter(|to| **to == end).count() < named {
            push_declarations(name, &mut out);
        }
    }
    out.into_iter().collect()
}
