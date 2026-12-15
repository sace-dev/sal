//! Deterministic content-addressed validation cache and incremental work-set planner for SAL.
//!
//! Aligns with the mechanized `SAL.SaceLocality`, `SAL.CompilerComplexity`, and
//! `models/sal_compiler_scheduler.qnt` specifications:
//! - Content keys depend strictly on `(symbol_id, body, contract_hash, sorted callee contracts)`.
//! - Body-only edits plan `work_set = {edited}` (O(1) locality, zero caller scan).
//! - Contract-changing edits (including additions/deletions) plan `edited` union direct callers.
//! - Cache hits reuse cached pass or rejection outcomes with zero re-parse / zero re-typecheck.

use crate::refs::symbol_refs;
use crate::validate::{ClosureEvent, choice_variant_names, expand_symbol_closure, ref_candidates};
use crate::{LANGUAGE, validate};
use sace_model::{Diagnostic, EdgeKind, Snapshot, SymbolId, SymbolVersion};
use sal_core::{Item, parse_item};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

fn sha256_u64_prefix(bytes: &[u8]) -> u64 {
    let digest = Sha256::digest(bytes);
    let mut head = [0u8; 8];
    head.copy_from_slice(&digest[..8]);
    u64::from_le_bytes(head)
}

fn compute_key_digest(
    symbol_id: &str,
    body: &str,
    contract_hash: &str,
    callee_contract_hashes: &[(SymbolId, String)],
) -> [u64; 2] {
    let mut h = Sha256::new();
    let push_str = |h: &mut Sha256, s: &str| {
        h.update((s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    h.update(b"SAL-SACE-KEY\0");
    push_str(&mut h, symbol_id);
    push_str(&mut h, body);
    push_str(&mut h, contract_hash);
    h.update((callee_contract_hashes.len() as u64).to_le_bytes());
    for (callee_id, callee_hash) in callee_contract_hashes {
        push_str(&mut h, callee_id);
        push_str(&mut h, callee_hash);
    }
    let digest = h.finalize();
    let (mut lo, mut hi) = ([0u8; 8], [0u8; 8]);
    lo.copy_from_slice(&digest[..8]);
    hi.copy_from_slice(&digest[8..16]);
    [u64::from_le_bytes(lo), u64::from_le_bytes(hi)]
}

fn live_contract_hash<'a>(snapshot: &'a Snapshot, id: &SymbolId) -> Option<&'a str> {
    snapshot
        .symbols
        .get(id)
        .filter(|sv| sv.alive && sv.language == LANGUAGE)
        .map(|sv| sv.contract.contract_hash.as_str())
}

// @sace-calls choice_variant_names
fn symbol_target_names(snapshot: &Snapshot, id: &SymbolId) -> Vec<String> {
    let Some(sv) = snapshot.symbols.get(id).filter(|sv| sv.language == LANGUAGE) else {
        return Vec::new();
    };
    let mut names = vec![sv.display_name.clone()];
    names.extend(choice_variant_names(sv));
    names
}

// @sace-calls symbol_refs
// @sace-calls ref_candidates
fn add_direct_callers(
    snapshot: &Snapshot,
    target_id: &SymbolId,
    target_names: &BTreeSet<String>,
    work_set: &mut BTreeSet<SymbolId>,
    next_frontier: &mut BTreeSet<SymbolId>,
) {
    for (caller_id, sv) in snapshot.live_symbols() {
        if sv.language != LANGUAGE || caller_id == target_id {
            continue;
        }
        let references_target = target_names.contains(sv.display_name.as_str())
            || sv.refs.iter().any(|e| {
                e.to == *target_id
                    || (e.kind == EdgeKind::Unresolved && target_names.contains(e.to.as_str()))
            });
        if !references_target {
            continue;
        }
        work_set.insert(caller_id.clone());

        let names_target = |item: &Item, name: &str| {
            ref_candidates(item.namespace_path(), name)
                .iter()
                .any(|c| target_names.contains(c))
        };
        let exposes_target = sv.namespace == "type"
            || match parse_item(&sv.body) {
                Ok(Item::Fn(f)) => {
                    let sig = Item::ExternFn(f.sig);
                    symbol_refs(&sig).iter().any(|r| names_target(&sig, &r.name))
                }
                Ok(item) => symbol_refs(&item).iter().any(|r| names_target(&item, &r.name)),
                Err(_) => sv.refs.iter().any(|e| {
                    (e.kind == EdgeKind::TypeRef && e.to == *target_id)
                        || (e.kind == EdgeKind::Unresolved && target_names.contains(e.to.as_str()))
                }),
            };
        if exposes_target {
            next_frontier.insert(caller_id.clone());
        }
    }
}

/// Enqueues the contract-exposed dependencies of `dep` (type definitions in full, function
/// signatures only) for transitive cache-key computation.
// @sace-calls symbol_refs
// @sace-calls ref_candidates
fn enqueue_exposed_deps(
    dep: &SymbolVersion,
    ids: &mut BTreeSet<SymbolId>,
    names: &mut BTreeSet<String>,
) {
    names.insert(dep.display_name.clone());
    let parsed = parse_item(&dep.body).ok().map(|item| {
        let item = match item {
            Item::Fn(f) => Item::ExternFn(f.sig),
            other => other,
        };
        symbol_refs(&item)
            .into_iter()
            .flat_map(|r| ref_candidates(item.namespace_path(), &r.name))
            .collect::<BTreeSet<String>>()
    });
    if let Some(exposed) = &parsed {
        names.extend(exposed.iter().cloned());
    }
    for e in &dep.refs {
        if dep.namespace == "type" || (parsed.is_none() && e.kind != EdgeKind::Calls) {
            if e.kind == EdgeKind::Unresolved {
                names.insert(e.to.clone());
            } else {
                ids.insert(e.to.clone());
            }
        }
    }
}

/// Deterministic content-addressed key for a single SAL symbol's validation inputs.
///
/// Mirrors `SAL.Sace.ContentKey`: two snapshots that agree on a symbol's body, contract,
/// and direct callee contracts produce bit-for-bit identical `ContentKey`s regardless of
/// import order, machine endianness, or process run.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ContentKey {
    pub symbol_id: SymbolId,
    pub body_hash: u64,
    pub contract_hash: String,
    pub callee_contract_hashes: Vec<(SymbolId, String)>,
    pub key_digest: [u64; 2],
}

/// Cumulative cache telemetry counters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    pub entries: usize,
}

/// Per-call validation report returned by [`SalValidationCache::validate_scoped_cached`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ScopedValidationReport {
    pub checked_count: usize,
    pub cache_hits: u64,
    pub cache_misses: u64,
}

/// Deterministic, pure-Rust, `Send + Sync` content-addressed validation cache (`SalStore` v1).
///
/// Both accepted (`Ok(())`) and rejected (`Err(Vec<Diagnostic>)`) outcomes are cached by
/// [`ContentKey`], matching `SAL.Sace.Cache`.
#[derive(Debug, Default, Clone)]
pub struct SalValidationCache {
    entries: BTreeMap<ContentKey, Result<(), Vec<Diagnostic>>>,
    hits: u64,
    misses: u64,
}

impl SalValidationCache {
    /// Create an empty validation cache with zeroed counters.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Snapshot cumulative hits, misses, and resident entry count.
    #[must_use]
    pub fn stats(&self) -> CacheStats {
        CacheStats {
            hits: self.hits,
            misses: self.misses,
            entries: self.entries.len(),
        }
    }

    /// Drop all cached entries and reset cumulative hit/miss counters.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.hits = 0;
        self.misses = 0;
    }

        /// Compute the canonical [`ContentKey`] for a live SAL symbol in `snapshot`.
    ///
    /// Walks the full transitive contract-exposed dependency closure (including choices
    /// referenced solely by unqualified variant name) so type and signature changes at
    /// arbitrary depth invalidate cached validation outcomes deterministically.
    /// Returns `None` if `symbol_id` is absent, deleted (`!alive`), or not a SAL symbol.
    #[must_use]
    // @sace-calls symbol_refs
    // @sace-calls expand_symbol_closure
    // @sace-calls enqueue_exposed_deps
    // @sace-calls sha256_u64_prefix
    // @sace-calls compute_key_digest
    pub fn compute_key(&self, snapshot: &Snapshot, symbol_id: &SymbolId) -> Option<ContentKey> {
        let sv = snapshot
            .symbols
            .get(symbol_id)
            .filter(|s| s.alive && s.language == LANGUAGE)?;

        let mut callees: BTreeMap<SymbolId, String> = BTreeMap::new();
        let mut visited_ids: BTreeSet<SymbolId> = BTreeSet::from([symbol_id.clone()]);
        let mut frontier_ids: BTreeSet<SymbolId> = BTreeSet::new();
        let mut frontier_names: BTreeSet<String> = BTreeSet::from([sv.display_name.clone()]);
        for e in &sv.refs {
            if e.kind == EdgeKind::Unresolved {
                frontier_names.insert(e.to.clone());
            } else {
                frontier_ids.insert(e.to.clone());
            }
        }
        if let Ok(item) = parse_item(&sv.body) {
            frontier_names.extend(
                symbol_refs(&item)
                    .into_iter()
                    .flat_map(|r| ref_candidates(item.namespace_path(), &r.name)),
            );
        }

        expand_symbol_closure(
            snapshot,
            &mut visited_ids,
            (frontier_ids, frontier_names),
            |event| match event {
                ClosureEvent::Live(dep_id, dep_sv, next_ids, next_names) => {
                    callees.insert(dep_id.clone(), dep_sv.contract.contract_hash.clone());
                    enqueue_exposed_deps(dep_sv, next_ids, next_names);
                }
                ClosureEvent::MissingId(missing_id) => {
                    callees.insert(missing_id, "<missing>".to_string());
                }
                ClosureEvent::UnresolvedName(unresolved_name) => {
                    callees.insert(unresolved_name, "<unresolved>".to_string());
                }
            },
        );

        let callee_contract_hashes: Vec<(SymbolId, String)> = callees.into_iter().collect();
        let body_hash = sha256_u64_prefix(sv.body.as_bytes());
        let key_digest = compute_key_digest(
            symbol_id,
            &sv.body,
            &sv.contract.contract_hash,
            &callee_contract_hashes,
        );
        Some(ContentKey {
            symbol_id: symbol_id.clone(),
            body_hash,
            contract_hash: sv.contract.contract_hash.clone(),
            callee_contract_hashes,
            key_digest,
        })
    }

    /// Validate `to_check` against `overlay_snapshot`, reusing cached outcomes on [`ContentKey`] hits.
    ///
    /// Cache hits perform zero re-parse and zero re-typecheck. Cache misses validate each missed
    /// symbol via `validate::check_scoped_snapshot` and store its pass or rejection result.
    ///
    /// # Errors
    ///
    /// Returns all diagnostics from any symbol in `to_check` that failed validation (whether
    /// retrieved from cache or freshly checked).
    pub fn validate_scoped_cached(
        &mut self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<ScopedValidationReport, Vec<Diagnostic>> {
        let mut checked_count: usize = 0;
        let mut cache_hits: u64 = 0;
        let mut cache_misses: u64 = 0;
        let mut diags: Vec<Diagnostic> = Vec::new();

        for sym_id in to_check {
            let Some(key) = self.compute_key(overlay_snapshot, sym_id) else {
                continue;
            };
            checked_count += 1;

            if let Some(cached) = self.entries.get(&key) {
                self.hits += 1;
                cache_hits += 1;
                if let Err(cached_diags) = cached {
                    diags.extend(cached_diags.iter().cloned());
                }
                continue;
            }

            let mut single = BTreeSet::new();
            single.insert(sym_id.clone());
            let outcome = validate::check_scoped_snapshot(overlay_snapshot, &single);
            self.misses += 1;
            cache_misses += 1;
            if let Err(fresh_diags) = &outcome {
                diags.extend(fresh_diags.iter().cloned());
            }
            self.entries.insert(key, outcome);
        }

        if diags.is_empty() {
            Ok(ScopedValidationReport {
                checked_count,
                cache_hits,
                cache_misses,
            })
        } else {
            Err(diags)
        }
    }
}

/// Plan the exact incremental validation work set for a set of edited symbols.
///
/// Includes `edited` plus the transitive contract-exposed reverse-dependency closure for every
/// edited symbol whose live contract hash changed (including additions, deletions, and renames).
#[must_use]
// @sace-calls symbol_target_names
// @sace-calls add_direct_callers
pub fn plan_work_set(
    old_snapshot: &Snapshot,
    new_snapshot: &Snapshot,
    edited: &BTreeSet<SymbolId>,
) -> BTreeSet<SymbolId> {
    let mut work_set: BTreeSet<SymbolId> = edited.clone();
    let mut frontier: BTreeSet<SymbolId> = edited
        .iter()
        .filter(|id| live_contract_hash(old_snapshot, id) != live_contract_hash(new_snapshot, id))
        .cloned()
        .collect();
    let mut propagated: BTreeSet<SymbolId> = BTreeSet::new();

    while !frontier.is_empty() {
        let mut next_frontier = BTreeSet::new();
        for target_id in frontier {
            if !propagated.insert(target_id.clone()) {
                continue;
            }
            let new_names = symbol_target_names(new_snapshot, &target_id);
            let old_names = symbol_target_names(old_snapshot, &target_id);
            let changed_names = new_names != old_names;
            let target_names: BTreeSet<String> =
                new_names.into_iter().chain(old_names).collect();

            add_direct_callers(
                new_snapshot,
                &target_id,
                &target_names,
                &mut work_set,
                &mut next_frontier,
            );
            if live_contract_hash(new_snapshot, &target_id).is_none() || changed_names {
                add_direct_callers(
                    old_snapshot,
                    &target_id,
                    &target_names,
                    &mut work_set,
                    &mut next_frontier,
                );
            }
        }
        frontier = next_frontier;
    }

    work_set
}
