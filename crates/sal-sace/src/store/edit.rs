//! Atomic `EditBatch` staging, edge re-analysis, scoped validation, and exact reverse-caller
//! index maintenance (`IndexExact`) for [`super::SalStore`].

use super::types::{EditBatch, StoreError, SymbolEdit};
use super::SalStore;
use crate::manifest::{insert_manifest_into_snapshot, manifest_symbol_id, parse_manifest_symbol};
use crate::validate::choice_variant_names;
use crate::{LANGUAGE, SalAdapter, plan_work_set};
use sace_engine::LanguageAdapter;
use sace_model::{Container, ContainerId, EdgeKind, Snapshot, SymbolId, SymbolVersion};
use std::collections::{BTreeMap, BTreeSet};

/// Build the full exact reverse-caller index (`target -> sorted direct callers`) from `snapshot`.
pub(super) fn build_reverse_callers(snapshot: &Snapshot) -> BTreeMap<SymbolId, BTreeSet<SymbolId>> {
    let mut callers: BTreeMap<SymbolId, BTreeSet<SymbolId>> = BTreeMap::new();
    for (caller_id, sv) in snapshot.live_symbols() {
        for edge in &sv.refs {
            if edge.kind != EdgeKind::Unresolved && edge.to != *caller_id {
                callers
                    .entry(edge.to.clone())
                    .or_default()
                    .insert(caller_id.clone());
            }
        }
    }
    callers
}

/// Incrementally update `callers` for all symbols in `affected` so `IndexExact` holds after commit.
fn update_reverse_callers(
    old_snapshot: &Snapshot,
    new_snapshot: &Snapshot,
    callers: &mut BTreeMap<SymbolId, BTreeSet<SymbolId>>,
    affected: &BTreeSet<SymbolId>,
) {
    for caller_id in affected {
        if let Some(old_sv) = old_snapshot.symbols.get(caller_id).filter(|sv| sv.alive) {
            for edge in &old_sv.refs {
                if edge.kind != EdgeKind::Unresolved && edge.to != *caller_id {
                    let remove_entry = callers.get_mut(&edge.to).is_some_and(|set| {
                        set.remove(caller_id);
                        set.is_empty()
                    });
                    if remove_entry {
                        callers.remove(&edge.to);
                    }
                }
            }
        }
        if let Some(new_sv) = new_snapshot.symbols.get(caller_id).filter(|sv| sv.alive) {
            for edge in &new_sv.refs {
                if edge.kind != EdgeKind::Unresolved && edge.to != *caller_id {
                    callers
                        .entry(edge.to.clone())
                        .or_default()
                        .insert(caller_id.clone());
                }
            }
        }
    }
}

fn stage_sal_upsert(
    candidate: &mut Snapshot,
    symbol_id: SymbolId,
    container_id: ContainerId,
    body: String,
    extra_use_containers: &mut BTreeSet<ContainerId>,
) -> Result<(), StoreError> {
    let adapter = SalAdapter::new();
    let parsed = adapter
        .parse_symbol(&body)
        .map_err(|message| StoreError::ParseFailed {
            symbol_id: symbol_id.clone(),
            message,
        })?;
    if !parsed.ok {
        let message = parsed.syntax_error.map_or_else(
            || "syntax error".to_string(),
            |e| format!("line {}: {}", e.line, e.message),
        );
        return Err(StoreError::ParseFailed { symbol_id, message });
    }
    let kind = parsed.kind.unwrap_or_default();
    let namespace = parsed.namespace.unwrap_or_default();
    let display_name = parsed.display_name.unwrap_or_default();
    let expected_id = if kind == "use" {
        if symbol_id.starts_with("sal:use:") {
            symbol_id.clone()
        } else {
            let path = container_id.strip_prefix("ctr:").unwrap_or(&container_id);
            format!("sal:use:{path}:{display_name}")
        }
    } else {
        format!("sal:{namespace}:{display_name}")
    };
    if symbol_id != expected_id {
        return Err(StoreError::SymbolIdMismatch {
            expected: expected_id,
            actual: symbol_id,
        });
    }

    let prev_info = candidate
        .symbols
        .get(&symbol_id)
        .map(|prev| (prev.container_id.clone(), prev.kind.clone(), prev.order_rank, prev.sym_ver));
    if let Some((old_ctr_id, old_kind, _, _)) = &prev_info {
        if old_kind == "use" {
            extra_use_containers.insert(old_ctr_id.clone());
        }
        if old_ctr_id != &container_id
            && let Some(old_ctr) = candidate.containers.get_mut(old_ctr_id)
        {
            old_ctr.members.retain(|m| m != &symbol_id);
            old_ctr.rehash();
        }
    }

    let path_meta = container_id
        .strip_prefix("ctr:")
        .unwrap_or(container_id.as_str());
    let container = candidate
        .containers
        .entry(container_id.clone())
        .or_insert_with(|| Container::new(&container_id, LANGUAGE, "module", path_meta, false));
    if !container.members.contains(&symbol_id) {
        container.members.push(symbol_id.clone());
    }
    let default_rank = u64::try_from(container.members.len()).unwrap_or(u64::MAX);
    container.rehash();

    let (order_rank, sym_ver) = match prev_info {
        Some((old_ctr_id, _, prev_rank, prev_ver)) if old_ctr_id == container_id => {
            (prev_rank, prev_ver.saturating_add(1))
        }
        Some((_, _, _, prev_ver)) => (default_rank, prev_ver.saturating_add(1)),
        None => (default_rank, 0),
    };

    let mut sv = SymbolVersion {
        symbol_id: symbol_id.clone(),
        alive: true,
        language: LANGUAGE.to_string(),
        kind,
        display_name,
        namespace,
        container_id,
        parent_id: None,
        visibility: parsed.visibility.unwrap_or_else(|| "pub".to_string()),
        body,
        doc: parsed.doc.unwrap_or_default(),
        contract: parsed.contract.ok_or_else(|| StoreError::ParseFailed {
            symbol_id: symbol_id.clone(),
            message: "missing contract".to_string(),
        })?,
        refs: BTreeSet::new(),
        order_rank,
        body_hash: String::new(),
        version_hash: String::new(),
        body_commit: String::new(),
        meta_commit: String::new(),
        last_commit: String::new(),
        sym_ver,
        source_line: None,
    };
    sv.rehash();
    candidate.symbols.insert(symbol_id, sv);
    Ok(())
}

fn stage_manifest_upsert(
    candidate: &mut Snapshot,
    symbol_id: SymbolId,
    body: &str,
) -> Result<(), StoreError> {
    let manifest = parse_manifest_symbol(body).map_err(StoreError::ManifestError)?;
    let expected = manifest_symbol_id(&manifest.package_name);
    if symbol_id != expected {
        return Err(StoreError::SymbolIdMismatch {
            expected,
            actual: symbol_id,
        });
    }
    insert_manifest_into_snapshot(candidate, &manifest).map_err(StoreError::ManifestError)?;
    Ok(())
}

fn stage_delete(candidate: &mut Snapshot, symbol_id: &SymbolId) -> Result<(), StoreError> {
    let sv = candidate
        .symbols
        .get_mut(symbol_id)
        .filter(|sv| sv.alive)
        .ok_or_else(|| StoreError::SymbolNotFound(symbol_id.clone()))?;
    sv.alive = false;
    sv.refs.clear();
    sv.sym_ver = sv.sym_ver.saturating_add(1);
    sv.rehash();
    Ok(())
}

fn trailing_name(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

// @sace-calls choice_variant_names
// @sace-calls trailing_name
fn collect_shadowed_targets(
    old_snapshot: &Snapshot,
    candidate: &Snapshot,
    touched_tails: &BTreeSet<String>,
) -> BTreeSet<SymbolId> {
    let mut shadowed = BTreeSet::new();
    if touched_tails.is_empty() {
        return shadowed;
    }
    for snapshot in [old_snapshot, candidate] {
        for (tid, tsv) in snapshot.live_symbols() {
            if tsv.language != LANGUAGE || tsv.kind == "use" {
                continue;
            }
            let matches_name = touched_tails.contains(trailing_name(&tsv.display_name));
            let matches_variant = choice_variant_names(tsv)
                .iter()
                .any(|v| touched_tails.contains(trailing_name(v)));
            if matches_name || matches_variant {
                shadowed.insert(tid.clone());
            }
        }
    }
    shadowed
}

// @sace-calls choice_variant_names
// @sace-calls trailing_name
// @sace-calls collect_shadowed_targets
fn reanalyze_affected_edges(
    old_snapshot: &Snapshot,
    candidate: &mut Snapshot,
    touched_sal: &BTreeSet<SymbolId>,
    deleted_ids: &BTreeSet<SymbolId>,
    extra_use_containers: &BTreeSet<ContainerId>,
) -> Result<BTreeSet<SymbolId>, StoreError> {
    let mut touched_names: BTreeSet<String> = BTreeSet::new();
    let mut touched_tails: BTreeSet<String> = BTreeSet::new();
    let mut use_containers: BTreeSet<ContainerId> = extra_use_containers.clone();
    let mut contract_changed_ids: BTreeSet<SymbolId> = BTreeSet::new();

    for id in touched_sal {
        let old_sv = old_snapshot.symbols.get(id);
        let new_sv = candidate.symbols.get(id);
        for sv in old_sv.into_iter().chain(new_sv) {
            if sv.kind == "use" {
                use_containers.insert(sv.container_id.clone());
            }
            if sv.alive {
                touched_names.insert(sv.display_name.clone());
                touched_tails.insert(trailing_name(&sv.display_name).to_string());
                for variant in choice_variant_names(sv) {
                    touched_tails.insert(trailing_name(&variant).to_string());
                    touched_names.insert(variant);
                }
            }
        }
        if let (Some(prev), Some(curr)) = (old_sv, new_sv)
            && (prev.contract.contract_hash != curr.contract.contract_hash
                || matches!(prev.kind.as_str(), "choice" | "must_choice" | "flags")
                || matches!(curr.kind.as_str(), "choice" | "must_choice" | "flags"))
        {
            contract_changed_ids.insert(id.clone());
        }
    }

    let shadowed_targets = collect_shadowed_targets(old_snapshot, candidate, &touched_tails);

    let mut to_reanalyze: BTreeSet<SymbolId> = touched_sal
        .iter()
        .filter(|id| candidate.symbols.get(*id).is_some_and(|sv| sv.alive))
        .cloned()
        .collect();
    for (id, sv) in candidate.live_symbols() {
        if sv.language != LANGUAGE {
            continue;
        }
        let in_use_ctr = use_containers.contains(&sv.container_id);
        let refs_deleted = sv
            .refs
            .iter()
            .any(|e| e.kind != EdgeKind::Unresolved && deleted_ids.contains(&e.to));
        let resolves_new = !touched_tails.is_empty()
            && sv.refs.iter().any(|e| {
                e.kind == EdgeKind::Unresolved
                    && (touched_names.contains(&e.to)
                        || touched_tails.contains(trailing_name(&e.to)))
            });
        let shadows_target = !shadowed_targets.is_empty()
            && sv
                .refs
                .iter()
                .any(|e| e.kind != EdgeKind::Unresolved && shadowed_targets.contains(&e.to));
        let callee_contract_changed = !contract_changed_ids.is_empty()
            && sv
                .refs
                .iter()
                .any(|e| e.kind != EdgeKind::Unresolved && contract_changed_ids.contains(&e.to));
        if in_use_ctr || refs_deleted || resolves_new || shadows_target || callee_contract_changed {
            to_reanalyze.insert(id.clone());
        }
    }

    let adapter = SalAdapter::new();
    let views: Vec<SymbolVersion> = to_reanalyze
        .iter()
        .filter_map(|id| candidate.symbols.get(id).cloned())
        .collect();
    for view in views {
        let (refs, contract) =
            adapter
                .analyze_symbol(candidate, &view)
                .map_err(|message| StoreError::ParseFailed {
                    symbol_id: view.symbol_id.clone(),
                    message,
                })?;
        if let Some(sv) = candidate.symbols.get_mut(&view.symbol_id) {
            sv.refs = refs;
            sv.contract = contract;
            sv.rehash();
        }
    }
    Ok(to_reanalyze)
}

/// Atomically stage, edge-analyze, scoped-validate, and commit `batch` to `store`.
// @sace-calls stage_sal_upsert
// @sace-calls stage_manifest_upsert
// @sace-calls stage_delete
// @sace-calls reanalyze_affected_edges
// @sace-calls update_reverse_callers
pub(super) fn apply_edit_batch(store: &mut SalStore, batch: EditBatch) -> Result<u64, StoreError> {
    if batch.edits.is_empty() {
        return Err(StoreError::EmptyBatch);
    }
    let next_rev = store.rev.checked_add(1).ok_or_else(|| {
        StoreError::ArchiveFormatError("store revision overflow at u64::MAX".to_string())
    })?;

    let mut candidate = store.snapshot.clone();
    let mut touched_all = BTreeSet::new();
    let mut touched_sal = BTreeSet::new();
    let mut deleted_ids = BTreeSet::new();
    let mut extra_use_containers = BTreeSet::new();

    for edit in batch.edits {
        match edit {
            SymbolEdit::Upsert {
                symbol_id,
                container_id,
                body,
            } => {
                touched_all.insert(symbol_id.clone());
                touched_sal.insert(symbol_id.clone());
                stage_sal_upsert(
                    &mut candidate,
                    symbol_id,
                    container_id,
                    body,
                    &mut extra_use_containers,
                )?;
            }
            SymbolEdit::UpsertManifest { symbol_id, body } => {
                touched_all.insert(symbol_id.clone());
                stage_manifest_upsert(&mut candidate, symbol_id, &body)?;
            }
            SymbolEdit::Delete { symbol_id } => {
                let was_sal = candidate
                    .symbols
                    .get(&symbol_id)
                    .is_some_and(|sv| sv.language == LANGUAGE);
                stage_delete(&mut candidate, &symbol_id)?;
                touched_all.insert(symbol_id.clone());
                deleted_ids.insert(symbol_id.clone());
                if was_sal {
                    touched_sal.insert(symbol_id);
                }
            }
        }
    }

    let reanalyzed = reanalyze_affected_edges(
        &store.snapshot,
        &mut candidate,
        &touched_sal,
        &deleted_ids,
        &extra_use_containers,
    )?;
    let mut work_set = plan_work_set(&store.snapshot, &candidate, &touched_sal);
    work_set.extend(reanalyzed.iter().cloned());
    if !work_set.is_empty() {
        SalAdapter::new()
            .validate_scoped(&candidate, &work_set)
            .map_err(StoreError::ValidationFailed)?;
    }

    let derived_contracts =
        SalAdapter::symbol_contracts(&candidate).map_err(|message| StoreError::ParseFailed {
            symbol_id: "<commit>".to_string(),
            message,
        })?;

    let mut edge_diff_ids = reanalyzed;
    edge_diff_ids.extend(deleted_ids);
    update_reverse_callers(
        &store.snapshot,
        &candidate,
        &mut store.reverse_callers,
        &edge_diff_ids,
    );

    store.snapshot = candidate;
    store.derived_contracts = derived_contracts;
    store.rev = next_rev;
    store.rev_log.insert(next_rev, touched_all);
    Ok(next_rev)
}
