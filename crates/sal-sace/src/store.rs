//! `SalStore` v1 (`protocol_version = 1`) — deterministic 6-operation symbol store
//! backed by a SACE [`Snapshot`], revision log, exact reverse-caller index (`IndexExact`),
//! content-addressed artifact table, and offline `.salstore` archives.

mod archive;
mod edit;
pub(crate) mod types;

pub use types::{
    ARCHIVE_FORMAT, ArtifactKind, CompiledBlob, EditBatch, PROTOCOL_VERSION, PackageCertificate,
    StoreError, SymbolEdit, SymbolRecord,
};

use crate::{LANGUAGE, SalAdapter};
use sace_engine::LanguageAdapter;
use sace_model::{ContainerId, Contract, EdgeKind, ProjectedContainer, Snapshot, SymbolId};
use sal_core::{SymbolContract, parse_item};
use std::collections::{BTreeMap, BTreeSet};

/// Deterministic `SalStore` v1 (`protocol_version = 1`) backed by a SACE [`Snapshot`].
#[derive(Debug, Default, Clone)]
pub struct SalStore {
    pub(super) snapshot: Snapshot,
    pub(super) rev: u64,
    pub(super) rev_log: BTreeMap<u64, BTreeSet<SymbolId>>,
    pub(super) artifacts: BTreeMap<String, CompiledBlob>,
    pub(super) reverse_callers: BTreeMap<SymbolId, BTreeSet<SymbolId>>,
    pub(super) derived_contracts: BTreeMap<SymbolId, SymbolContract>,
}

impl SalStore {
    /// Create an empty `SalStore` at revision `0`.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Build a `SalStore` from an existing SACE [`Snapshot`] at revision `0`.
    ///
    /// # Errors
    ///
    /// Returns [`StoreError::ParseFailed`] if any live SAL symbol in `snapshot` cannot be parsed.
    // @sace-calls from_parts
    pub fn from_snapshot(snapshot: Snapshot) -> Result<Self, StoreError> {
        Self::from_parts(snapshot, 0, BTreeMap::new(), BTreeMap::new())
    }

    /// Import a single `.sal` source string into a fresh `SalStore`.
    ///
    /// # Errors
    ///
    /// Returns [`StoreError::ParseFailed`] if `src` fails to parse or import.
    // @sace-calls from_snapshot
    pub fn from_source(path_meta: &str, src: &str) -> Result<Self, StoreError> {
        let snap = SalAdapter::import_source(path_meta, src).map_err(|message| {
            StoreError::ParseFailed {
                symbol_id: path_meta.to_string(),
                message,
            }
        })?;
        Self::from_snapshot(snap)
    }

    /// Import multiple `(rel_path -> source)` `.sal` files into a fresh `SalStore`.
    ///
    /// # Errors
    ///
    /// Returns [`StoreError::ParseFailed`] if any source fails to parse or import.
    // @sace-calls from_snapshot
    pub fn from_map(files: &BTreeMap<String, String>) -> Result<Self, StoreError> {
        let snap = SalAdapter::import_map(files).map_err(|message| StoreError::ParseFailed {
            symbol_id: "<import_map>".to_string(),
            message,
        })?;
        Self::from_snapshot(snap)
    }

    // @sace-calls build_reverse_callers
    pub(super) fn from_parts(
        snapshot: Snapshot,
        rev: u64,
        rev_log: BTreeMap<u64, BTreeSet<SymbolId>>,
        artifacts: BTreeMap<String, CompiledBlob>,
    ) -> Result<Self, StoreError> {
        let derived_contracts =
            SalAdapter::symbol_contracts(&snapshot).map_err(|message| StoreError::ParseFailed {
                symbol_id: "<snapshot>".to_string(),
                message,
            })?;
        let reverse_callers = edit::build_reverse_callers(&snapshot);
        Ok(Self {
            snapshot,
            rev,
            rev_log,
            artifacts,
            reverse_callers,
            derived_contracts,
        })
    }

    /// Current monotonic store revision number.
    #[must_use]
    pub const fn rev(&self) -> u64 {
        self.rev
    }

    /// Borrow the underlying SACE [`Snapshot`].
    #[must_use]
    pub const fn snapshot(&self) -> &Snapshot {
        &self.snapshot
    }

    /// Insert a content-addressed artifact after verifying its content key, SHA-256 digest,
    /// and certificate binding.
    ///
    /// # Errors
    ///
    /// Returns [`StoreError::ArchiveFormatError`] if `blob.content_key` is empty, or
    /// [`StoreError::IntegrityMismatch`] if the SHA-256 digest or certificate `content_key` fails.
    // @sace-calls validate_artifact_blob
    pub fn put_artifact(&mut self, blob: CompiledBlob) -> Result<(), StoreError> {
        types::validate_artifact_blob(&blob)?;
        self.artifacts.insert(blob.content_key.clone(), blob);
        Ok(())
    }

    /// Project a container in this store back to comment-preserving `.sal` source text.
    ///
    /// # Errors
    ///
    /// Returns an error if `container_id` does not exist in the store snapshot.
    pub fn project_container(
        &self,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        SalAdapter::new().project_container(&self.snapshot, container_id)
    }

    /// `SalStore` v1 op 1: read identity, contract, parsed body, outgoing `SymId` edges, and
    /// derived `resource_facts`/`target_compat` for a live symbol.
    #[must_use]
    pub fn get_symbol(&self, sym_id: &SymbolId) -> Option<SymbolRecord> {
        let sv = self.snapshot.symbols.get(sym_id).filter(|sv| sv.alive)?;
        let parsed_body = if sv.language == LANGUAGE {
            parse_item(&sv.body).ok()
        } else {
            None
        };
        let outgoing_edges: Vec<SymbolId> = sv
            .refs
            .iter()
            .filter(|e| e.kind != EdgeKind::Unresolved)
            .map(|e| e.to.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let (resource_facts, target_compat) =
            self.derived_contracts
                .get(sym_id)
                .map_or((None, BTreeMap::new()), |sc| {
                    (sc.resource_facts.clone(), sc.target_compat.clone())
                });
        Some(SymbolRecord {
            symbol_id: sv.symbol_id.clone(),
            kind: sv.kind.clone(),
            namespace: sv.namespace.clone(),
            display_name: sv.display_name.clone(),
            container_id: sv.container_id.clone(),
            visibility: sv.visibility.clone(),
            contract: sv.contract.clone(),
            body: sv.body.clone(),
            parsed_body,
            doc: sv.doc.clone(),
            outgoing_edges,
            resource_facts,
            target_compat,
        })
    }

    /// `SalStore` v1 op 2: read boundary [`Contract`] metadata only.
    #[must_use]
    pub fn get_contract(&self, sym_id: &SymbolId) -> Option<Contract> {
        self.snapshot
            .symbols
            .get(sym_id)
            .filter(|sv| sv.alive)
            .map(|sv| sv.contract.clone())
    }

    /// `SalStore` v1 op 3: read exact sorted incoming caller IDs (`IndexExact`).
    #[must_use]
    pub fn get_callers(&self, sym_id: &SymbolId) -> Vec<SymbolId> {
        self.reverse_callers
            .get(sym_id)
            .map(|set| set.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// `SalStore` v1 op 4: read a content-addressed compiled blob or signed package certificate.
    #[must_use]
    pub fn get_artifact(&self, content_key: &str) -> Option<&CompiledBlob> {
        self.artifacts.get(content_key)
    }

    /// `SalStore` v1 op 5: read exact sorted symbol IDs modified in revisions strictly after `rev`.
    #[must_use]
    pub fn changed_since(&self, rev: u64) -> Vec<SymbolId> {
        let mut changed = BTreeSet::new();
        for (&entry_rev, ids) in &self.rev_log {
            if entry_rev > rev {
                changed.extend(ids.iter().cloned());
            }
        }
        changed.into_iter().collect()
    }

    /// `SalStore` v1 op 6: atomically apply a batch of symbol edits, validate via
    /// [`SalAdapter::validate_scoped`], maintain incoming/outgoing edges, bump `rev`, and record
    /// changed symbol IDs. Rolls back completely on any parse, manifest, or validation error.
    ///
    /// # Errors
    ///
    /// Returns [`StoreError`] without mutating the store if the batch is empty, any edit fails
    /// parsing/manifest validation, or scoped semantic validation fails.
    // @sace-calls apply_edit_batch
    pub fn apply_edit(&mut self, batch: EditBatch) -> Result<u64, StoreError> {
        edit::apply_edit_batch(self, batch)
    }

    /// Export the store to a deterministic sorted JSON `.salstore` archive (`protocol_version = 1`).
    ///
    /// # Errors
    ///
    /// Returns [`StoreError::ArchiveFormatError`] if serialization fails.
    // @sace-calls encode_archive
    pub fn export_archive(&self) -> Result<String, StoreError> {
        archive::encode_archive(self)
    }

    /// Import a `.salstore` archive (`protocol_version = 1`), failing closed on unsupported
    /// protocol versions or corrupted/mismatched digests.
    ///
    /// # Errors
    ///
    /// Returns [`StoreError::UnsupportedProtocolVersion`], [`StoreError::IntegrityMismatch`],
    /// [`StoreError::ArchiveFormatError`], or [`StoreError::ParseFailed`] on invalid archives.
    // @sace-calls decode_archive
    pub fn import_archive(json: &str) -> Result<Self, StoreError> {
        archive::decode_archive(json)
    }
}
