//! Deterministic sorted JSON offline `.salstore` archive codec (`protocol_version = 1`).
//!
//! Guarantees:
//! - Deterministic key-sorted JSON output (`BTreeMap` / `BTreeSet` everywhere).
//! - Domain-separated SHA-256 payload digest (`"SALSTORE-V1\0" || canonical_payload_json`).
//! - Fail-closed version check (`protocol_version == 1`), unknown-field & duplicate-key rejection,
//!   digest check, artifact & certificate binding check, and full per-symbol metadata, container,
//!   contract, and analyzed-edge verification on import.
//! - Derived `resource_facts`, `target_compat`, and exact reverse-caller indices are always
//!   recomputed locally on import rather than trusted from the archive.

use super::types::{
    ARCHIVE_FORMAT, CompiledBlob, PROTOCOL_VERSION, StoreError, deserialize_unique_map,
    sha256_hex_with_prefix, validate_artifact_blob,
};
use super::SalStore;
use crate::manifest::{
    MANIFEST_LANGUAGE, manifest_container_id, manifest_contract, manifest_symbol_id,
    parse_manifest_symbol,
};
use crate::validate::visibility_label;
use crate::{LANGUAGE, SalAdapter};
use sace_engine::LanguageAdapter;
use sace_model::{Container, ContainerId, Contract, Snapshot, SymbolId, SymbolVersion};
use sal_core::{extract_contract, parse_item};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

const ARCHIVE_DOMAIN_SEP: &[u8] = b"SALSTORE-V1\0";

#[derive(Debug, Deserialize)]
struct ArchiveHeader {
    protocol_version: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ArchivePayload {
    format: String,
    rev: u64,
    #[serde(deserialize_with = "deserialize_unique_map")]
    symbols: BTreeMap<SymbolId, SymbolVersion>,
    #[serde(deserialize_with = "deserialize_unique_map")]
    containers: BTreeMap<ContainerId, Container>,
    #[serde(deserialize_with = "deserialize_unique_map")]
    rev_log: BTreeMap<u64, BTreeSet<SymbolId>>,
    #[serde(deserialize_with = "deserialize_unique_map")]
    artifacts: BTreeMap<String, CompiledBlob>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ArchiveEnvelope {
    protocol_version: u32,
    payload_sha256: String,
    payload: ArchivePayload,
}

// @sace-calls validate_artifact_blob
fn verify_archive_artifacts(artifacts: &BTreeMap<String, CompiledBlob>) -> Result<(), StoreError> {
    for (key, blob) in artifacts {
        validate_artifact_blob(blob)?;
        if key != &blob.content_key {
            return Err(StoreError::ArchiveFormatError(format!(
                "artifact table key `{key}` does not match blob content_key `{}`",
                blob.content_key
            )));
        }
    }
    Ok(())
}

fn verify_archive_containers(snapshot: &Snapshot) -> Result<(), StoreError> {
    for (ctr_id, ctr) in &snapshot.containers {
        if ctr.container_id != *ctr_id {
            return Err(StoreError::ArchiveFormatError(format!(
                "container table key `{ctr_id}` does not match container id `{}`",
                ctr.container_id
            )));
        }
        if ctr.language != LANGUAGE && ctr.language != MANIFEST_LANGUAGE {
            return Err(StoreError::ArchiveFormatError(format!(
                "container `{ctr_id}` has unsupported language `{}`",
                ctr.language
            )));
        }
        for member_id in &ctr.members {
            let Some(sv) = snapshot.symbols.get(member_id) else {
                return Err(StoreError::ArchiveFormatError(format!(
                    "container `{ctr_id}` lists missing member `{member_id}`"
                )));
            };
            if sv.alive && sv.container_id != *ctr_id {
                return Err(StoreError::ArchiveFormatError(format!(
                    "container `{ctr_id}` lists live symbol `{member_id}` whose container_id is `{}`",
                    sv.container_id
                )));
            }
        }
    }
    Ok(())
}

fn verify_sal_symbol(sym_id: &SymbolId, sv: &SymbolVersion) -> Result<(), StoreError> {
    let item = parse_item(&sv.body).map_err(|e| StoreError::ParseFailed {
        symbol_id: sym_id.clone(),
        message: e.to_string(),
    })?;
    let expected_kind = item.kind_name();
    let expected_name = item.qualified_name();
    let expected_ns = item.namespace();
    let expected_vis = visibility_label(&item);
    if sv.kind != expected_kind
        || sv.display_name != expected_name
        || sv.namespace != expected_ns
        || sv.visibility != expected_vis
    {
        return Err(StoreError::ArchiveFormatError(format!(
            "symbol `{sym_id}` metadata does not match parsed SAL item"
        )));
    }
    let valid_id = if expected_kind == "use" {
        sv.symbol_id.starts_with("sal:use:")
    } else {
        sv.symbol_id == format!("sal:{expected_ns}:{expected_name}")
    };
    if !valid_id {
        return Err(StoreError::ArchiveFormatError(format!(
            "symbol `{sym_id}` id does not match parsed SAL item `{expected_ns}:{expected_name}`"
        )));
    }
    let expected = Contract::new(LANGUAGE, extract_contract(&item).surface);
    if sv.contract.contract_hash != expected.contract_hash || sv.contract.surface != expected.surface {
        return Err(StoreError::IntegrityMismatch {
            expected: expected.contract_hash,
            actual: sv.contract.contract_hash.clone(),
        });
    }
    Ok(())
}

fn verify_manifest_symbol(sym_id: &SymbolId, sv: &SymbolVersion) -> Result<(), StoreError> {
    let manifest = parse_manifest_symbol(&sv.body).map_err(StoreError::ManifestError)?;
    let expected_id = manifest_symbol_id(&manifest.package_name);
    let expected_ctr = manifest_container_id(&manifest.package_name);
    if sv.symbol_id != expected_id
        || sv.container_id != expected_ctr
        || sv.kind != "manifest"
        || sv.namespace != "manifest"
        || sv.display_name != manifest.package_name
        || sv.visibility != "pub"
    {
        return Err(StoreError::ArchiveFormatError(format!(
            "manifest symbol `{sym_id}` metadata does not match manifest `{}`",
            manifest.package_name
        )));
    }
    if !sv.refs.is_empty() {
        return Err(StoreError::ArchiveFormatError(format!(
            "manifest symbol `{sym_id}` must not declare refs"
        )));
    }
    let expected = manifest_contract(&manifest).map_err(StoreError::ManifestError)?;
    if sv.contract.contract_hash != expected.contract_hash || sv.contract.surface != expected.surface {
        return Err(StoreError::IntegrityMismatch {
            expected: expected.contract_hash,
            actual: sv.contract.contract_hash.clone(),
        });
    }
    Ok(())
}

// @sace-calls verify_archive_containers
// @sace-calls verify_sal_symbol
// @sace-calls verify_manifest_symbol
fn verify_archive_symbols(snapshot: &Snapshot) -> Result<(), StoreError> {
    verify_archive_containers(snapshot)?;
    for (sym_id, sv) in &snapshot.symbols {
        if sv.symbol_id != *sym_id {
            return Err(StoreError::SymbolIdMismatch {
                expected: sym_id.clone(),
                actual: sv.symbol_id.clone(),
            });
        }
        if sv.language != LANGUAGE && sv.language != MANIFEST_LANGUAGE {
            return Err(StoreError::ArchiveFormatError(format!(
                "symbol `{sym_id}` has unsupported language `{}`",
                sv.language
            )));
        }
        let mut rehashed = sv.clone();
        rehashed.rehash();
        if sv.body_hash != rehashed.body_hash {
            return Err(StoreError::IntegrityMismatch {
                expected: rehashed.body_hash,
                actual: sv.body_hash.clone(),
            });
        }
        if !sv.alive {
            continue;
        }
        let Some(ctr) = snapshot.containers.get(&sv.container_id) else {
            return Err(StoreError::ArchiveFormatError(format!(
                "live symbol `{sym_id}` references missing container `{}`",
                sv.container_id
            )));
        };
        if !ctr.members.contains(sym_id) {
            return Err(StoreError::ArchiveFormatError(format!(
                "live symbol `{sym_id}` is missing from container `{}` members",
                sv.container_id
            )));
        }
        if sv.language == LANGUAGE {
            verify_sal_symbol(sym_id, sv)?;
        } else {
            verify_manifest_symbol(sym_id, sv)?;
        }
    }

    let adapter = SalAdapter::new();
    for (sym_id, sv) in snapshot.live_symbols() {
        if sv.language != LANGUAGE {
            continue;
        }
        let (expected_refs, _) =
            adapter
                .analyze_symbol(snapshot, sv)
                .map_err(|message| StoreError::ParseFailed {
                    symbol_id: sym_id.clone(),
                    message,
                })?;
        if sv.refs != expected_refs {
            return Err(StoreError::ArchiveFormatError(format!(
                "symbol `{sym_id}` refs do not match analyzed source edges"
            )));
        }
    }
    Ok(())
}

/// Serialize `store` into a deterministic sorted JSON `.salstore` archive (`protocol_version = 1`).
// @sace-calls sha256_hex_with_prefix
pub(super) fn encode_archive(store: &SalStore) -> Result<String, StoreError> {
    let payload = ArchivePayload {
        format: ARCHIVE_FORMAT.to_string(),
        rev: store.rev,
        symbols: store.snapshot.symbols.clone(),
        containers: store.snapshot.containers.clone(),
        rev_log: store.rev_log.clone(),
        artifacts: store.artifacts.clone(),
    };
    let canonical_payload = serde_json::to_string(&payload)
        .map_err(|e| StoreError::ArchiveFormatError(format!("payload encode failed: {e}")))?;
    let payload_sha256 = sha256_hex_with_prefix(ARCHIVE_DOMAIN_SEP, canonical_payload.as_bytes());
    let envelope = ArchiveEnvelope {
        protocol_version: PROTOCOL_VERSION,
        payload_sha256,
        payload,
    };
    serde_json::to_string_pretty(&envelope)
        .map_err(|e| StoreError::ArchiveFormatError(format!("envelope encode failed: {e}")))
}

/// Deserialize and fail-closed verify a `.salstore` JSON archive into a [`SalStore`].
// @sace-calls sha256_hex_with_prefix
// @sace-calls deserialize_unique_map
// @sace-calls verify_archive_artifacts
// @sace-calls verify_archive_symbols
// @sace-calls from_parts
pub(super) fn decode_archive(json: &str) -> Result<SalStore, StoreError> {
    let header: ArchiveHeader = serde_json::from_str(json)
        .map_err(|e| StoreError::ArchiveFormatError(format!("invalid archive header: {e}")))?;
    if header.protocol_version != PROTOCOL_VERSION {
        return Err(StoreError::UnsupportedProtocolVersion {
            found: header.protocol_version,
            supported: PROTOCOL_VERSION,
        });
    }

    let envelope: ArchiveEnvelope = serde_json::from_str(json)
        .map_err(|e| StoreError::ArchiveFormatError(format!("invalid archive envelope: {e}")))?;
    if envelope.payload.format != ARCHIVE_FORMAT {
        return Err(StoreError::ArchiveFormatError(format!(
            "unexpected archive format `{}` (expected `{ARCHIVE_FORMAT}`)",
            envelope.payload.format
        )));
    }

    let canonical_payload = serde_json::to_string(&envelope.payload)
        .map_err(|e| StoreError::ArchiveFormatError(format!("payload re-encode failed: {e}")))?;
    let actual_digest = sha256_hex_with_prefix(ARCHIVE_DOMAIN_SEP, canonical_payload.as_bytes());
    if actual_digest != envelope.payload_sha256 {
        return Err(StoreError::IntegrityMismatch {
            expected: envelope.payload_sha256,
            actual: actual_digest,
        });
    }

    if let Some((&max_rev, _)) = envelope.payload.rev_log.iter().next_back()
        && max_rev > envelope.payload.rev
    {
        return Err(StoreError::ArchiveFormatError(format!(
            "rev_log entry {max_rev} exceeds archive rev {}",
            envelope.payload.rev
        )));
    }

    verify_archive_artifacts(&envelope.payload.artifacts)?;
    let snapshot = Snapshot::from_maps(envelope.payload.symbols, envelope.payload.containers);
    verify_archive_symbols(&snapshot)?;

    SalStore::from_parts(
        snapshot,
        envelope.payload.rev,
        envelope.payload.rev_log,
        envelope.payload.artifacts,
    )
}
