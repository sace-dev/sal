//! Symbol-stored workspace manifests inside SACE snapshots (`sal:manifest:<name>`).
//!
//! Represents package metadata, enabled targets, logical-namespace dependency `ContentKey`
//! bindings, link flags, and entry symbols as canonical deterministic JSON stored directly
//! as a SACE symbol rather than a loose build file on disk.

use crate::store::SalStore;
use crate::store::types::deserialize_unique_map;
use sace_model::{Container, ContainerId, Contract, Snapshot, SymbolId, SymbolVersion};
use sal_core::TargetId;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// SACE language tag for symbol-stored workspace manifests.
pub const MANIFEST_LANGUAGE: &str = "sal-manifest";

/// Current canonical workspace manifest schema version.
pub const MANIFEST_SCHEMA_VERSION: u32 = 1;

/// Canonical SACE symbol ID for a named workspace manifest (`sal:manifest:<name>`).
#[must_use]
pub fn manifest_symbol_id(name: &str) -> SymbolId {
    format!("sal:manifest:{name}")
}

/// Canonical SACE container ID for a named workspace manifest.
#[must_use]
pub fn manifest_container_id(name: &str) -> ContainerId {
    format!("ctr:sal.manifest.{name}.json")
}

/// Content-addressed dependency binding for a logical SAL namespace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestDep {
    /// Content-addressed key of the dependency artifact in `SalStore`.
    pub content_key: String,
    /// Optional expected contract hash checked against the artifact's signed certificate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_hash: Option<String>,
    /// Optional expected signer key ID checked against the artifact's signed certificate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signer_key_id: Option<String>,
}

/// Canonical symbol-stored workspace manifest (`sal:manifest:<name>`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WorkspaceManifest {
    pub schema_version: u32,
    pub package_name: String,
    /// Enabled compilation targets in deterministic [`TargetId`] order.
    pub targets: BTreeSet<TargetId>,
    /// Dependency `ContentKey` bindings keyed by logical SAL namespace.
    #[serde(deserialize_with = "deserialize_unique_map")]
    pub dependencies: BTreeMap<String, ManifestDep>,
    /// Linker flags forwarded to native/WASM/FFI link stages.
    pub link_flags: Vec<String>,
    /// Entry-point `SymbolId`s exported or executed by the workspace.
    pub entry_symbols: BTreeSet<SymbolId>,
}

/// One verified dependency binding resolved against a [`SalStore`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedDep {
    pub namespace: String,
    pub content_key: String,
    pub artifact_sha256: String,
    pub target: String,
    pub has_certificate: bool,
}

/// Fully resolved workspace build graph derived from a [`WorkspaceManifest`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedWorkspace {
    pub package_name: String,
    pub targets: BTreeSet<TargetId>,
    pub dependencies: BTreeMap<String, ResolvedDep>,
    pub entry_symbols: BTreeSet<SymbolId>,
    pub link_flags: Vec<String>,
}

fn is_valid_package_name(name: &str) -> bool {
    !name.is_empty()
        && !matches!(name, "." | "..")
        && !name.starts_with('.')
        && !name.ends_with('.')
        && !name.contains("..")
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
}

fn canonical_dep_namespace(ns: &str) -> Result<String, String> {
    if ns.is_empty() {
        return Err("manifest dependency namespace must not be empty".to_string());
    }
    if ns.contains("::") && ns.contains('.') {
        return Err(format!(
            "manifest dependency namespace `{ns}` cannot mix `::` and `.` separators"
        ));
    }
    let parts: Vec<&str> = if ns.contains("::") {
        ns.split("::").collect()
    } else {
        ns.split('.').collect()
    };
    for part in &parts {
        let valid = !part.is_empty()
            && part
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && part
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if !valid {
            return Err(format!(
                "invalid manifest dependency namespace `{ns}`: segment `{part}` must be an ASCII identifier"
            ));
        }
    }
    if parts.first().copied() == Some(sal_core::symbols::STD_NAMESPACE) {
        return Err(format!(
            "manifest dependency namespace `{ns}` cannot use reserved `stdlib` namespace"
        ));
    }
    Ok(parts.join("::"))
}

fn parse_artifact_target(raw: &str) -> Option<TargetId> {
    if raw == "plc" {
        Some(TargetId::St)
    } else {
        TargetId::parse_keyword(raw)
    }
}

// @sace-calls is_valid_package_name
// @sace-calls canonical_dep_namespace
fn validate_manifest(manifest: &WorkspaceManifest) -> Result<(), String> {
    if manifest.schema_version != MANIFEST_SCHEMA_VERSION {
        return Err(format!(
            "unsupported manifest schema_version {} (expected {MANIFEST_SCHEMA_VERSION})",
            manifest.schema_version
        ));
    }
    if !is_valid_package_name(&manifest.package_name) {
        return Err(format!(
            "invalid manifest package_name `{}`",
            manifest.package_name
        ));
    }
    let mut seen_namespaces = BTreeSet::new();
    for (ns, dep) in &manifest.dependencies {
        let canonical_ns = canonical_dep_namespace(ns)?;
        if !seen_namespaces.insert(canonical_ns.clone()) {
            return Err(format!(
                "duplicate manifest dependency namespace `{canonical_ns}` (from `{ns}`)"
            ));
        }
        if dep.content_key.trim().is_empty() {
            return Err(format!(
                "manifest dependency `{ns}` has an empty content_key"
            ));
        }
        if dep
            .contract_hash
            .as_deref()
            .is_some_and(|s| s.trim().is_empty())
        {
            return Err(format!(
                "manifest dependency `{ns}` has an empty contract_hash"
            ));
        }
        if dep
            .signer_key_id
            .as_deref()
            .is_some_and(|s| s.trim().is_empty())
        {
            return Err(format!(
                "manifest dependency `{ns}` has an empty signer_key_id"
            ));
        }
    }
    for entry in &manifest.entry_symbols {
        if entry.trim().is_empty() {
            return Err("manifest entry_symbols must not contain an empty symbol id".to_string());
        }
    }
    Ok(())
}

/// Parse and validate a canonical JSON workspace manifest symbol body.
///
/// # Errors
///
/// Returns an error if `body` is not valid JSON or fails manifest schema validation.
// @sace-calls deserialize_unique_map
// @sace-calls validate_manifest
pub fn parse_manifest_symbol(body: &str) -> Result<WorkspaceManifest, String> {
    let manifest: WorkspaceManifest =
        serde_json::from_str(body).map_err(|e| format!("invalid manifest JSON: {e}"))?;
    validate_manifest(&manifest)?;
    Ok(manifest)
}

/// Render a [`WorkspaceManifest`] as canonical deterministic sorted JSON.
///
/// # Errors
///
/// Returns an error if `manifest` fails validation or cannot be serialized.
// @sace-calls validate_manifest
pub fn render_manifest_symbol(manifest: &WorkspaceManifest) -> Result<String, String> {
    validate_manifest(manifest)?;
    serde_json::to_string_pretty(manifest).map_err(|e| format!("manifest render failed: {e}"))
}

/// Build the canonical SACE [`Contract`] for a validated [`WorkspaceManifest`].
// @sace-calls validate_manifest
pub(crate) fn manifest_contract(manifest: &WorkspaceManifest) -> Result<Contract, String> {
    validate_manifest(manifest)?;
    let compact = serde_json::to_string(manifest)
        .map_err(|e| format!("manifest contract serialization failed: {e}"))?;
    Ok(Contract::new(MANIFEST_LANGUAGE, compact))
}

/// Convert a [`WorkspaceManifest`] into a SACE [`SymbolVersion`] (`sal:manifest:<name>`).
///
/// # Errors
///
/// Returns an error if `manifest` is invalid or fails canonical rendering.
// @sace-calls render_manifest_symbol
// @sace-calls manifest_contract
// @sace-calls manifest_symbol_id
// @sace-calls manifest_container_id
pub fn manifest_to_symbol_version(manifest: &WorkspaceManifest) -> Result<SymbolVersion, String> {
    let body = render_manifest_symbol(manifest)?;
    let contract = manifest_contract(manifest)?;
    let sym_id = manifest_symbol_id(&manifest.package_name);
    let container_id = manifest_container_id(&manifest.package_name);
    let mut sv = SymbolVersion {
        symbol_id: sym_id,
        alive: true,
        language: MANIFEST_LANGUAGE.to_string(),
        kind: "manifest".to_string(),
        namespace: "manifest".to_string(),
        display_name: manifest.package_name.clone(),
        container_id,
        parent_id: None,
        visibility: "pub".to_string(),
        body,
        doc: String::new(),
        contract,
        refs: BTreeSet::new(),
        order_rank: 0,
        body_hash: String::new(),
        version_hash: String::new(),
        body_commit: String::new(),
        meta_commit: String::new(),
        last_commit: String::new(),
        sym_ver: 0,
        source_line: None,
    };
    sv.rehash();
    Ok(sv)
}

/// Insert or update a workspace manifest symbol and its container in `snapshot`.
///
/// # Errors
///
/// Returns an error if `manifest` fails validation.
// @sace-calls manifest_to_symbol_version
pub fn insert_manifest_into_snapshot(
    snapshot: &mut Snapshot,
    manifest: &WorkspaceManifest,
) -> Result<SymbolId, String> {
    let mut sv = manifest_to_symbol_version(manifest)?;
    let sym_id = sv.symbol_id.clone();
    let container_id = sv.container_id.clone();
    if let Some(prev) = snapshot.symbols.get(&sym_id) {
        sv.sym_ver = prev.sym_ver.saturating_add(1);
        sv.rehash();
    }
    let path_meta = container_id
        .strip_prefix("ctr:")
        .unwrap_or(container_id.as_str());
    let container = snapshot
        .containers
        .entry(container_id.clone())
        .or_insert_with(|| {
            Container::new(&container_id, MANIFEST_LANGUAGE, "manifest", path_meta, false)
        });
    if !container.members.contains(&sym_id) {
        container.members.push(sym_id.clone());
    }
    container.rehash();
    snapshot.symbols.insert(sym_id.clone(), sv);
    Ok(sym_id)
}

/// Read and parse `sal:manifest:<name>` from a SACE [`Snapshot`].
///
/// # Errors
///
/// Returns an error if the manifest symbol is missing, deleted, or malformed.
// @sace-calls manifest_symbol_id
// @sace-calls parse_manifest_symbol
pub fn load_manifest_from_snapshot(
    snapshot: &Snapshot,
    name: &str,
) -> Result<WorkspaceManifest, String> {
    let sym_id = manifest_symbol_id(name);
    let sv = snapshot
        .symbols
        .get(&sym_id)
        .filter(|sv| sv.alive && sv.language == MANIFEST_LANGUAGE)
        .ok_or_else(|| format!("manifest symbol `{sym_id}` not found"))?;
    parse_manifest_symbol(&sv.body)
}

/// Resolve all dependency `ContentKey` bindings and entry symbols of `manifest` against `store`.
///
/// Fails closed if any entry symbol is missing, any dependency artifact is absent, corrupted,
/// bound to a mismatched target/certificate `content_key`, or fails contract/signer checks.
///
/// # Errors
///
/// Returns a descriptive error on any missing symbol, missing/corrupt artifact, target mismatch,
/// or certificate mismatch.
// @sace-calls validate_manifest
// @sace-calls parse_artifact_target
pub fn resolve_manifest_deps(
    manifest: &WorkspaceManifest,
    store: &SalStore,
) -> Result<ResolvedWorkspace, String> {
    validate_manifest(manifest)?;
    for entry in &manifest.entry_symbols {
        if store.get_contract(entry).is_none() {
            return Err(format!(
                "manifest `{}` references missing entry symbol `{entry}`",
                manifest.package_name
            ));
        }
    }

    let mut dependencies = BTreeMap::new();
    for (namespace, dep) in &manifest.dependencies {
        let blob = store.get_artifact(&dep.content_key).ok_or_else(|| {
            format!(
                "manifest `{}` dependency `{namespace}` missing artifact `{}`",
                manifest.package_name, dep.content_key
            )
        })?;
        if blob.content_key.trim().is_empty() || blob.content_key != dep.content_key {
            return Err(format!(
                "manifest `{}` dependency `{namespace}` artifact content_key mismatch: expected `{}`, got `{}`",
                manifest.package_name, dep.content_key, blob.content_key
            ));
        }
        if !blob.verify_digest() {
            return Err(format!(
                "manifest `{}` dependency `{namespace}` artifact `{}` failed digest check",
                manifest.package_name, dep.content_key
            ));
        }
        if let Some(cert) = &blob.certificate
            && cert.content_key != blob.content_key
        {
            return Err(format!(
                "manifest `{}` dependency `{namespace}` certificate content_key mismatch: expected `{}`, got `{}`",
                manifest.package_name, blob.content_key, cert.content_key
            ));
        }
        if !blob.target.is_empty() && !manifest.targets.is_empty() {
            let Some(target_id) = parse_artifact_target(&blob.target) else {
                return Err(format!(
                    "manifest `{}` dependency `{namespace}` artifact has unrecognized target `{}`",
                    manifest.package_name, blob.target
                ));
            };
            if !manifest.targets.contains(&target_id) {
                return Err(format!(
                    "manifest `{}` dependency `{namespace}` artifact target `{}` is not enabled in manifest targets",
                    manifest.package_name, blob.target
                ));
            }
        }
        if let Some(expected_hash) = &dep.contract_hash {
            let cert = blob.certificate.as_ref().ok_or_else(|| {
                format!(
                    "manifest `{}` dependency `{namespace}` requires a signed certificate",
                    manifest.package_name
                )
            })?;
            if cert.contract_hash != *expected_hash {
                return Err(format!(
                    "manifest `{}` dependency `{namespace}` contract_hash mismatch: expected `{expected_hash}`, got `{}`",
                    manifest.package_name, cert.contract_hash
                ));
            }
        }
        if let Some(expected_signer) = &dep.signer_key_id {
            let cert = blob.certificate.as_ref().ok_or_else(|| {
                format!(
                    "manifest `{}` dependency `{namespace}` requires a signer certificate",
                    manifest.package_name
                )
            })?;
            if cert.signer_key_id != *expected_signer {
                return Err(format!(
                    "manifest `{}` dependency `{namespace}` signer_key_id mismatch: expected `{expected_signer}`, got `{}`",
                    manifest.package_name, cert.signer_key_id
                ));
            }
        }
        dependencies.insert(
            namespace.clone(),
            ResolvedDep {
                namespace: namespace.clone(),
                content_key: dep.content_key.clone(),
                artifact_sha256: blob.sha256_hex.clone(),
                target: blob.target.clone(),
                has_certificate: blob.certificate.is_some(),
            },
        );
    }

    Ok(ResolvedWorkspace {
        package_name: manifest.package_name.clone(),
        targets: manifest.targets.clone(),
        dependencies,
        entry_symbols: manifest.entry_symbols.clone(),
        link_flags: manifest.link_flags.clone(),
    })
}
