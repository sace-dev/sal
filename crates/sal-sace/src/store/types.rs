//! Wire types, edit batches, content-addressed artifact blobs, and errors for `SalStore` v1.

use sace_model::{ContainerId, Contract, Diagnostic, SymbolId};
use sal_core::{Item, ResourceFacts, TargetCompat, TargetId};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt;

/// Frozen `SalStore` v1 wire protocol version.
pub const PROTOCOL_VERSION: u32 = 1;

/// Canonical archive format tag embedded in `.salstore` payloads.
pub const ARCHIVE_FORMAT: &str = "salstore/1";

/// Kind of content-addressed artifact stored in a [`crate::store::SalStore`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ArtifactKind {
    CompiledObject,
    WasmModule,
    EmitSource,
    ProofFacts,
    PackageCertificate,
}

/// Signed package certificate attached to a content-addressed [`CompiledBlob`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageCertificate {
    pub content_key: String,
    pub contract_hash: String,
    pub algorithm: String,
    pub signer_key_id: String,
    pub signature_hex: String,
}

/// Content-addressed compiled code blob or signed package certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompiledBlob {
    pub content_key: String,
    pub kind: ArtifactKind,
    pub target: String,
    pub bytes: Vec<u8>,
    pub sha256_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub certificate: Option<PackageCertificate>,
}

impl CompiledBlob {
    /// Construct a new artifact blob and compute its canonical SHA-256 digest.
    #[must_use]
    // @sace-calls sha256_hex
    pub fn new(
        content_key: impl Into<String>,
        kind: ArtifactKind,
        target: impl Into<String>,
        bytes: Vec<u8>,
    ) -> Self {
        let digest = sha256_hex(&bytes);
        Self {
            content_key: content_key.into(),
            kind,
            target: target.into(),
            bytes,
            sha256_hex: digest,
            certificate: None,
        }
    }

    /// Attach a signed [`PackageCertificate`] to this artifact blob.
    #[must_use]
    pub fn with_certificate(mut self, cert: PackageCertificate) -> Self {
        self.certificate = Some(cert);
        self
    }

    /// Verify that `self.bytes` still matches `self.sha256_hex`.
    #[must_use]
    // @sace-calls sha256_hex
    pub fn verify_digest(&self) -> bool {
        sha256_hex(&self.bytes) == self.sha256_hex
    }
}

/// Full symbol record returned by [`crate::store::SalStore::get_symbol`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SymbolRecord {
    pub symbol_id: SymbolId,
    pub kind: String,
    pub namespace: String,
    pub display_name: String,
    pub container_id: ContainerId,
    pub visibility: String,
    pub contract: Contract,
    pub body: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parsed_body: Option<Item>,
    pub doc: String,
    pub outgoing_edges: Vec<SymbolId>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource_facts: Option<ResourceFacts>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub target_compat: BTreeMap<TargetId, TargetCompat>,
}

/// One atomic symbol mutation inside an [`EditBatch`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolEdit {
    /// Insert or update a SAL symbol with canonical source text.
    Upsert {
        symbol_id: SymbolId,
        container_id: ContainerId,
        body: String,
    },
    /// Insert or update a symbol-stored workspace manifest (`sal:manifest:<name>`).
    UpsertManifest { symbol_id: SymbolId, body: String },
    /// Tombstone (delete) an existing live symbol by ID.
    Delete { symbol_id: SymbolId },
}

/// Atomic batch of symbol mutations applied by [`crate::store::SalStore::apply_edit`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EditBatch {
    pub edits: Vec<SymbolEdit>,
}

impl EditBatch {
    #[must_use]
    pub const fn new() -> Self {
        Self { edits: Vec::new() }
    }

    #[must_use]
    pub fn with_upsert(
        mut self,
        symbol_id: impl Into<SymbolId>,
        container_id: impl Into<ContainerId>,
        body: impl Into<String>,
    ) -> Self {
        self.edits.push(SymbolEdit::Upsert {
            symbol_id: symbol_id.into(),
            container_id: container_id.into(),
            body: body.into(),
        });
        self
    }

    #[must_use]
    pub fn with_upsert_manifest(
        mut self,
        symbol_id: impl Into<SymbolId>,
        body: impl Into<String>,
    ) -> Self {
        self.edits.push(SymbolEdit::UpsertManifest {
            symbol_id: symbol_id.into(),
            body: body.into(),
        });
        self
    }

    #[must_use]
    pub fn with_delete(mut self, symbol_id: impl Into<SymbolId>) -> Self {
        self.edits.push(SymbolEdit::Delete {
            symbol_id: symbol_id.into(),
        });
        self
    }
}

/// Error returned by [`crate::store::SalStore`] operations and `.salstore` archive codecs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoreError {
    EmptyBatch,
    ParseFailed {
        symbol_id: SymbolId,
        message: String,
    },
    ValidationFailed(Vec<Diagnostic>),
    SymbolNotFound(SymbolId),
    SymbolIdMismatch {
        expected: SymbolId,
        actual: SymbolId,
    },
    UnsupportedProtocolVersion {
        found: u32,
        supported: u32,
    },
    ArchiveFormatError(String),
    IntegrityMismatch {
        expected: String,
        actual: String,
    },
    ManifestError(String),
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyBatch => write!(f, "edit batch must contain at least one edit"),
            Self::ParseFailed { symbol_id, message } => {
                write!(f, "failed to parse `{symbol_id}`: {message}")
            }
            Self::ValidationFailed(diags) => {
                write!(f, "scoped validation failed with {} diagnostic(s)", diags.len())
            }
            Self::SymbolNotFound(id) => write!(f, "symbol `{id}` not found"),
            Self::SymbolIdMismatch { expected, actual } => {
                write!(f, "symbol ID mismatch: expected `{expected}`, got `{actual}`")
            }
            Self::UnsupportedProtocolVersion { found, supported } => write!(
                f,
                "unsupported salstore protocol_version {found} (supported: {supported})"
            ),
            Self::ArchiveFormatError(msg) => write!(f, "archive format error: {msg}"),
            Self::IntegrityMismatch { expected, actual } => {
                write!(f, "integrity digest mismatch: expected `{expected}`, got `{actual}`")
            }
            Self::ManifestError(msg) => write!(f, "manifest error: {msg}"),
        }
    }
}

impl std::error::Error for StoreError {}

/// Domain-separated SHA-256 hex digest helper shared across store and archive codecs.
pub(crate) fn sha256_hex_with_prefix(prefix: &[u8], bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(prefix);
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

/// Plain SHA-256 hex digest helper.
// @sace-calls sha256_hex_with_prefix
pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    sha256_hex_with_prefix(&[], bytes)
}

/// Fail-closed artifact blob validation: non-empty `content_key`, SHA-256 match, and certificate
/// `content_key` binding (preventing certificate transplantation across artifacts).
// @sace-calls sha256_hex
pub(crate) fn validate_artifact_blob(blob: &CompiledBlob) -> Result<(), StoreError> {
    if blob.content_key.trim().is_empty() {
        return Err(StoreError::ArchiveFormatError(
            "artifact content_key must not be empty".to_string(),
        ));
    }
    let actual = sha256_hex(&blob.bytes);
    if actual != blob.sha256_hex {
        return Err(StoreError::IntegrityMismatch {
            expected: blob.sha256_hex.clone(),
            actual,
        });
    }
    if let Some(cert) = &blob.certificate
        && cert.content_key != blob.content_key
    {
        return Err(StoreError::IntegrityMismatch {
            expected: blob.content_key.clone(),
            actual: cert.content_key.clone(),
        });
    }
    Ok(())
}

/// Deserializes a JSON map into a `BTreeMap`, failing closed on any duplicate key.
pub(crate) fn deserialize_unique_map<'de, D, K, V>(
    deserializer: D,
) -> Result<BTreeMap<K, V>, D::Error>
where
    D: serde::Deserializer<'de>,
    K: Ord + Deserialize<'de> + fmt::Display,
    V: Deserialize<'de>,
{
    struct UniqueMapVisitor<K, V>(std::marker::PhantomData<fn() -> (K, V)>);

    impl<'de, K, V> serde::de::Visitor<'de> for UniqueMapVisitor<K, V>
    where
        K: Ord + Deserialize<'de> + fmt::Display,
        V: Deserialize<'de>,
    {
        type Value = BTreeMap<K, V>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            formatter.write_str("a JSON object with unique keys")
        }

        fn visit_map<M>(self, mut access: M) -> Result<Self::Value, M::Error>
        where
            M: serde::de::MapAccess<'de>,
        {
            let mut map = BTreeMap::new();
            while let Some((key, value)) = access.next_entry::<K, V>()? {
                if map.contains_key(&key) {
                    return Err(serde::de::Error::custom(format!(
                        "duplicate map key `{key}`"
                    )));
                }
                map.insert(key, value);
            }
            Ok(map)
        }
    }

    deserializer.deserialize_map(UniqueMapVisitor(std::marker::PhantomData))
}
