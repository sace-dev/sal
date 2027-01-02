#![forbid(unsafe_code)]
//! First-class, lock-free, zero-disk-I/O SACE `LanguageAdapter` for SAL (Symbol-Addressed Language).
//!
//! - Zero-sized `Send + Sync` struct (0 bytes resident RAM; safe for lock-free parallel `validate_scoped`).
//! - True O(|to_check| + deg) scoped validation: parses only `to_check` symbols and their direct
//!   referenced dependencies, never scanning untouched symbols in large repositories.
//! - Deterministic content-addressed validation cache and incremental work-set planner (`cache`).
//! - `SalStore` v1 (`protocol_version = 1`) 6-op wire protocol and offline `.salstore` archives (`store`).
//! - Symbol-stored workspace manifests inside SACE snapshots (`manifest`).
//! - Supports `parse_in_memory`, `import_repo`, `import_files`, `language_for_path`, `is_public`,
//!   and token-aware `rename_symbol_body`.

pub mod cache;
mod derived;
mod import;
mod layout;
pub mod manifest;
mod record;
mod project;
mod refs;
mod rename;
pub mod store;
mod validate;
mod wrapper;

pub use cache::{
    CacheStats, ContentKey, SalValidationCache, ScopedValidationReport, plan_work_set,
};
pub use manifest::{
    MANIFEST_LANGUAGE, MANIFEST_SCHEMA_VERSION, ManifestDep, ResolvedDep, ResolvedWorkspace,
    WorkspaceManifest, insert_manifest_into_snapshot, load_manifest_from_snapshot,
    manifest_container_id, manifest_symbol_id, manifest_to_symbol_version, parse_manifest_symbol,
    render_manifest_symbol, resolve_manifest_deps,
};
pub use refs::symbol_refs;
pub use validate::{check_scoped_snapshot_with_compiler, check_scoped_snapshot_with_lib_dirs};
pub use store::{
    ARCHIVE_FORMAT, ArtifactKind, CompiledBlob, EditBatch, PROTOCOL_VERSION, PackageCertificate,
    SalStore, StoreError, SymbolEdit, SymbolRecord,
};

use sace_engine::{CompatClass, InMemoryParseError, LanguageAdapter, ParsedSymbol, SoundnessMode};
use sace_model::{
    ContainerId, Contract, DependencyEdge, Diagnostic, ProjectedContainer, Snapshot, SymbolId,
    SymbolVersion,
};
use sal_core::SymbolContract;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const LANGUAGE: &str = "sal";
pub const SPUR_LANGUAGE: &str = "spur";

/// Zero-sized, lock-free, pure-Rust SACE adapter for SAL.
#[derive(Debug, Default, Clone, Copy)]
pub struct SalAdapter;

impl SalAdapter {
    pub fn new() -> Self {
        Self
    }

    pub fn is_sal_path(path: &str) -> bool {
        Path::new(path)
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|ext| ext.eq_ignore_ascii_case("sal"))
    }

    /// Import a single `.sal` source string into a SACE `Snapshot` (zero disk I/O).
    pub fn import_source(path_meta: &str, src: &str) -> Result<Snapshot, String> {
        import::load_source_snapshot(path_meta, src)
    }

    /// Import multiple `(rel_path -> source)` `.sal` files into one linked SACE `Snapshot`.
    pub fn import_map(files: &BTreeMap<String, String>) -> Result<Snapshot, String> {
        import::load_map_snapshot(files)
    }

    /// `SalStore` v1 contracts for every live SAL symbol in `snapshot`, including
    /// `resource_facts` and `target_compat`. SACE's stored contract hash is unaffected.
    pub fn symbol_contracts(
        snapshot: &Snapshot,
    ) -> Result<BTreeMap<SymbolId, SymbolContract>, String> {
        import::load_symbol_contracts(snapshot)
    }
}

impl LanguageAdapter for SalAdapter {
    fn language(&self) -> &str {
        LANGUAGE
    }

    fn soundness_mode(&self) -> SoundnessMode {
        SoundnessMode::StaticSound
    }

    /// Unchanged callers of a symbol this tx deletes, their refs re-resolved against
    /// `snapshot + writes` (see [`derived::rebind_dead_ref_callers`]).
    // @sace-calls rebind_dead_ref_callers
    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        derived::rebind_dead_ref_callers(snapshot, writes)
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
        if old.contract_hash == new.contract_hash {
            CompatClass::Identical
        } else {
            CompatClass::Breaking
        }
    }

    fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
        snapshot
            .live_symbols()
            .filter(|(id, sv)| *id != target && sv.refs.iter().any(|e| &e.to == target))
            .map(|(id, _)| id.clone())
            .collect()
    }

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        validate::check_scoped_snapshot(overlay_snapshot, to_check)
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        project::render_container_projection(snapshot, container_id)
    }

    fn analyze_symbol(
        &self,
        overlay_snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
        validate::inspect_symbol_edges(overlay_snapshot, symbol)
    }

    fn parse_symbol(&self, body: &str) -> Result<ParsedSymbol, String> {
        validate::decode_sal_item(body)
    }

    fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        import::load_repo_snapshot(repo_root)
    }

    fn import_files(&self, repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
        import::load_files_snapshot(repo_root, rel_paths)
    }

    fn parse_in_memory(&self, path: &str, content: &str) -> Result<Snapshot, InMemoryParseError> {
        if !Self::is_sal_path(path) {
            return Ok(Snapshot::default());
        }
        Self::import_source(path, content).map_err(InMemoryParseError::Failed)
    }

    fn is_public(&self, symbol: &SymbolVersion) -> bool {
        sace_engine::visibility_is_one_of(&symbol.visibility, &["pub", "public"])
    }

    fn language_for_path(&self, path: &str) -> Option<String> {
        Self::is_sal_path(path).then(|| LANGUAGE.to_string())
    }

    /// Calls and types `symbol` names that no stored edge leads to yet (see [`derived`]).
    // @sace-calls analysis_seed_patterns
    fn analysis_seed_patterns(&self, symbol: &SymbolVersion) -> Vec<String> {
        if symbol.language == LANGUAGE {
            derived::analysis_seed_patterns(symbol)
        } else {
            Vec::new()
        }
    }

    fn rename_symbol_body(
        &self,
        _language: &str,
        body: &str,
        old_name: &str,
        new_name: &str,
        is_definition: bool,
    ) -> Result<(String, usize), String> {
        rename::rename_sal_body(body, old_name, new_name, is_definition)
    }
}

/// [`SalAdapter`], except that code the embedded checker refuses is checked again by the compiler
/// `SAL_SACE_CHECKER` names. `[adapters.sal] checker = "project"` in a repository's `sace.toml`
/// selects it for that repository only.
#[derive(Debug, Clone, Copy, Default)]
pub struct CompilerCheckedSalAdapter;

sace_engine::delegate_language_adapter! {
    impl LanguageAdapter for CompilerCheckedSalAdapter => |_this| SalAdapter;

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        validate::check_scoped_snapshot_with_configured_compiler_for(
            overlay_snapshot,
            to_check,
            LANGUAGE,
        )
    }

    // What a server calls. `SalAdapter` would answer it with the embedded checker alone.
    // @sace-calls check_scoped_snapshot_with_configured_compiler_for
    fn validate_scoped_with_hints(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
        _hints: sace_engine::ValidationHints,
    ) -> Result<(), Vec<Diagnostic>> {
        validate::check_scoped_snapshot_with_configured_compiler_for(
            overlay_snapshot,
            to_check,
            LANGUAGE,
        )
    }
}

/// The adapter for `[adapters.sal] checker = "<checker>"` (`None` when it is not set), or `None`
/// for an unknown value. A server registers it as `Wiring::RouterWithChecker`.
#[must_use]
pub fn adapter_with_checker(checker: Option<&str>) -> Option<Box<dyn LanguageAdapter>> {
    match checker {
        None | Some("embedded") => Some(Box::new(SalAdapter)),
        Some("project") => Some(Box::new(CompilerCheckedSalAdapter)),
        Some(_) => None,
    }
}

/// Zero-sized, lock-free, pure-Rust SACE adapter for Spur (`.spur`), sharing the SAL AST parser.
#[derive(Debug, Default, Clone, Copy)]
pub struct SpurAdapter;

impl SpurAdapter {
    pub fn new() -> Self {
        Self
    }

    pub fn is_spur_path(path: &str) -> bool {
        Path::new(path)
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|ext| ext.eq_ignore_ascii_case("spur"))
    }

    /// Import a single `.spur` source string into a SACE `Snapshot` (zero disk I/O).
    pub fn import_source(path_meta: &str, src: &str) -> Result<Snapshot, String> {
        import::load_source_snapshot_for(path_meta, src, SPUR_LANGUAGE)
    }

    /// Import multiple `(rel_path -> source)` `.spur` files into one linked SACE `Snapshot`.
    pub fn import_map(files: &BTreeMap<String, String>) -> Result<Snapshot, String> {
        import::load_map_snapshot_for(files, SPUR_LANGUAGE)
    }
}

impl LanguageAdapter for SpurAdapter {
    fn language(&self) -> &str {
        SPUR_LANGUAGE
    }

    fn soundness_mode(&self) -> SoundnessMode {
        SoundnessMode::StaticSound
    }

    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        derived::rebind_dead_ref_callers_for(snapshot, writes, SPUR_LANGUAGE)
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
        SalAdapter.classify_compat(old, new)
    }

    fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
        SalAdapter.impacted(snapshot, target)
    }

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        validate::check_scoped_snapshot_for(overlay_snapshot, to_check, SPUR_LANGUAGE)
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        project::render_container_projection(snapshot, container_id)
    }

    fn analyze_symbol(
        &self,
        overlay_snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
        validate::inspect_symbol_edges(overlay_snapshot, symbol)
    }

    fn parse_symbol(&self, body: &str) -> Result<ParsedSymbol, String> {
        validate::decode_sal_item_for(body, SPUR_LANGUAGE)
    }

    fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        import::load_repo_snapshot_for(repo_root, SPUR_LANGUAGE, Self::is_spur_path)
    }

    fn import_files(&self, repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
        import::load_files_snapshot_for(repo_root, rel_paths, SPUR_LANGUAGE, Self::is_spur_path)
    }

    fn parse_in_memory(&self, path: &str, content: &str) -> Result<Snapshot, InMemoryParseError> {
        if !Self::is_spur_path(path) {
            return Ok(Snapshot::default());
        }
        Self::import_source(path, content).map_err(InMemoryParseError::Failed)
    }

    fn is_public(&self, symbol: &SymbolVersion) -> bool {
        SalAdapter.is_public(symbol)
    }

    fn language_for_path(&self, path: &str) -> Option<String> {
        Self::is_spur_path(path).then(|| SPUR_LANGUAGE.to_string())
    }

    fn analysis_seed_patterns(&self, symbol: &SymbolVersion) -> Vec<String> {
        if symbol.language == SPUR_LANGUAGE {
            derived::analysis_seed_patterns(symbol)
        } else {
            Vec::new()
        }
    }

    fn rename_symbol_body(
        &self,
        _language: &str,
        body: &str,
        old_name: &str,
        new_name: &str,
        is_definition: bool,
    ) -> Result<(String, usize), String> {
        rename::rename_sal_body(body, old_name, new_name, is_definition)
    }
}

/// [`SpurAdapter`], except that code the embedded checker refuses is checked again by the compiler
/// `SPUR_SACE_CHECKER` (or `SAL_SACE_CHECKER`) names.
#[derive(Debug, Clone, Copy, Default)]
pub struct CompilerCheckedSpurAdapter;

sace_engine::delegate_language_adapter! {
    impl LanguageAdapter for CompilerCheckedSpurAdapter => |_this| SpurAdapter;

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        validate::check_scoped_snapshot_with_configured_compiler_for(
            overlay_snapshot,
            to_check,
            SPUR_LANGUAGE,
        )
    }

    fn validate_scoped_with_hints(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
        _hints: sace_engine::ValidationHints,
    ) -> Result<(), Vec<Diagnostic>> {
        validate::check_scoped_snapshot_with_configured_compiler_for(
            overlay_snapshot,
            to_check,
            SPUR_LANGUAGE,
        )
    }
}

/// The adapter for `[adapters.spur] checker = "<checker>"` (`None` when it is not set), or `None`
/// for an unknown value. A server registers it as `Wiring::RouterWithChecker`.
#[must_use]
pub fn spur_adapter_with_checker(checker: Option<&str>) -> Option<Box<dyn LanguageAdapter>> {
    match checker {
        None | Some("embedded") => Some(Box::new(SpurAdapter)),
        Some("project") => Some(Box::new(CompilerCheckedSpurAdapter)),
        Some(_) => None,
    }
}

mod comments;
