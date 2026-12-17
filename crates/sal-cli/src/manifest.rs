//! Deterministic workspace manifest (`sal.manifest.json`) parsing, path-containment enforcement,
//! strict link-flag validation, and local dependency resolution with TOCTOU-free integrity checks.

mod hash;
mod parse;
pub(crate) mod web;

use sal_core::TargetId;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

pub(crate) const MANIFEST_FILENAME: &str = "sal.manifest.json";
const MAX_MANIFEST_BYTES: u64 = 1024 * 1024;
const MAX_WALK_DEPTH: usize = 16;
const MAX_WALK_FILES: usize = 4096;

static CLI_MANIFEST: OnceLock<PathBuf> = OnceLock::new();

#[derive(Debug, Clone)]
pub(crate) struct DepSpec {
    pub path: String,
    pub content_key: Option<String>,
    pub sha256: Option<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct Manifest {
    pub name: String,
    pub version: Option<String>,
    pub sources: Vec<String>,
    pub targets: Vec<TargetId>,
    pub entries: Vec<String>,
    pub link_flags: Vec<String>,
    pub dependencies: BTreeMap<String, DepSpec>,
    /// Optional `web` section (`sal build --target web`).
    pub web: Option<web::WebConfig>,
}

#[derive(Debug, Clone)]
pub(crate) struct ResolvedDep {
    pub namespace: String,
    pub namespace_segments: Vec<String>,
    pub files: BTreeSet<PathBuf>,
    pub file_contents: BTreeMap<PathBuf, String>,
}

#[derive(Debug, Clone)]
pub(crate) struct ResolvedManifest {
    pub manifest: Manifest,
    pub source_files: BTreeSet<PathBuf>,
    pub source_contents: BTreeMap<PathBuf, String>,
    pub dependencies: Vec<ResolvedDep>,
    /// Canonical directory containing the manifest (the workspace root).
    pub root_dir: PathBuf,
}

impl ResolvedManifest {
    pub(crate) fn display_label(&self) -> String {
        match &self.manifest.version {
            Some(ver) => format!("{}@{ver}", self.manifest.name),
            None => self.manifest.name.clone(),
        }
    }
}

/// Whether `--manifest` was supplied on the command line.
pub(crate) fn manifest_active() -> bool {
    CLI_MANIFEST.get().is_some()
}

/// Canonical manifest file path passed via `--manifest`, if any.
pub(crate) fn cli_manifest_path() -> Option<&'static Path> {
    CLI_MANIFEST.get().map(PathBuf::as_path)
}

fn resolve_manifest_arg(raw: &str) -> Result<PathBuf, String> {
    if raw.is_empty() {
        return Err("`--manifest` requires a file or directory path".to_string());
    }
    let path = Path::new(raw);
    let meta = fs::symlink_metadata(path).map_err(|e| format!("`--manifest` `{raw}`: {e}"))?;
    if meta.file_type().is_symlink() {
        return Err(format!("`--manifest` `{raw}`: symbolic links are not allowed"));
    }
    let file_path = if meta.is_dir() {
        let candidate = path.join(MANIFEST_FILENAME);
        let cmeta = fs::symlink_metadata(&candidate)
            .map_err(|_| format!("`--manifest` `{raw}`: directory does not contain `{MANIFEST_FILENAME}`"))?;
        if !cmeta.is_file() {
            return Err(format!("`--manifest` `{}`: expected a regular file (no symlinks)", candidate.display()));
        }
        candidate
    } else if meta.is_file() {
        path.to_path_buf()
    } else {
        return Err(format!("`--manifest` `{raw}`: expected a regular file or directory"));
    };
    file_path.canonicalize().map_err(|e| format!("`--manifest` `{raw}`: {e}"))
}

// @sace-calls resolve_manifest_arg
/// Removes `--manifest <path>` / `--manifest=<path>` from `args` and activates it.
pub(crate) fn take_manifest_flag(args: &mut Vec<String>) -> Result<(), String> {
    let mut kept = Vec::with_capacity(args.len());
    let mut chosen: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = &args[i];
        let raw = if let Some(val) = arg.strip_prefix("--manifest=") {
            Some(val.to_owned())
        } else if arg == "--manifest" {
            let next = args.get(i + 1).ok_or("`--manifest` requires a path")?;
            i += 1;
            Some(next.clone())
        } else {
            None
        };
        if let Some(val) = raw {
            if chosen.is_some() {
                return Err("duplicate `--manifest` flag".to_string());
            }
            chosen = Some(val);
        } else {
            kept.push(arg.clone());
        }
        i += 1;
    }
    *args = kept;
    if let Some(raw) = chosen {
        let _ = CLI_MANIFEST.set(resolve_manifest_arg(&raw)?);
    }
    Ok(())
}

/// Reads `path` once via an open file handle, verifying regular-file status before and after open
/// and enforcing the `MAX_MANIFEST_BYTES` cap on the open reader.
fn read_manifest_file(path: &Path) -> Result<String, String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("{}: manifest must be a regular file (no symlinks)", path.display()));
    }
    if meta.len() > MAX_MANIFEST_BYTES {
        return Err(format!("{}: manifest exceeds {MAX_MANIFEST_BYTES}-byte limit", path.display()));
    }
    let file = fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let opened = file.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !opened.is_file() {
        return Err(format!("{}: manifest must be a regular file (no symlinks)", path.display()));
    }
    let mut text = String::new();
    file.take(MAX_MANIFEST_BYTES + 1)
        .read_to_string(&mut text)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if !u64::try_from(text.len()).is_ok_and(|len| len <= MAX_MANIFEST_BYTES) {
        return Err(format!("{}: manifest exceeds {MAX_MANIFEST_BYTES}-byte limit", path.display()));
    }
    Ok(text)
}

/// Resolves `raw` relative to `root_dir`, rejecting backslashes, absolute paths, `..` traversal,
/// symlinks, and any canonical path escaping `root_dir`.
pub(crate) fn resolve_contained_path(root_dir: &Path, raw: &str, context: &str) -> Result<PathBuf, String> {
    if raw.is_empty() || raw.contains(['\0', '\\']) {
        return Err(format!("{context}: invalid path `{raw}`"));
    }
    let rel = Path::new(raw);
    if rel.is_absolute() {
        return Err(format!("{context}: path `{raw}` escapes workspace root (absolute paths are not allowed)"));
    }
    let canonical_root = root_dir.canonicalize().map_err(|e| format!("{context}: {e}"))?;
    let mut cur = canonical_root.clone();
    for comp in rel.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => {
                cur.push(seg);
                let meta = fs::symlink_metadata(&cur).map_err(|e| format!("{context} `{raw}`: {e}"))?;
                if meta.file_type().is_symlink() {
                    return Err(format!("{context} `{raw}`: symbolic links are not allowed"));
                }
            }
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!("{context}: path traversal `{raw}` outside workspace root is not allowed"));
            }
        }
    }
    let canonical = cur.canonicalize().map_err(|e| format!("{context} `{raw}`: {e}"))?;
    if !canonical.starts_with(&canonical_root) {
        return Err(format!("{context}: path `{raw}` escapes workspace root"));
    }
    Ok(canonical)
}

fn collect_dir_sal_files(root: &Path, out: &mut BTreeSet<PathBuf>) -> Result<(), String> {
    let before = out.len();
    let mut pending = vec![(root.to_path_buf(), 0usize)];
    while let Some((dir, depth)) = pending.pop() {
        for entry in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let child = entry.map_err(|e| format!("{}: {e}", dir.display()))?.path();
            if child.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.contains('\\')) {
                return Err(format!("{}: path containing `\\` is not allowed", child.display()));
            }
            let meta = fs::symlink_metadata(&child).map_err(|e| format!("{}: {e}", child.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!("{}: symbolic links are not allowed", child.display()));
            }
            if meta.is_dir() {
                if depth >= MAX_WALK_DEPTH {
                    return Err(format!("{}: directory nesting exceeds {MAX_WALK_DEPTH}", child.display()));
                }
                pending.push((child, depth + 1));
            } else if meta.is_file() && child.extension().is_some_and(|ext| ext == "sal") {
                if out.len() >= MAX_WALK_FILES {
                    return Err(format!("{}: exceeds {MAX_WALK_FILES} .sal files", root.display()));
                }
                let canonical = child.canonicalize().map_err(|e| format!("{}: {e}", child.display()))?;
                if !out.insert(canonical) {
                    return Err(format!("{}: duplicate source path `{}`", root.display(), child.display()));
                }
            }
        }
    }
    if out.len() == before {
        return Err(format!("{}: no .sal files found in directory", root.display()));
    }
    Ok(())
}

// @sace-calls resolve_contained_path
// @sace-calls collect_dir_sal_files
fn resolve_source_entries(root_dir: &Path, sources: &[String], origin: &str) -> Result<BTreeSet<PathBuf>, String> {
    let mut out = BTreeSet::new();
    for raw in sources {
        let resolved = resolve_contained_path(root_dir, raw, &format!("{origin}: source"))?;
        let meta = fs::symlink_metadata(&resolved).map_err(|e| format!("{origin}: `{raw}`: {e}"))?;
        if meta.is_dir() {
            collect_dir_sal_files(&resolved, &mut out)?;
        } else if meta.is_file() && resolved.extension().is_some_and(|ext| ext == "sal") {
            if !out.insert(resolved) {
                return Err(format!("{origin}: duplicate source path `{raw}`"));
            }
        } else {
            return Err(format!("{origin}: source `{raw}` must be a regular .sal file or directory"));
        }
    }
    Ok(out)
}

// @sace-calls resolve_contained_path
fn resolve_link_flags(root_dir: &Path, raw_flags: &[String], origin: &str) -> Result<Vec<String>, String> {
    let mut resolved_flags = Vec::with_capacity(raw_flags.len());
    for flag in raw_flags {
        if flag.starts_with("-l") {
            resolved_flags.push(flag.clone());
        } else {
            let resolved = resolve_contained_path(root_dir, flag, &format!("{origin}: link_flag"))?;
            let meta = fs::symlink_metadata(&resolved).map_err(|e| format!("{origin}: link_flag `{flag}`: {e}"))?;
            if !meta.is_file() {
                return Err(format!("{origin}: link_flag `{flag}` must be a regular archive/object file"));
            }
            let utf8 = resolved.to_str().ok_or_else(|| format!("{origin}: link_flag `{flag}` has non-UTF-8 path"))?;
            resolved_flags.push(utf8.to_owned());
        }
    }
    Ok(resolved_flags)
}

// @sace-calls read_manifest_file
// @sace-calls parse_manifest_str
// @sace-calls resolve_source_entries
// @sace-calls collect_dir_sal_files
fn resolve_dep_files(dep_root: &Path, namespace: &str, visited: &mut BTreeSet<PathBuf>) -> Result<(bool, BTreeSet<PathBuf>), String> {
    if !visited.insert(dep_root.to_path_buf()) {
        return Err(format!("dependency `{namespace}`: cyclic dependency path `{}`", dep_root.display()));
    }
    let meta = fs::symlink_metadata(dep_root).map_err(|e| format!("dependency `{namespace}`: {e}"))?;
    if meta.is_file() {
        if dep_root.extension().is_none_or(|ext| ext != "sal") {
            return Err(format!("dependency `{namespace}`: `{}` is not a .sal file", dep_root.display()));
        }
        return Ok((true, BTreeSet::from([dep_root.to_path_buf()])));
    }
    if !meta.is_dir() {
        return Err(format!("dependency `{namespace}`: `{}` must be a regular .sal file or directory", dep_root.display()));
    }
    let nested = dep_root.join(MANIFEST_FILENAME);
    let mut files = BTreeSet::new();
    match fs::symlink_metadata(&nested) {
        Ok(m) if m.is_file() => {
            let origin = nested.display().to_string();
            let nested_manifest = parse::parse_manifest_str(&read_manifest_file(&nested)?, &origin)?;
            if !nested_manifest.dependencies.is_empty() {
                return Err(format!(
                    "dependency `{namespace}`: nested manifest `{origin}` declares transitive dependencies, which are not supported"
                ));
            }
            files.extend(resolve_source_entries(dep_root, &nested_manifest.sources, &origin)?);
        }
        Ok(_) => {
            return Err(format!("dependency `{namespace}`: `{}` must be a regular file (no symlinks)", nested.display()));
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            collect_dir_sal_files(dep_root, &mut files)?;
        }
        Err(e) => return Err(format!("dependency `{namespace}`: `{}`: {e}", nested.display())),
    }
    Ok((false, files))
}

// @sace-calls read_source_file
// @sace-calls compute_dep_sha256
// @sace-calls compute_dep_content_key
/// Reads every dependency file once, optionally verifies `sha256` and `content_key` over those
/// exact bytes, and returns the cached verified file contents so parsing never re-reads disk.
fn verify_dep_integrity(
    namespace: &str,
    dep_root: &Path,
    is_single_file: bool,
    files: &BTreeSet<PathBuf>,
    spec: &DepSpec,
) -> Result<BTreeMap<PathBuf, String>, String> {
    let mut cached = BTreeMap::new();
    let check_hashes = spec.sha256.is_some() || spec.content_key.is_some();
    let mut entries = Vec::with_capacity(if check_hashes { files.len() } else { 0 });
    for file in files {
        let content = crate::source::read_source_file(file)
            .map_err(|e| format!("dependency `{namespace}` file `{}`: {e}", file.display()))?;
        if check_hashes {
            let rel = if is_single_file {
                file.file_name().and_then(|n| n.to_str()).unwrap_or("").to_owned()
            } else {
                let raw_rel = file.strip_prefix(dep_root).unwrap_or(file).to_string_lossy();
                if raw_rel.contains('\\') {
                    return Err(format!("dependency `{namespace}` file `{}`: path containing `\\` is not allowed", file.display()));
                }
                raw_rel.into_owned()
            };
            entries.push((rel, content.as_bytes().to_vec()));
        }
        cached.insert(file.clone(), content);
    }
    if check_hashes {
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        if let Some(expected) = &spec.sha256 {
            let actual = hash::compute_dep_sha256(is_single_file, &entries);
            if actual != *expected {
                return Err(format!("dependency `{namespace}`: sha256 mismatch (expected `{expected}`, actual `{actual}`)"));
            }
        }
        if let Some(expected) = &spec.content_key {
            let actual = hash::compute_dep_content_key(namespace, &entries);
            if actual != *expected {
                return Err(format!("dependency `{namespace}`: content_key mismatch (expected `{expected}`, actual `{actual}`)"));
            }
        }
    }
    Ok(cached)
}

// @sace-calls read_manifest_file
// @sace-calls parse_manifest_str
// @sace-calls resolve_source_entries
// @sace-calls resolve_link_flags
// @sace-calls parse_namespace_segments
// @sace-calls resolve_contained_path
// @sace-calls resolve_dep_files
// @sace-calls verify_dep_integrity
// @sace-calls read_source_file
/// Parses and resolves `sal.manifest.json`, validating source containment, link flags, and
/// dependency hashes while caching exact verified file bytes in memory.
pub(crate) fn load_manifest(path: &Path) -> Result<ResolvedManifest, String> {
    let canonical = path.canonicalize().map_err(|e| format!("{}: {e}", path.display()))?;
    let root_dir = canonical.parent()
        .ok_or_else(|| format!("{}: manifest path has no parent directory", canonical.display()))?;
    let origin = canonical.display().to_string();
    let mut manifest = parse::parse_manifest_str(&read_manifest_file(&canonical)?, &origin)?;
    manifest.link_flags = resolve_link_flags(root_dir, &manifest.link_flags, &origin)?;
    let source_files = resolve_source_entries(root_dir, &manifest.sources, &origin)?;
    let mut source_contents = BTreeMap::new();
    for file in &source_files {
        let content = crate::source::read_source_file(file)
            .map_err(|e| format!("{origin}: source `{}`: {e}", file.display()))?;
        source_contents.insert(file.clone(), content);
    }
    let mut dependencies = Vec::with_capacity(manifest.dependencies.len());
    let mut visited = BTreeSet::from([root_dir.to_path_buf()]);
    for (namespace, spec) in &manifest.dependencies {
        let namespace_segments = parse::parse_namespace_segments(namespace)?;
        let dep_root = resolve_contained_path(root_dir, &spec.path, &format!("{origin}: dependency `{namespace}`"))?;
        let (is_single_file, files) = resolve_dep_files(&dep_root, namespace, &mut visited)?;
        let file_contents = verify_dep_integrity(namespace, &dep_root, is_single_file, &files, spec)?;
        dependencies.push(ResolvedDep { namespace: namespace.clone(), namespace_segments, files, file_contents });
    }
    Ok(ResolvedManifest { manifest, source_files, source_contents, dependencies, root_dir: root_dir.to_path_buf() })
}
