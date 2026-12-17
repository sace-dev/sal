//! File boundaries only affect diagnostics. All downstream passes see one module.

mod diag;

pub(crate) use diag::{
    SymbolSpanDiagnostic, dep_target_reasons, emit_diagnostics, take_diag_format_flag, verify_dependency_targets,
};

use sal_core::{Module, check_module_native_owned, parse_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

/// Source origin of a symbol loaded from a manifest dependency.
pub(crate) struct DepSymbolOrigin {
    pub dep_namespace: String,
    pub file: String,
    pub line: u32,
    pub col: u32,
}

pub(crate) struct Loaded {
    pub module: Module,
    pub check_us: u128,
    /// A real source file, never a concatenated argument list.
    pub anchor: String,
    /// First joined line of each source file (`-g` locations).
    pub sources: sal_mir::debug_map::DebugSources,
    /// Active workspace manifest, if loaded via `--manifest` or directory auto-discovery.
    pub manifest: Option<crate::manifest::ResolvedManifest>,
    /// Symbols contributed by manifest dependencies, keyed by `(item.namespace(), qualified_name)`.
    pub dep_symbols: BTreeMap<(&'static str, String), DepSymbolOrigin>,
}

struct CollectedInputs {
    files: BTreeSet<PathBuf>,
    dep_file_ns: BTreeMap<PathBuf, (String, Vec<String>)>,
    cached_sources: BTreeMap<PathBuf, String>,
    manifest: Option<crate::manifest::ResolvedManifest>,
}

fn insert_file(files: &mut BTreeSet<PathBuf>, path: &Path) -> Result<(), String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() || path.extension().is_none_or(|ext| ext != "sal") {
        return Err(format!("{}: expected a regular .sal file (no symlinks)", path.display()));
    }
    let canonical = path.canonicalize().map_err(|e| format!("{}: {e}", path.display()))?;
    if !files.insert(canonical) {
        return Err(format!("duplicate input path: {}", path.display()));
    }
    Ok(())
}

fn merge_manifest_inputs(
    rm: &crate::manifest::ResolvedManifest,
    files: &mut BTreeSet<PathBuf>,
    dep_file_ns: &mut BTreeMap<PathBuf, (String, Vec<String>)>,
    cached_sources: &mut BTreeMap<PathBuf, String>,
) -> Result<(), String> {
    for src in &rm.source_files {
        if !files.insert(src.clone()) {
            return Err(format!("duplicate input path: {}", src.display()));
        }
        if let Some(content) = rm.source_contents.get(src) {
            cached_sources.insert(src.clone(), content.clone());
        }
    }
    for dep in &rm.dependencies {
        for dep_file in &dep.files {
            if let Some((existing, _)) = dep_file_ns.get(dep_file) {
                if existing != &dep.namespace {
                    return Err(format!(
                        "dependency `{}` file `{}` overlaps with dependency `{existing}`",
                        dep.namespace,
                        dep_file.display()
                    ));
                }
                continue;
            }
            if !files.insert(dep_file.clone()) {
                return Err(format!(
                    "dependency `{}` file `{}` overlaps with a workspace source file",
                    dep.namespace,
                    dep_file.display()
                ));
            }
            dep_file_ns.insert(dep_file.clone(), (dep.namespace.clone(), dep.namespace_segments.clone()));
            if let Some(content) = dep.file_contents.get(dep_file) {
                cached_sources.insert(dep_file.clone(), content.clone());
            }
        }
    }
    Ok(())
}

// @sace-calls extend_with_stdlib
// @sace-calls cli_manifest_path
// @sace-calls load_manifest
// @sace-calls merge_manifest_inputs
/// Expand only immediate children; never follow directory links while walking. Auto-discovers
/// `sal.manifest.json` when an input directory contains one (failing closed if it exists as a
/// symlink or non-regular file). `--stdlib` files join last.
fn collect_files(inputs: &[String]) -> Result<CollectedInputs, String> {
    let mut files = BTreeSet::new();
    let mut dep_file_ns = BTreeMap::new();
    let mut cached_sources = BTreeMap::new();
    let mut manifest = match crate::manifest::cli_manifest_path() {
        Some(path) => Some(crate::manifest::load_manifest(path)?),
        None => None,
    };
    for input in inputs {
        let path = Path::new(input);
        let meta = fs::symlink_metadata(path).map_err(|e| format!("error reading `{input}`: {e}"))?;
        if meta.is_dir() {
            let candidate = path.join(crate::manifest::MANIFEST_FILENAME);
            match fs::symlink_metadata(&candidate) {
                Ok(cmeta) if cmeta.is_file() => {
                    if manifest.is_some() {
                        return Err(format!("{input}: multiple manifests specified (already loaded a manifest)"));
                    }
                    manifest = Some(crate::manifest::load_manifest(&candidate)?);
                    continue;
                }
                Ok(_) => {
                    return Err(format!("{}: manifest must be a regular file (no symlinks)", candidate.display()));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("error reading `{}`: {e}", candidate.display())),
            }
            let before = files.len();
            for entry in fs::read_dir(path).map_err(|e| format!("error reading `{input}`: {e}"))? {
                let child = entry.map_err(|e| format!("error reading `{input}`: {e}"))?.path();
                if child.extension().is_some_and(|ext| ext == "sal") {
                    insert_file(&mut files, &child)?;
                }
            }
            if files.len() == before {
                return Err(format!("{input}: no .sal files in directory"));
            }
        } else {
            insert_file(&mut files, path)?;
        }
    }
    if let Some(rm) = &manifest {
        merge_manifest_inputs(rm, &mut files, &mut dep_file_ns, &mut cached_sources)?;
    }
    crate::stdlib_resolve::extend_with_stdlib(&mut files)?;
    if files.is_empty() {
        return Err("no .sal source files found".to_string());
    }
    Ok(CollectedInputs { files, dep_file_ns, cached_sources, manifest })
}

/// A source file's text through the one shared reader ([`sal_core::lexer::read_regular_source`]:
/// regular files of at most 16 MiB, never a link, FIFO or device); this crate supplies only the
/// two file-system calls, since `sal-core` does no file I/O.
// @sace-calls read_regular_source
pub(crate) fn read_source_file(path: &Path) -> Result<String, String> {
    let meta = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    sal_core::lexer::read_regular_source(meta.is_file(), meta.len(), || {
        let file = fs::File::open(path)?;
        let is_file = file.metadata().is_ok_and(|opened| opened.is_file());
        Ok((file, is_file))
    })
}

fn origin<'a>(starts: &BTreeMap<u32, &'a str>, line: u32) -> (&'a str, u32) {
    starts.range(..=line).next_back().map_or(("<module>", line), |(&start, &file)| {
        (file, line - start + 1)
    })
}

fn mount_dep_namespace(parsed: &mut Module, ns_segments: &[String]) {
    for item in &mut parsed.items {
        if !item.namespace_path().starts_with(ns_segments) {
            let mut full_ns = ns_segments.to_vec();
            full_ns.extend(item.namespace_path().iter().cloned());
            item.set_scope(&full_ns, item.visibility());
        }
    }
}

// @sace-calls read_source_file
// @sace-calls strip_bom
// @sace-calls count_lines
// @sace-calls provenance_errors
// @sace-calls expand_uses_in_files
// @sace-calls origin
// @sace-calls mount_dep_namespace
// @sace-calls plain
/// Each file is parsed alone first, which gives its source provenance (P0-1: user code cannot
/// forge `namespace stdlib.*` items or `sal_std_*` externs), mounts manifest dependencies into
/// their logical namespaces, and keeps `use` declarations strictly file-scoped. Files already
/// verified and cached during manifest loading are parsed directly from memory without re-reading.
fn parse_sources<'a>(
    files: &'a BTreeSet<PathBuf>,
    dep_file_ns: &BTreeMap<PathBuf, (String, Vec<String>)>,
    cached_sources: &BTreeMap<PathBuf, String>,
    starts: &mut BTreeMap<u32, &'a str>,
    dep_symbols: &mut BTreeMap<(&'static str, String), DepSymbolOrigin>,
) -> Result<Module, Vec<SymbolSpanDiagnostic>> {
    let paths: Vec<&'a PathBuf> = files.iter().collect();
    let results = sal_core::parallel::par_map(&paths, 4, |&path| {
        let file = path.to_str().ok_or_else(|| vec![SymbolSpanDiagnostic::plain("", format!("non-UTF-8 source path: {}", path.display()))])?;
        let owned_raw;
        let raw: &str = if let Some(cached) = cached_sources.get(path) {
            cached.as_str()
        } else {
            owned_raw = read_source_file(path)
                .map_err(|e| vec![SymbolSpanDiagnostic::plain("", format!("error reading `{file}`: {e}"))])?;
            owned_raw.as_str()
        };
        let src = sal_core::lexer::strip_bom(raw);
        let mut parsed = parse_module(src).map_err(|e| {
            vec![SymbolSpanDiagnostic {
                file: file.to_string(),
                line: e.line,
                col: e.col,
                symbol: None,
                message: format!("parse error: {}", e.message),
                suggestion: None,
            }]
        })?;
        let forged = crate::stdlib_resolve::provenance_errors(path, &parsed);
        if !forged.is_empty() {
            return Err(forged.into_iter().map(|m| SymbolSpanDiagnostic::plain("", m)).collect::<Vec<_>>());
        }
        let dep_meta = dep_file_ns.get(path);
        if let Some((_, ns_segments)) = dep_meta {
            mount_dep_namespace(&mut parsed, ns_segments);
        }
        let mut lines = sal_core::lexer::count_lines(src);
        if !src.ends_with('\n') { lines = lines.saturating_add(1); }
        let lines = u32::try_from(lines).map_err(|_| vec![SymbolSpanDiagnostic::plain(file, "too many lines")])?;
        Ok((file, dep_meta.map(|(ns, _)| ns.as_str()), parsed, lines))
    });
    let mut parsed_files: Vec<Module> = Vec::with_capacity(results.len());
    let mut line = 1u32;
    for res in results {
        let (file, dep_ns, mut parsed, lines) = res?;
        if let Some(ns) = dep_ns {
            for item in &parsed.items {
                if !matches!(item, sal_core::ast::Item::Use(_)) {
                    let span = item.span();
                    dep_symbols.insert(
                        (item.namespace(), item.qualified_name()),
                        DepSymbolOrigin { dep_namespace: ns.to_string(), file: file.to_string(), line: span.line, col: span.col },
                    );
                }
            }
        }
        starts.insert(line, file);
        parsed.offset_lines(line.saturating_sub(1));
        parsed_files.push(parsed);
        line = line.checked_add(lines).ok_or_else(|| vec![SymbolSpanDiagnostic::plain(file, "too many lines")])?;
    }
    sal_core::expand_uses_in_files_owned(parsed_files).map_err(|err| {
        err.diagnostics
            .into_iter()
            .map(|d| {
                let (file, local) = origin(starts, d.line);
                SymbolSpanDiagnostic {
                    file: file.to_string(),
                    line: local,
                    col: d.col,
                    symbol: (!d.symbol.is_empty()).then_some(d.symbol),
                    message: d.message,
                    suggestion: d.suggestion,
                }
            })
            .collect()
    })
}

// @sace-calls origin
/// Rewrites every merged-module `(bound at line N)` in a diagnostic reported in `file` into its
/// file-local line (`(bound at other.sal:L)` when the binding is in another file).
fn localize_bound_lines(starts: &BTreeMap<u32, &str>, file: &str, message: &str) -> String {
    const NEEDLE: &str = "(bound at line ";
    let mut out = String::with_capacity(message.len());
    let mut rest = message;
    while let Some(at) = rest.find(NEEDLE) {
        let after = &rest[at + NEEDLE.len()..];
        let digits = after.find(|c: char| !c.is_ascii_digit()).unwrap_or(after.len());
        out.push_str(&rest[..at]);
        match after[..digits].parse::<u32>() {
            Ok(line) if after[digits..].starts_with(')') => {
                let (bound_file, local) = origin(starts, line);
                let place = if bound_file == file { format!("line {local}") } else { format!("{bound_file}:{local}") };
                out.push_str("(bound at ");
                out.push_str(&place);
            }
            _ => out.push_str(&rest[at..at + NEEDLE.len() + digits]),
        }
        rest = &after[digits..];
    }
    out.push_str(rest);
    out
}

/// Parse and check `inputs` for compiled targets (see [`check_module_native`]).
// @sace-calls collect_files
// @sace-calls parse_sources
// @sace-calls check_module_native_owned
// @sace-calls localize_bound_lines
// @sace-calls plain
fn load(inputs: &[String]) -> Result<Loaded, Vec<SymbolSpanDiagnostic>> {
    let collected = collect_files(inputs).map_err(|e| vec![SymbolSpanDiagnostic::plain("", e)])?;
    let mut starts = BTreeMap::new();
    let mut dep_symbols = BTreeMap::new();
    let start = Instant::now();
    let module = parse_sources(
        &collected.files,
        &collected.dep_file_ns,
        &collected.cached_sources,
        &mut starts,
        &mut dep_symbols,
    )?;
    let anchor = starts.get(&1).ok_or_else(|| vec![SymbolSpanDiagnostic::plain("", "missing source path")])?.to_string();
    let module = check_module_native_owned(module).map_err(|err| {
        err.diagnostics
            .into_iter()
            .map(|d| {
                let (file, line) = origin(&starts, d.line);
                SymbolSpanDiagnostic {
                    file: file.to_string(),
                    line,
                    col: d.col,
                    symbol: (!d.symbol.is_empty()).then_some(d.symbol),
                    message: localize_bound_lines(&starts, file, &d.message),
                    suggestion: d.suggestion,
                }
            })
            .collect::<Vec<_>>()
    })?;
    let sources = sal_mir::debug_map::DebugSources { starts: starts.into_iter().map(|(line, file)| (line, file.to_string())).collect() };
    Ok(Loaded { module, check_us: start.elapsed().as_micros(), anchor, sources, manifest: collected.manifest, dep_symbols })
}

// @sace-calls load
// @sace-calls emit_diagnostics
pub(crate) fn load_projection(inputs: &[String]) -> Result<Loaded, ExitCode> {
    load(inputs).map_err(|diags| {
        emit_diagnostics(&diags);
        ExitCode::FAILURE
    })
}
