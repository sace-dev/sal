//! File boundaries only affect diagnostics. All downstream passes see one module.

use sal_core::{Module, check_module_native, parse_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

pub(crate) struct Loaded {
    pub module: Module,
    pub check_us: u128,
    /// A real source file, never a concatenated argument list.
    pub anchor: String,
    /// First joined line of each source file (`-g` locations).
    pub sources: sal_mir::debug_map::DebugSources,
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

/// Expand only immediate children; never follow directory links while walking.
fn collect_files(inputs: &[String]) -> Result<BTreeSet<PathBuf>, String> {
    let mut files = BTreeSet::new();
    for input in inputs {
        let path = Path::new(input);
        let meta = fs::symlink_metadata(path).map_err(|e| format!("error reading `{input}`: {e}"))?;
        if meta.is_dir() {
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
    Ok(files)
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

// @sace-calls read_source_file
// @sace-calls strip_bom
// @sace-calls count_lines
fn parse_sources<'a>(files: &'a BTreeSet<PathBuf>, starts: &mut BTreeMap<u32, &'a str>) -> Result<Module, String> {
    let mut joined = String::new();
    let mut line = 1u32;
    for path in files {
        let file = path.to_str().ok_or_else(|| format!("non-UTF-8 source path: {}", path.display()))?;
        let raw = read_source_file(path).map_err(|e| format!("error reading `{file}`: {e}"))?;
        // A UTF-8 byte order mark is an encoding marker, not source text (the lexer drops only a
        // leading one, so a later file's mark must go before joining).
        let src = sal_core::lexer::strip_bom(&raw);
        // Validate complete items before joining: no namespace, comment or missing
        // end may capture declarations from the following projection.
        let parsed = parse_module(src).map_err(|e| format!("{file}:{}:{} parse error: {}", e.line, e.col, e.message))?;
        starts.insert(line, file);
        if files.len() == 1 {
            return Ok(parsed);
        }
        let chunk = joined.len();
        joined.push_str(src);
        if !src.ends_with('\n') {
            joined.push('\n');
        }
        // Lines counted exactly as the lexer counts them (`str::lines` misses a lone `\r` and the
        // Unicode breaks), over the text actually joined: later files' diagnostics and `-g` lines.
        let lines = sal_core::lexer::count_lines(joined.get(chunk..).unwrap_or_default());
        let lines = u32::try_from(lines).map_err(|_| "too many lines")?;
        line = line.checked_add(lines).ok_or("too many lines")?;
    }
    parse_module(&joined).map_err(|e| {
        let (file, local) = origin(starts, e.line);
        format!("{file}:{local}:{} parse error: {}", e.col, e.message)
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
// @sace-calls check_module_native
// @sace-calls localize_bound_lines
fn load(inputs: &[String]) -> Result<Loaded, String> {
    let files = collect_files(inputs)?;
    let mut starts = BTreeMap::new();
    let start = Instant::now();
    let module = parse_sources(&files, &mut starts)?;
    let anchor = starts.get(&1).ok_or("missing source path")?.to_string();
    if let Err(err) = check_module_native(&module) {
        let mut messages = Vec::new();
        for d in err.diagnostics {
            let (file, line) = origin(&starts, d.line);
            messages.push(format!("{file}:{line}:{} [{}] {}", d.col, d.symbol, localize_bound_lines(&starts, file, &d.message)));
            if let Some(s) = d.suggestion {
                messages.push(format!("  hint: {s}"));
            }
        }
        return Err(messages.join("\n"));
    }
    let sources = sal_mir::debug_map::DebugSources { starts: starts.into_iter().map(|(line, file)| (line, file.to_string())).collect() };
    Ok(Loaded { module, check_us: start.elapsed().as_micros(), anchor, sources })
}

pub(crate) fn load_projection(inputs: &[String]) -> Result<Loaded, ExitCode> {
    load(inputs).map_err(|e| {
        eprintln!("{e}");
        ExitCode::FAILURE
    })
}
