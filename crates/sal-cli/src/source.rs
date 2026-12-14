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

fn origin<'a>(starts: &BTreeMap<u32, &'a str>, line: u32) -> (&'a str, u32) {
    starts.range(..=line).next_back().map_or(("<module>", line), |(&start, &file)| {
        (file, line - start + 1)
    })
}

fn parse_sources<'a>(files: &'a BTreeSet<PathBuf>, starts: &mut BTreeMap<u32, &'a str>) -> Result<Module, String> {
    let mut joined = String::new();
    let mut line = 1u32;
    for path in files {
        let file = path.to_str().ok_or_else(|| format!("non-UTF-8 source path: {}", path.display()))?;
        let src = fs::read_to_string(path).map_err(|e| format!("error reading `{file}`: {e}"))?;
        // Validate complete items before joining: no namespace, comment or missing
        // end may capture declarations from the following projection.
        let parsed = parse_module(&src).map_err(|e| format!("{file}:{}:{} parse error: {}", e.line, e.col, e.message))?;
        starts.insert(line, file);
        if files.len() == 1 {
            return Ok(parsed);
        }
        joined.push_str(&src);
        if !src.ends_with('\n') {
            joined.push('\n');
        }
        let lines = u32::try_from(src.lines().count().max(1)).map_err(|_| "too many lines")?;
        line = line.checked_add(lines).ok_or("too many lines")?;
    }
    parse_module(&joined).map_err(|e| {
        let (file, local) = origin(starts, e.line);
        format!("{file}:{local}:{} parse error: {}", e.col, e.message)
    })
}

/// Parse and check `inputs` for compiled targets (see [`check_module_native`]).
// @sace-calls check_module_native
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
            messages.push(format!("{file}:{line}:{} [{}] {}", d.col, d.symbol, d.message));
            if let Some(s) = d.suggestion {
                messages.push(format!("  hint: {s}"));
            }
        }
        return Err(messages.join("\n"));
    }
    Ok(Loaded { module, check_us: start.elapsed().as_micros(), anchor })
}

pub(crate) fn load_projection(inputs: &[String]) -> Result<Loaded, ExitCode> {
    load(inputs).map_err(|e| {
        eprintln!("{e}");
        ExitCode::FAILURE
    })
}
