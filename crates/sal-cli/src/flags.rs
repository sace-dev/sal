//! Shared CLI flag cursor, `--entry` tree-shaking, and input-presence checks.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use sal_codegen::mir::retain_reachable_items;
use sal_core::Module;

/// Cursor over CLI arguments supporting both `--flag value` and `--flag=value`.
pub(crate) struct ArgCursor<'a> {
    args: &'a [String],
    idx: usize,
}

impl<'a> ArgCursor<'a> {
    pub(crate) const fn new(args: &'a [String]) -> Self {
        Self { args, idx: 0 }
    }

    /// Returns `(flag_or_arg, inline_value)` for the next argument.
    /// Only `--...` flags split on `=`, so file paths containing `=` stay intact.
    pub(crate) fn next_arg(&mut self) -> Option<(&'a str, Option<&'a str>)> {
        let raw = self.args.get(self.idx)?.as_str();
        self.idx += 1;
        if raw.starts_with("--")
            && let Some((flag, val)) = raw.split_once('=')
        {
            return Some((flag, Some(val)));
        }
        Some((raw, None))
    }

    /// Consumes a required value for `flag` (either `inline` or the following argument).
    pub(crate) fn value(&mut self, flag: &str, inline: Option<&'a str>) -> Result<&'a str, String> {
        if let Some(val) = inline {
            return Ok(val);
        }
        let Some(val) = self.args.get(self.idx) else {
            return Err(format!("`{flag}` requires a value"));
        };
        self.idx += 1;
        Ok(val.as_str())
    }

    /// Consumes `--entry <fn>` / `--entry=<fn>` into `entries`, returning `true` if matched.
    pub(crate) fn take_entry(&mut self, flag: &str, inline: Option<&'a str>, entries: &mut Vec<String>) -> Result<bool, String> {
        if flag != "--entry" {
            return Ok(false);
        }
        entries.push(self.value(flag, inline)?.to_owned());
        Ok(true)
    }
}

/// Rejects an empty CLI input list unless `--stdlib` or `--manifest` is active.
pub(crate) fn require_inputs(inputs: &[String], usage_line: Option<&str>) -> Result<(), ExitCode> {
    if !inputs.is_empty() || crate::stdlib_resolve::active() || crate::manifest::manifest_active() {
        return Ok(());
    }
    match usage_line {
        Some(msg) => eprintln!("{msg}"),
        None => crate::usage(),
    }
    Err(ExitCode::FAILURE)
}

/// Tree-shakes `module` to `entries` when non-empty, reporting failures with `err_prefix`.
pub(crate) fn shake_entries(module: &Module, entries: &[String], err_prefix: &str) -> Result<Option<Module>, ExitCode> {
    if entries.is_empty() {
        return Ok(None);
    }
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    retain_reachable_items(module, &roots).map(Some).map_err(|e| {
        eprintln!("{err_prefix}: {e}");
        ExitCode::FAILURE
    })
}

/// Formats a flag (with optional inline `=value`) for error diagnostics.
pub(crate) fn format_flag(flag: &str, inline: Option<&str>) -> String {
    inline.map_or_else(|| flag.to_owned(), |v| format!("{flag}={v}"))
}

// @sace-calls prebuilt_runtime_dirs
/// Copies the first prebuilt `archive_name` (optionally checking `out`'s directory first, then
/// [`prebuilt_runtime_dirs`]) beside `out`, skipping the copy if already the same canonical file.
pub(crate) fn stage_prebuilt_archive(out: &Path, archive_name: &str, include_out_dir: bool) -> Option<PathBuf> {
    let staged = out.with_file_name(archive_name);
    let mut dirs = Vec::new();
    if include_out_dir {
        dirs.push(staged.parent().map(Path::to_path_buf).unwrap_or_default());
    }
    dirs.extend(prebuilt_runtime_dirs());
    let found = dirs.into_iter().map(|d| d.join(archive_name)).find(|p| p.is_file())?;
    let same = fs::canonicalize(&found).ok().zip(fs::canonicalize(&staged).ok()).is_some_and(|(a, b)| a == b);
    if !same {
        fs::copy(&found, &staged).ok()?;
    }
    Some(staged)
}

/// Where a relocated `sal` looks for prebuilt staticlib archives (`libsal_rt.a`,
/// `libsal_stdlib_ffi.a`): next to the executable, in its `../lib`, then in
/// `$CARGO_TARGET_DIR/{release,debug}` and `./target/{release,debug}`.
fn prebuilt_runtime_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let exe = std::env::current_exe().ok();
    if let Some(exe_dir) = exe.as_deref().and_then(Path::parent) {
        dirs.push(exe_dir.to_path_buf());
        dirs.push(exe_dir.join("..").join("lib"));
    }
    let roots = [std::env::var_os("CARGO_TARGET_DIR").map(PathBuf::from), Some(PathBuf::from("target"))];
    for root in roots.into_iter().flatten() {
        dirs.extend(["release", "debug"].map(|profile| root.join(profile)));
    }
    dirs
}
