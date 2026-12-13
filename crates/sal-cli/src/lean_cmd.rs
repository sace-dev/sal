//! `sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <file.sal>`:
//! Lean 4 extraction of a module's pure fragment and, with `--prove`, a Lean kernel check of
//! every obligation through [`lean_check_run`] (the check `sal prove --lean` uses too). A prove
//! run fails unless `lean` reports no error at all and every theorem is in the kernel
//! environment as a theorem depending on no axiom outside `propext`, `Classical.choice` and
//! `Quot.sound` (`native` mode also admits the compiler-trust axioms of `native_decide`).
//! `-o` receives the extraction itself; Lean checks a copy in a private scratch directory.

use crate::lean_check::lean_check_run;
use crate::load_and_check;
use sal_codegen::emit::{LeanEmitOptions, LeanEmitted, emit_lean_from_module};
use sal_core::Module;
use sal_core::ast::{Item, qualify};
use std::collections::BTreeSet;
use std::hash::{BuildHasher, Hasher, RandomState};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// The standard axioms every kernel-mode theorem may use.
pub(crate) const LEAN_STD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The extra axioms `--prove=native` admits (`native_decide` / `bv_decide` trust the compiler).
const LEAN_NATIVE_AXIOMS: [&str; 2] = ["Lean.ofReduceBool", "Lean.trustCompiler"];

/// The Lean toolchain `sal emit lean` targets (used through an `elan` proxy).
const LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LeanProveMode {
    Off,
    Kernel,
    Native,
}

struct LeanRequest {
    prove: LeanProveMode,
    allow_unproved: bool,
    entries: Vec<String>,
    out: Option<String>,
    input: Vec<String>,
}

fn lean_flags(args: &[String]) -> Result<LeanRequest, ExitCode> {
    let mut req = LeanRequest { prove: LeanProveMode::Off, allow_unproved: false, entries: Vec::new(), out: None, input: Vec::new() };
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--prove" | "--prove=kernel" => req.prove = LeanProveMode::Kernel,
            "--prove=native" => req.prove = LeanProveMode::Native,
            "--allow-unproved" => req.allow_unproved = true,
            "--entry" | "-o" => {
                let Some(v) = it.next() else {
                    eprintln!("`{arg}` needs a value");
                    return Err(ExitCode::FAILURE);
                };
                if arg == "-o" { req.out = Some(v.clone()) } else { req.entries.push(v.clone()) }
            }
            flag if flag.starts_with('-') => {
                eprintln!("unknown `sal emit lean` flag `{flag}`");
                return Err(ExitCode::FAILURE);
            }
            path => req.input.push(path.to_owned()),
        }
    }
    if req.input.is_empty() {
        eprintln!("usage: sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <path>...");
        return Err(ExitCode::FAILURE);
    }
    Ok(req)
}

/// The Lean namespace of a source file: its stem in `UpperCamelCase` (`SalExtract` if empty).
pub(crate) fn lean_namespace(path: &str) -> String {
    let stem = Path::new(path).file_stem().map_or_else(String::new, |s| s.to_string_lossy().into_owned());
    let mut out = String::new();
    let mut upper = true;
    for c in stem.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(if upper { c.to_ascii_uppercase() } else { c });
            upper = false;
        } else {
            upper = true;
        }
    }
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) { format!("SalExtract{out}") } else { out }
}

/// `lean`: `$SAL_LEAN`, else the `elan` proxy pinned to [`LEAN_TOOLCHAIN`], else `lean` on `PATH`.
pub(crate) fn lean_command() -> Command {
    if let Some(path) = std::env::var_os("SAL_LEAN") {
        return Command::new(path);
    }
    let elan = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan/bin/lean"));
    match elan {
        Some(p) if p.exists() => {
            let mut cmd = Command::new(p);
            cmd.arg(format!("+{LEAN_TOOLCHAIN}"));
            cmd
        }
        _ => Command::new("lean"),
    }
}

/// A fresh, unguessable marker line for the axiom block (`[A-Za-z0-9_]` only): two hashes
/// keyed by `RandomState`, which the standard library seeds from OS randomness.
pub(crate) fn lean_axiom_marker() -> String {
    let mut h = RandomState::new().build_hasher();
    h.write_u32(std::process::id());
    format!("SAL_AXIOM_REPORT_{:016x}{:016x}", h.finish(), RandomState::new().hash_one(std::process::id()))
}

/// Laws `--entry` leaves out of the extraction (all of them are kept without entries).
pub(crate) fn lean_skipped_laws(module: &Module, entries: &[String]) -> Vec<String> {
    if entries.is_empty() {
        return Vec::new();
    }
    let laws = module.items.iter().filter_map(|i| if let Item::Law(l) = i { Some(l) } else { None });
    let kept = |l: &sal_core::ast::LawDecl| entries.iter().any(|e| *e == l.name || *e == qualify(&l.namespace, &l.name));
    laws.filter(|l| !kept(l)).map(|l| qualify(&l.namespace, &l.name)).collect()
}

/// Kernel-checks `emitted` (see [`lean_check_run`]); the elapsed milliseconds and the axioms used.
fn lean_prove(emitted: &LeanEmitted, mode: LeanProveMode) -> Result<(u128, BTreeSet<String>), String> {
    let native: &[&str] = if mode == LeanProveMode::Native { &LEAN_NATIVE_AXIOMS } else { &[] };
    let allowed: Vec<&str> = LEAN_STD_AXIOMS.iter().chain(native).copied().collect();
    let run = lean_check_run(emitted, "emit-lean", &allowed, None)?;
    if !run.clean || !run.rejected.is_empty() {
        let why: Vec<String> = run.rejected.iter().map(|(t, w)| format!("theorem `{t}`: {w}")).chain(run.errors.iter().cloned()).take(40).collect();
        return Err(format!("lean rejected the extraction:\n{}", why.join("\n")));
    }
    Ok((run.ms, run.accepted.into_values().flatten().collect()))
}

/// Writes `source` to `out`, or prints it.
fn lean_write_or_print(out: Option<&str>, source: &str) -> ExitCode {
    let Some(path) = out else {
        crate::output::write(format_args!("{source}"));
        return ExitCode::SUCCESS;
    };
    match std::fs::write(path, source) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("cannot write {path}: {e}");
            ExitCode::FAILURE
        }
    }
}

/// `sal emit lean ...` (arguments after `lean`).
// @sace-calls lean_namespace
// @sace-calls lean_prove
// @sace-calls lean_skipped_laws
// @sace-calls lean_write_or_print
pub(crate) fn cmd_emit_lean(args: &[String]) -> ExitCode {
    let Ok(req) = lean_flags(args) else { return ExitCode::FAILURE };
    let Ok(crate::source::Loaded { module, .. }) = load_and_check(&req.input) else { return ExitCode::FAILURE };
    // Preserve single-file extraction names, but never derive a namespace from a directory.
    let label = match req.input.as_slice() {
        [path] if Path::new(path).is_file() => path.as_str(),
        _ => "SalExtract.sal",
    };
    let opts = LeanEmitOptions { namespace: lean_namespace(label), source: label.replace(['\r', '\n'], " "), allow_unproved: req.allow_unproved, ..LeanEmitOptions::default() };
    let skipped = lean_skipped_laws(&module, &req.entries);
    if !skipped.is_empty() {
        eprintln!("note: skipped {} law(s) not named by --entry (not extracted or proved): {}", skipped.len(), skipped.join(", "));
    }
    let entries: Vec<&str> = req.entries.iter().map(String::as_str).collect();
    let emitted = match emit_lean_from_module(&module, (!entries.is_empty()).then_some(entries.as_slice()), &opts) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("emit error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if req.prove == LeanProveMode::Off {
        return lean_write_or_print(req.out.as_deref(), &emitted.source);
    }
    if let Some(out) = &req.out {
        let written = Path::new(out).parent().filter(|p| !p.as_os_str().is_empty()).map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(out, &emitted.source));
        if let Err(e) = written {
            eprintln!("cannot write {out}: {e}");
            return ExitCode::FAILURE;
        }
    }
    match lean_prove(&emitted, req.prove) {
        Ok((ms, axioms)) => {
            let mode = if req.prove == LeanProveMode::Native { "native" } else { "kernel" };
            crate::output::line!("proved {} theorem(s) with lean ({mode} mode) in {ms} ms", emitted.theorems.len());
            crate::output::line!("axioms: {}", axioms.into_iter().collect::<Vec<_>>().join(", "));
            if !emitted.obligations.is_empty() {
                crate::output::line!("unproved obligations: {} ({})", emitted.obligations.len(), emitted.obligations.join(", "));
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("prove error: {e}");
            ExitCode::FAILURE
        }
    }
}
