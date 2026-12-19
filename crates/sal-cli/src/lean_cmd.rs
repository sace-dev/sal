//! `sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <file.sal>`:
//! Lean 4 extraction of a module's pure fragment and, with `--prove`, a Lean kernel check of
//! every obligation through [`lean_check_run`] (the check `sal prove --lean` uses too). A prove
//! run fails unless `lean` reports no error at all and every theorem is in the kernel
//! environment as a theorem depending on no axiom outside `propext`, `Classical.choice` and
//! `Quot.sound` (`native` mode also admits the compiler-trust axioms of `native_decide`).
//! `-o` receives the extraction itself; Lean checks a copy in a private scratch directory.
//! `--allow-unproved` leaves out (and names) what cannot be extracted, and with `--prove` it
//! demotes only the theorems Lean rejects to unproved obligations, keeping every proved one.

use crate::lean_check::lean_check_run;
use crate::flags::{ArgCursor, require_inputs};
use crate::load_and_check;
use sal_codegen::emit::{LeanEmitOptions, LeanEmitted, emit_lean, emit_lean_from_module};
use sal_core::Module;
use sal_mir::fir::{FirModule, lower_spec_to_fir_partial};
use sal_mir::spec::lower_module_to_spec_mir;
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

// @sace-calls require_inputs
fn lean_flags(args: &[String]) -> Result<LeanRequest, ExitCode> {
    let mut req = LeanRequest { prove: LeanProveMode::Off, allow_unproved: false, entries: Vec::new(), out: None, input: Vec::new() };
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        match cur.take_entry(flag, inline, &mut req.entries) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(e) => {
                eprintln!("{e}");
                return Err(ExitCode::FAILURE);
            }
        }
        match flag {
            "--prove" => match inline {
                None | Some("kernel") => req.prove = LeanProveMode::Kernel,
                Some("native") => req.prove = LeanProveMode::Native,
                Some(v) => {
                    eprintln!("unknown `sal emit lean` flag `--prove={v}`");
                    return Err(ExitCode::FAILURE);
                }
            },
            "--allow-unproved" if inline.is_none() => req.allow_unproved = true,
            "-o" => {
                let val = cur.value(flag, inline).map_err(|e| {
                    eprintln!("{e}");
                    ExitCode::FAILURE
                })?;
                req.out = Some(val.to_owned());
            }
            other if other.starts_with('-') => {
                let shown = crate::flags::format_flag(other, inline);
                eprintln!("unknown `sal emit lean` flag `{shown}`");
                return Err(ExitCode::FAILURE);
            }
            path => req.input.push(path.to_owned()),
        }
    }
    require_inputs(&req.input, Some("usage: sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <path>..."))?;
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
/// With `demote`, the theorems to retry as unproved obligations instead of an error (see
/// [`lean_prove_demoting`]): those Lean rejected outright, else every one rejected.
// @sace-calls lean_diag_brief
fn lean_prove(emitted: &LeanEmitted, mode: LeanProveMode, demote: Option<&BTreeSet<String>>) -> Result<LeanVerdict, String> {
    let native: &[&str] = if mode == LeanProveMode::Native { &LEAN_NATIVE_AXIOMS } else { &[] };
    let allowed: Vec<&str> = LEAN_STD_AXIOMS.iter().chain(native).copied().collect();
    let run = lean_check_run(emitted, "emit-lean", &allowed, None)?;
    if run.clean && run.rejected.is_empty() {
        return Ok(LeanVerdict::Proved(run.ms, run.accepted.into_values().flatten().collect()));
    }
    if let Some(done) = demote {
        let fresh = |hard: bool| run.rejected.iter().filter(|(t, w)| !done.contains(*t) && (!hard || !w.contains("sorryAx"))).map(|(t, _)| t.clone()).collect::<Vec<_>>();
        let failed = Some(fresh(true)).filter(|f| !f.is_empty()).unwrap_or_else(|| fresh(false));
        if !failed.is_empty() {
            return Ok(LeanVerdict::Demote(run.ms, failed));
        }
    }
    let why: Vec<String> = run.rejected.iter().map(|(t, w)| format!("theorem `{t}`: {w}\n{}", crate::lean_diag::lean_diag_brief(emitted, t, w))).chain(run.errors.iter().cloned()).take(40).collect();
    Err(format!("lean rejected the extraction:\n{}", why.join("\n")))
}

/// What one [`lean_prove`] run concluded (milliseconds first).
enum LeanVerdict {
    /// Every theorem proved, with the axioms used.
    Proved(u128, BTreeSet<String>),
    /// These theorems failed: retry with them as unproved obligations.
    Demote(u128, Vec<String>),
}

/// Lean runs `--prove --allow-unproved` may spend demoting rejected theorems.
const LEAN_DEMOTE_ROUNDS: usize = 4;

// @sace-calls lean_prove
// @sace-calls emit_lean
/// `--prove --allow-unproved`: kernel-checks the extraction of `fir`, demotes each theorem Lean
/// rejects (and nothing else) to an unproved obligation and checks again, so one unprovable
/// obligation never discards the theorems that do prove.
fn lean_prove_demoting(fir: &FirModule, opts: &LeanEmitOptions, mode: LeanProveMode) -> Result<(LeanEmitted, u128, BTreeSet<String>), String> {
    let mut opts = LeanEmitOptions { allow_unproved: false, ..opts.clone() };
    let mut total = 0;
    for _ in 0..LEAN_DEMOTE_ROUNDS {
        let emitted = emit_lean(fir, &opts).map_err(|e| e.to_string())?;
        match lean_prove(&emitted, mode, Some(&opts.unproved))? {
            LeanVerdict::Proved(ms, axioms) => return Ok((emitted, total + ms, axioms)),
            LeanVerdict::Demote(ms, failed) => {
                total += ms;
                opts.unproved.extend(failed);
            }
        }
    }
    Err(format!("lean still rejects the extraction after {LEAN_DEMOTE_ROUNDS} rounds of demoting rejected theorems"))
}

// @sace-calls lean_prune_unsupported
// @sace-calls lower_spec_to_fir_partial
/// `--allow-unproved`: the module's `FIR` without the functions and laws `FIR` or the Lean
/// extraction cannot handle (named on stderr), instead of failing the whole module.
fn lean_partial_fir(module: &Module, entries: Option<&[&str]>, opts: &LeanEmitOptions) -> Result<FirModule, String> {
    let spec = lower_module_to_spec_mir(module, entries).map_err(|e| e.to_string())?;
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    let (kept, _) = crate::prove_lean::lean_prune_unsupported(&fir, opts);
    let has = |n: &String| kept.function(n).is_some() || kept.law(n).is_some();
    let names = fir.functions.iter().map(|f| &f.name).chain(fir.laws.iter().map(|l| &l.name));
    let left: Vec<String> = skipped.iter().map(|(n, e)| format!("{n} ({e})")).chain(names.filter(|n| !has(n)).map(|n| format!("{n} (not extractable)"))).collect();
    if !left.is_empty() {
        eprintln!("note: --allow-unproved left {} item(s) out of the extraction: {}", left.len(), left.join(", "));
    }
    Ok(kept)
}

// @sace-calls lean_write_out
/// Writes `source` to `out`, or prints it.
fn lean_write_or_print(out: Option<&str>, source: &str) -> ExitCode {
    if out.is_none() {
        crate::output::write(format_args!("{source}"));
        return ExitCode::SUCCESS;
    }
    match lean_write_out(out, source) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

/// Writes `source` to `out` (creating its directory) before a prove run, if `-o` was given.
fn lean_write_out(out: Option<&str>, source: &str) -> Result<(), String> {
    let Some(out) = out else { return Ok(()) };
    let dir = Path::new(out).parent().filter(|p| !p.as_os_str().is_empty());
    dir.map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(out, source)).map_err(|e| format!("cannot write {out}: {e}"))
}

/// `sal emit lean ...` (arguments after `lean`).
// @sace-calls lean_namespace
// @sace-calls lean_prove
// @sace-calls lean_skipped_laws
// @sace-calls lean_write_or_print
// @sace-calls lean_partial_fir
// @sace-calls lean_prove_demoting
// @sace-calls lean_write_out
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
    let entries = (!entries.is_empty()).then_some(entries.as_slice());
    // `--allow-unproved` extracts what it can: unsupported items are left out, not fatal.
    let partial = if req.allow_unproved { lean_partial_fir(&module, entries, &opts).map(Some) } else { Ok(None) };
    let emitted = match &partial {
        Ok(Some(fir)) => emit_lean(fir, &opts).map_err(|e| e.to_string()),
        Ok(None) => emit_lean_from_module(&module, entries, &opts).map_err(|e| e.to_string()),
        Err(e) => Err(e.clone()),
    };
    let emitted = match emitted {
        Ok(e) => e,
        Err(e) => {
            eprintln!("emit error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if req.prove == LeanProveMode::Off {
        return lean_write_or_print(req.out.as_deref(), &emitted.source);
    }
    let proved = match &partial {
        Ok(Some(fir)) => lean_prove_demoting(fir, &opts, req.prove).and_then(|p| lean_write_out(req.out.as_deref(), &p.0.source).map(|()| p)),
        _ => lean_write_out(req.out.as_deref(), &emitted.source).and_then(|()| lean_prove(&emitted, req.prove, None)).and_then(|v| match v {
            LeanVerdict::Proved(ms, axioms) => Ok((emitted, ms, axioms)),
            LeanVerdict::Demote(..) => Err("lean rejected the extraction".to_string()),
        }),
    };
    match proved {
        Ok((emitted, ms, axioms)) => {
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
