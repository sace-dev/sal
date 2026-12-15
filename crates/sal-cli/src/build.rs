//! `sal build` subcommand — standalone native `.o` (Cranelift AOT dev builds, or LLVM `--release`
//! `-O3` / `--size` `-Oz` builds via `SAL-MIR`) and WebAssembly 1.0 `.wasm` + `.mjs` builds, plus
//! `sal emit llvm` textual LLVM IR (with `--proofs`, exactly the IR `sal build --release
//! --proofs` compiles).

use crate::load_and_check;
use sal_codegen::aot::{RuntimeLinkInfo, ensure_runtime_staticlib_for_object};
use sal_codegen::mir::retain_reachable_items;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_wasm};
use sal_codegen::llvm::elide::elide_proved_contracts;
use sal_mir::debug_map::DebugSources;
use sal_mir::facts::ProvedFacts;
use sal_prove::cache::hmac::hmac_load_key;
use sal_prove::facts_sig::verify_signed_facts;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuildTarget {
    Native,
    Wasm,
}

struct BuildRequest {
    target: BuildTarget,
    input: Vec<String>,
    out: String,
    release: bool,
    size: bool,
    entries: Vec<String>,
    /// `--proofs <facts>`: elide the contract checks `sal prove --emit-facts` proved.
    proofs: Option<String>,
    /// `--elide=smt`: also elide on two-solver SMT facts.
    elide_smt: bool,
    /// `-g`: DWARF and located traps (LLVM builds); the source files once loaded.
    debug: Option<DebugSources>,
}

const BUILD_USAGE: &str =
    "usage: sal build [--target native|wasm] [--release] [--size] [-g] [--proofs <facts> [--elide=smt]] [--entry <fn>]... <path>... -o <out_path>";

/// Parse `--entry <fn>` / `--entry=<fn>` at `args[idx]`; returns how many arguments were consumed.
pub(crate) fn parse_entry_flag(args: &[String], idx: usize, entries: &mut Vec<String>) -> Result<usize, ExitCode> {
    let arg = args[idx].as_str();
    if arg == "--entry" {
        let Some(val) = args.get(idx + 1) else {
            eprintln!("error: `--entry` requires a function name");
            return Err(ExitCode::FAILURE);
        };
        entries.push(val.clone());
        return Ok(2);
    }
    if let Some(val) = arg.strip_prefix("--entry=") {
        entries.push(val.to_string());
        return Ok(1);
    }
    Ok(0)
}

fn parse_target(raw: &str) -> Result<BuildTarget, ExitCode> {
    match raw {
        "native" => Ok(BuildTarget::Native),
        "wasm" => Ok(BuildTarget::Wasm),
        other => {
            eprintln!("error: unknown build target `{other}` (expected `native` or `wasm`)");
            Err(ExitCode::FAILURE)
        }
    }
}

fn parse_cli_flags(args: &[String]) -> Result<BuildRequest, ExitCode> {
    let mut target = BuildTarget::Native;
    let mut input = Vec::new();
    let mut out: Option<String> = None;
    let (mut release, mut size, mut entries) = (false, false, Vec::new());
    let (mut proofs, mut elide_smt, mut debug) = (None, false, None);
    let mut idx = 0;

    while idx < args.len() {
        let arg = args[idx].as_str();
        let consumed = parse_entry_flag(args, idx, &mut entries)?;
        if consumed > 0 {
            idx += consumed;
        } else if arg == "-g" {
            debug = Some(DebugSources::default());
            idx += 1;
        } else if arg == "--release" || arg == "--size" {
            release = true;
            size |= arg == "--size";
            idx += 1;
        } else if arg == "--target" {
            let Some(val) = args.get(idx + 1) else {
                eprintln!("error: `--target` requires `native` or `wasm`");
                return Err(ExitCode::FAILURE);
            };
            target = parse_target(val)?;
            idx += 2;
        } else if let Some(val) = arg.strip_prefix("--target=") {
            target = parse_target(val)?;
            idx += 1;
        } else if arg == "--proofs" {
            let Some(val) = args.get(idx + 1) else {
                eprintln!("error: `--proofs` requires a facts file (`sal prove --emit-facts`)");
                return Err(ExitCode::FAILURE);
            };
            proofs = Some(val.clone());
            idx += 2;
        } else if arg == "--elide=smt" || arg == "--elide=certified" {
            elide_smt = arg == "--elide=smt";
            idx += 1;
        } else if arg == "-o" || arg == "--out" {
            let Some(val) = args.get(idx + 1) else {
                eprintln!("error: `{arg}` requires an output path");
                return Err(ExitCode::FAILURE);
            };
            out = Some(val.clone());
            idx += 2;
        } else if arg.starts_with('-') {
            eprintln!("error: unknown option `{arg}` for `sal build`");
            return Err(ExitCode::FAILURE);
        } else {
            input.push(arg.to_owned());
            idx += 1;
        }
    }

    if input.is_empty() {
        eprintln!("error: missing input `<path>...`\n{BUILD_USAGE}");
        return Err(ExitCode::FAILURE);
    }
    let Some(out) = out else {
        eprintln!("error: missing output `-o <out_path>`\n{BUILD_USAGE}");
        return Err(ExitCode::FAILURE);
    };
    if target == BuildTarget::Wasm && release {
        eprintln!("error: `--release` and `--size` are only supported for `--target native`");
        return Err(ExitCode::FAILURE);
    }
    if (proofs.is_some() || elide_smt) && !(release && target == BuildTarget::Native) {
        eprintln!("error: `--proofs` and `--elide` need an LLVM `--release` / `--size` native build");
        return Err(ExitCode::FAILURE);
    }
    if debug.is_some() && !release {
        eprintln!("note: `-g` (DWARF and located traps) applies to LLVM `--release` / `--size` builds; ignored here");
    }
    Ok(BuildRequest { target, input, out, release, size, entries, proofs, elide_smt, debug })
}

/// Where a relocated `sal` looks for a prebuilt `libsal_rt.a`: next to the executable, in its
/// `../lib`, then in `$CARGO_TARGET_DIR/{release,debug}` and `./target/{release,debug}`.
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

// @sace-calls prebuilt_runtime_dirs
/// Copies the first prebuilt `libsal_rt.a` of [`prebuilt_runtime_dirs`] beside the object `out`
/// (link flags: the host's usual Rust staticlib system libraries).
fn stage_prebuilt_runtime(out: &Path) -> Option<RuntimeLinkInfo> {
    let archive_path = out.with_file_name("libsal_rt.a");
    let found = prebuilt_runtime_dirs().into_iter().map(|d| d.join("libsal_rt.a")).find(|p| p.is_file())?;
    let same = fs::canonicalize(&found).ok().zip(fs::canonicalize(&archive_path).ok()).is_some_and(|(a, b)| a == b);
    if !same {
        fs::copy(&found, &archive_path).ok()?;
    }
    let flags: &[&str] = if cfg!(target_os = "macos") { &["-lSystem", "-lc", "-lm"] } else { &["-lgcc_s", "-lutil", "-lrt", "-lpthread", "-lm", "-ldl", "-lc"] };
    Some(RuntimeLinkInfo { archive_path, native_flags: flags.iter().map(|f| (*f).to_string()).collect() })
}

// @sace-calls stage_prebuilt_runtime
/// Write a native object to `out` and stage `libsal_rt.a` next to it when the object needs it:
/// built from the `sal-native` rlib, else copied from a prebuilt archive. On failure the object
/// is removed, so no unlinkable `.o` is left behind.
fn write_object_with_runtime(out: &str, bytes: &[u8]) -> Result<Option<RuntimeLinkInfo>, ExitCode> {
    if let Err(e) = fs::write(out, bytes) {
        eprintln!("error writing `{out}`: {e}");
        return Err(ExitCode::FAILURE);
    }
    ensure_runtime_staticlib_for_object(Path::new(out)).or_else(|e| {
        stage_prebuilt_runtime(Path::new(out)).map(Some).ok_or_else(|| {
            let _ = fs::remove_file(out);
            eprintln!("native runtime staticlib error: {e}\n  hint: put a prebuilt `libsal_rt.a` next to the `sal` executable (or in its `../lib`), or set CARGO_TARGET_DIR to the cargo target directory that built `sal`; `{out}` was removed");
            ExitCode::FAILURE
        })
    })
}

fn print_runtime_info(rt_info: Option<RuntimeLinkInfo>) {
    if let Some(rt) = rt_info {
        crate::output::line!(
            "  runtime archive: `{}` (link flags: {})",
            rt.archive_path.display(),
            rt.native_flags.join(" ")
        );
    }
}

// @sace-calls compile_module_object_for_entries
fn emit_native_object(module: &sal_core::Module, entries: Option<&[&str]>, out: &str, check_us: u128) -> ExitCode {
    let artifact = match sal_codegen::aot::compile_module_object_for_entries(module, entries) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("native AOT codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let rt_info = match write_object_with_runtime(out, &artifact.object_bytes) {
        Ok(info) => info,
        Err(code) => return code,
    };
    let exports = artifact.exports.join(", ");
    crate::output::line!(
        "Built `{out}` ({} bytes)\n  [target: {} | check: {check_us} µs | AOT compile: {} µs]\n  exports (C-ABI): {exports}",
        artifact.object_bytes.len(),
        artifact.target_triple,
        artifact.compile_micros
    );
    print_runtime_info(rt_info);
    ExitCode::SUCCESS
}

// @sace-calls hmac_load_key
// @sace-calls verify_signed_facts
// @sace-calls proved_body_report
/// The proved facts of `--proofs`, after printing what they elide (to stderr when `quiet`, so
/// stdout keeps only IR). An unreadable file is an error; a file whose HMAC does not verify
/// under the per-user key (unsigned, tampered, forged, foreign, or from another prover build)
/// is rejected whole: nothing is elided.
fn load_proved_facts(cfg: &BuildRequest, module: &sal_core::Module, quiet: bool) -> Result<Option<ProvedFacts>, ExitCode> {
    let say = |s: String| if quiet { eprintln!("{s}") } else { println!("{s}") };
    let Some(path) = &cfg.proofs else { return Ok(None) };
    let text = fs::read_to_string(path).map_err(|e| {
        eprintln!("error reading proofs `{path}`: {e}");
        ExitCode::FAILURE
    })?;
    let verified = hmac_load_key().map_err(|e| format!("no key to verify it: {e}")).and_then(|key| verify_signed_facts(&text, &key));
    let facts = match verified {
        Ok(f) => f,
        Err(e) => {
            eprintln!("warning: proofs `{path}` failed facts signature verification ({e}): no contract check elided");
            say("  proved contract checks elided: none (facts signature verification failed)".to_string());
            say("  proved body checks elided: none (facts signature verification failed)".to_string());
            return Ok(None);
        }
    };
    let roots: Vec<&str> = cfg.entries.iter().map(String::as_str).collect();
    let (_, report) = elide_proved_contracts(module, &facts, (!roots.is_empty()).then_some(roots.as_slice()), cfg.elide_smt);
    for n in &report.notes {
        eprintln!("note: {n}");
    }
    say(format!("  proved contract checks elided: {}", if report.elided.is_empty() { "none".to_string() } else { report.elided.join(", ") }));
    let options = LlvmBuildOptions { entries: (!cfg.entries.is_empty()).then(|| cfg.entries.clone()), proved_facts: Some(facts), elide_smt: cfg.elide_smt, ..LlvmBuildOptions::default() };
    let body = sal_codegen::llvm::proved_body_report(module, &options).unwrap_or_default();
    say(format!("  proved body checks elided: {}", if body.is_empty() { "none".to_string() } else { body.join(", ") }));
    Ok(options.proved_facts)
}

// @sace-calls load_proved_facts
fn emit_llvm_object(module: &sal_core::Module, cfg: &BuildRequest, check_us: u128) -> ExitCode {
    let proved_facts = match load_proved_facts(cfg, module, false) {
        Ok(f) => f,
        Err(code) => return code,
    };
    let options = LlvmBuildOptions {
        opt: if cfg.size { LlvmOptLevel::Oz } else { LlvmOptLevel::O3 },
        entries: (!cfg.entries.is_empty()).then(|| cfg.entries.clone()),
        proved_facts,
        elide_smt: cfg.elide_smt,
        debug: cfg.debug.clone(),
    };
    let artifact = match compile_module_llvm_object(module, &options) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("LLVM release codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let rt_info = match write_object_with_runtime(&cfg.out, &artifact.object_bytes) {
        Ok(info) => info,
        Err(code) => return code,
    };
    crate::output::line!(
        "Built `{}` ({} bytes)\n  [target: {} | check: {check_us} µs | SAL-MIR + LLVM {} compile: {} µs]\n  exports (C-ABI): {}",
        cfg.out,
        artifact.object_bytes.len(),
        artifact.target_triple,
        artifact.opt.clang_flag(),
        artifact.compile_micros,
        artifact.exports.join(", ")
    );
    print_runtime_info(rt_info);
    ExitCode::SUCCESS
}

// @sace-calls compile_module_wasm_for_entries
fn emit_wasm_bundle(module: &sal_core::Module, entries: &[String], out: &str, check_us: u128) -> ExitCode {
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    let pruned;
    let (target_mod, entry_slice) = if roots.is_empty() {
        (module, None)
    } else {
        match retain_reachable_items(module, &roots) {
            Ok(shaken) => {
                pruned = shaken;
                (&pruned, Some(roots.as_slice()))
            }
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    };
    let artifact = match if entry_slice.is_none() { compile_module_wasm(target_mod) } else { sal_codegen::wasm::compile_module_wasm_for_entries(target_mod, entry_slice) } {
        Ok(a) => a,
        Err(e) => {
            eprintln!("WASM codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = fs::write(out, &artifact.bytes) {
        eprintln!("error writing `{out}`: {e}");
        return ExitCode::FAILURE;
    }
    let mjs_path = format!("{out}.mjs");
    if let Err(e) = fs::write(&mjs_path, &artifact.js_loader) {
        eprintln!("error writing `{mjs_path}`: {e}");
        return ExitCode::FAILURE;
    }
    crate::output::line!(
        "Built `{out}` ({} bytes) + `{mjs_path}` ({} bytes)\n  [target: wasm32 | check: {check_us} µs | WASM compile: {} µs]",
        artifact.bytes.len(),
        artifact.js_loader.len(),
        artifact.compile_micros
    );
    ExitCode::SUCCESS
}

// @sace-calls emit_llvm_object
/// Execute `sal build [--target native|wasm] [--release] [--size] [--entry <fn>]... <path>... -o <out_path>`.
///
/// Plain native builds stay on the millisecond Cranelift AOT path (optionally tree-shaken to the
/// `--entry` roots); `--release` / `--size` lower through `SAL-MIR` to LLVM IR and run clang.
pub fn cmd_build(args: &[String]) -> ExitCode {
    let Ok(mut cfg) = parse_cli_flags(args) else {
        return ExitCode::FAILURE;
    };
    let Ok(crate::source::Loaded { module, check_us, sources, .. }) = load_and_check(&cfg.input) else {
        return ExitCode::FAILURE;
    };
    cfg.debug = cfg.debug.and(Some(sources));
    match cfg.target {
        BuildTarget::Native if cfg.release => emit_llvm_object(&module, &cfg, check_us),
        BuildTarget::Native if !cfg.entries.is_empty() => {
            let roots: Vec<&str> = cfg.entries.iter().map(String::as_str).collect();
            match retain_reachable_items(&module, &roots) {
                Ok(shaken) => emit_native_object(&shaken, Some(&roots), &cfg.out, check_us),
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        BuildTarget::Native => emit_native_object(&module, None, &cfg.out, check_us),
        BuildTarget::Wasm => emit_wasm_bundle(&module, &cfg.entries, &cfg.out, check_us),
    }
}

const EMIT_LLVM_USAGE: &str = "usage: sal emit llvm [--size] [-g] [--proofs <facts> [--elide=smt]] [--entry <fn>]... <path>...";

// @sace-calls load_proved_facts
// @sace-calls emit_module_llvm_ir_with
/// Execute `sal emit llvm [--size] [-g] [--proofs <facts>] [--entry <fn>]... <path>...`: print the
/// `SAL-MIR` lowered LLVM IR (without the checks valid `--proofs` facts elide; `-g` adds DWARF).
pub fn cmd_emit_llvm(args: &[String]) -> ExitCode {
    let mut cfg = BuildRequest { target: BuildTarget::Native, input: Vec::new(), out: String::new(), release: true, size: false, entries: Vec::new(), proofs: None, elide_smt: false, debug: None };
    let mut idx = 0;
    while idx < args.len() {
        let consumed = match parse_entry_flag(args, idx, &mut cfg.entries) {
            Ok(n) => n,
            Err(code) => return code,
        };
        let arg = args[idx].as_str();
        if consumed > 0 {
            idx += consumed;
            continue;
        }
        if arg == "--size" || arg == "--elide=smt" || arg == "--elide=certified" || arg == "-g" {
            cfg.size |= arg == "--size";
            cfg.debug = cfg.debug.take().or_else(|| (arg == "-g").then(DebugSources::default));
            cfg.elide_smt |= arg == "--elide=smt";
        } else if let ("--proofs", Some(val)) = (arg, args.get(idx + 1)) {
            cfg.proofs = Some(val.clone());
            idx += 1;
        } else if arg.starts_with('-') {
            eprintln!("error: unexpected argument `{arg}`\n{EMIT_LLVM_USAGE}");
            return ExitCode::FAILURE;
        } else {
            cfg.input.push(arg.to_owned());
        }
        idx += 1;
    }
    if cfg.input.is_empty() {
        eprintln!("error: missing input `<path>...`\n{EMIT_LLVM_USAGE}");
        return ExitCode::FAILURE;
    }
    let Ok(crate::source::Loaded { module, sources, .. }) = load_and_check(&cfg.input) else {
        return ExitCode::FAILURE;
    };
    let debug = cfg.debug.is_some().then_some(sources);
    let proved_facts = match load_proved_facts(&cfg, &module, true) {
        Ok(f) => f,
        Err(code) => return code,
    };
    let opt = if cfg.size { LlvmOptLevel::Oz } else { LlvmOptLevel::O3 };
    let options = LlvmBuildOptions { opt, entries: (!cfg.entries.is_empty()).then(|| cfg.entries.clone()), proved_facts, elide_smt: cfg.elide_smt, debug };
    match sal_codegen::llvm::emit_module_llvm_ir_with(&module, &options) {
        Ok((ir, _)) => {
            crate::output::write(format_args!("{ir}"));
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("LLVM emit error: {e}");
            ExitCode::FAILURE
        }
    }
}
