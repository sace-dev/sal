//! `sal build` subcommand — standalone native `.o` (Cranelift AOT dev builds, or LLVM `--release`
//! `-O3` / `--size` `-Oz` builds via `SAL-MIR`) and WebAssembly 1.0 `.wasm` + `.mjs` builds, plus
//! `sal emit llvm` textual LLVM IR (with `--proofs`, exactly the IR `sal build --release
//! --proofs` compiles).

use crate::load_and_check;
use sal_codegen::aot::{RuntimeLinkInfo, ensure_runtime_staticlib_for_object};
use crate::flags::{ArgCursor, require_inputs, shake_entries};
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES, WasmBuildOptions, compile_module_llvm_object, compile_module_wasm_with_options};
use sal_codegen::llvm::elide::elide_proved_contracts;
use sal_mir::debug_map::DebugSources;
use sal_mir::facts::ProvedFacts;
use sal_prove::cache::hmac::hmac_load_key;
use sal_prove::facts_sig::verify_signed_facts;
use std::fs;
use std::path::Path;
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
    /// Whether `--elide=...` was explicitly passed on the command line.
    elide_set: bool,
    /// `--elide=smt`: also elide on two-solver SMT facts.
    elide_smt: bool,
    /// `-g`: DWARF and located traps (LLVM builds); the source files once loaded.
    debug: Option<DebugSources>,
    /// `--wasm-memory-pages <n>`: initial WebAssembly linear-memory pages (`1..=1024`).
    wasm_memory_pages: Option<u32>,
}

const BUILD_USAGE: &str =
    "usage: sal build [--target native|wasm] [--release] [--size] [--wasm-memory-pages <1..=1024>] [-g] [--proofs <facts> [--elide=smt]] [--entry <fn>]... [--link <lib_or_path>]... [--stdlib[=<dir>]] <path>... -o <out_path>";

/// Shared LLVM/build flag handler: `--entry`, `-g`, `--size`, `--proofs`, `--elide=smt|certified`.
fn apply_llvm_flag<'a>(cur: &mut ArgCursor<'a>, flag: &str, inline: Option<&'a str>, cfg: &mut BuildRequest) -> Result<bool, String> {
    if cur.take_entry(flag, inline, &mut cfg.entries)? {
        return Ok(true);
    }
    match flag {
        "-g" if inline.is_none() => cfg.debug = Some(DebugSources::default()),
        "--size" if inline.is_none() => {
            cfg.release = true;
            cfg.size = true;
        }
        "--proofs" => {
            let val = cur.value(flag, inline).map_err(|_| "`--proofs` requires a facts file (`sal prove --emit-facts`)".to_owned())?;
            cfg.proofs = Some(val.to_owned());
        }
        "--elide" if matches!(inline, Some("smt" | "certified")) => {
            cfg.elide_set = true;
            cfg.elide_smt = inline == Some("smt");
        }
        _ => return Ok(false),
    }
    Ok(true)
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

// @sace-calls apply_llvm_flag
// @sace-calls parse_target
// @sace-calls require_inputs
// @sace-calls format_flag
fn parse_cli_flags(args: &[String]) -> Result<BuildRequest, ExitCode> {
    let mut cfg = BuildRequest { target: BuildTarget::Native, input: Vec::new(), out: String::new(), release: false, size: false, entries: Vec::new(), proofs: None, elide_set: false, elide_smt: false, debug: None, wasm_memory_pages: None };
    let mut out: Option<String> = None;
    let mut cur = ArgCursor::new(args);

    while let Some((flag, inline)) = cur.next_arg() {
        match apply_llvm_flag(&mut cur, flag, inline, &mut cfg) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(e) => {
                eprintln!("error: {e}");
                return Err(ExitCode::FAILURE);
            }
        }
        match flag {
            "--release" if inline.is_none() => cfg.release = true,
            "--target" => {
                let val = cur.value(flag, inline).map_err(|_| {
                    eprintln!("error: `--target` requires `native` or `wasm`");
                    ExitCode::FAILURE
                })?;
                cfg.target = parse_target(val)?;
            }
            "--wasm-memory-pages" => {
                let val = cur.value(flag, inline).map_err(|_| {
                    eprintln!("error: `--wasm-memory-pages` requires a page count in `{MIN_WASM_MEMORY_PAGES}..={MAX_WASM_MEMORY_PAGES}`");
                    ExitCode::FAILURE
                })?;
                let Ok(pages) = val.parse::<u32>() else {
                    eprintln!("error: `--wasm-memory-pages` must be an integer in `{MIN_WASM_MEMORY_PAGES}..={MAX_WASM_MEMORY_PAGES}`, got `{val}`");
                    return Err(ExitCode::FAILURE);
                };
                if !(MIN_WASM_MEMORY_PAGES..=MAX_WASM_MEMORY_PAGES).contains(&pages) {
                    eprintln!("error: `--wasm-memory-pages` must be in `{MIN_WASM_MEMORY_PAGES}..={MAX_WASM_MEMORY_PAGES}`, got `{pages}`");
                    return Err(ExitCode::FAILURE);
                }
                cfg.wasm_memory_pages = Some(pages);
            }
            "-o" | "--out" => {
                let val = cur.value(flag, inline).map_err(|_| {
                    eprintln!("error: `{flag}` requires an output path");
                    ExitCode::FAILURE
                })?;
                out = Some(val.to_owned());
            }
            other if other.starts_with('-') => {
                eprintln!("error: unknown option `{}` for `sal build`", crate::flags::format_flag(other, inline));
                return Err(ExitCode::FAILURE);
            }
            path => cfg.input.push(path.to_owned()),
        }
    }

    require_inputs(&cfg.input, Some(&format!("error: missing input `<path>...`\n{BUILD_USAGE}")))?;
    let Some(out) = out else {
        eprintln!("error: missing output `-o <out_path>`\n{BUILD_USAGE}");
        return Err(ExitCode::FAILURE);
    };
    cfg.out = out;
    if cfg.wasm_memory_pages.is_some() && cfg.target != BuildTarget::Wasm {
        eprintln!("error: `--wasm-memory-pages` is only supported for `--target wasm`");
        return Err(ExitCode::FAILURE);
    }
    if (cfg.proofs.is_some() || cfg.elide_set)
        && !(cfg.target == BuildTarget::Wasm || (cfg.release && cfg.target == BuildTarget::Native))
    {
        eprintln!("error: `--proofs` and `--elide` need an LLVM `--release` / `--size` native build or `--target wasm`");
        return Err(ExitCode::FAILURE);
    }
    if cfg.debug.is_some() && !(cfg.release && cfg.target == BuildTarget::Native) {
        eprintln!("note: `-g` (DWARF and located traps) applies to LLVM `--release` / `--size` native builds; ignored here");
    }
    if cfg.target == BuildTarget::Wasm && (cfg.release || cfg.size) {
        eprintln!("note: `--release` / `--size` have no separate WASM profile; WASM optimizations are already enabled by default");
    }
    Ok(cfg)
}

// @sace-calls stage_prebuilt_archive
/// Copies the first prebuilt `libsal_rt.a` beside the object `out`
/// (link flags: the host's usual Rust staticlib system libraries).
fn stage_prebuilt_runtime(out: &Path) -> Option<RuntimeLinkInfo> {
    let archive_path = crate::flags::stage_prebuilt_archive(out, "libsal_rt.a", false)?;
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
// @sace-calls proved_report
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
    let entries = (!roots.is_empty()).then_some(roots.as_slice());
    if cfg.target == BuildTarget::Wasm {
        let (report, body) = sal_codegen::wasm::proofs::proved_report(module, &facts, entries, cfg.elide_smt).unwrap_or_default();
        for n in &report.notes {
            eprintln!("note: {n}");
        }
        say(format!("  proved contract checks elided: {}", if report.elided.is_empty() { "none".to_string() } else { report.elided.join(", ") }));
        say(format!("  proved body checks elided: {}", if body.is_empty() { "none".to_string() } else { body.join(", ") }));
        return Ok(Some(facts));
    }
    let resolved = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Native);
    let module = resolved.as_ref();
    let (_, report) = elide_proved_contracts(module, &facts, entries, cfg.elide_smt);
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

// @sace-calls compile_module_wasm_with_options
// @sace-calls compile_module_wasm_for_entries_with_options
// @sace-calls shake_entries
fn emit_wasm_bundle(module: &sal_core::Module, cfg: &BuildRequest, check_us: u128) -> ExitCode {
    let resolved = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Wasm);
    let Ok(shaken) = shake_entries(resolved.as_ref(), &cfg.entries, "error") else {
        return ExitCode::FAILURE;
    };
    let roots: Vec<&str> = cfg.entries.iter().map(String::as_str).collect();
    let target_mod = shaken.as_ref().unwrap_or(resolved.as_ref());
    let proved_facts = match load_proved_facts(cfg, target_mod, false) {
        Ok(f) => f,
        Err(code) => return code,
    };
    let opts = WasmBuildOptions {
        initial_memory_pages: cfg.wasm_memory_pages,
        opt_size: cfg.size,
        release: cfg.release,
        proved_facts,
        elide_smt: cfg.elide_smt,
    };
    let artifact = match if roots.is_empty() {
        compile_module_wasm_with_options(target_mod, opts)
    } else {
        sal_codegen::wasm::compile_module_wasm_for_entries_with_options(target_mod, Some(roots.as_slice()), opts)
    } {
        Ok(a) => a,
        Err(e) => {
            eprintln!("WASM codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let out = cfg.out.as_str();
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
// @sace-calls split_link_flags
// @sace-calls report_link_inputs
// @sace-calls shake_entries
// @sace-calls verify_dependency_targets
/// Execute `sal build [--target native|wasm] [--release] [--size] [--entry <fn>]... [--link <x>]... <path>... -o <out_path>`.
///
/// Plain native builds stay on the millisecond Cranelift AOT path (optionally tree-shaken to the
/// `--entry` roots); `--release` / `--size` lower through `SAL-MIR` to LLVM IR and run clang.
/// Native builds then list `--link` inputs and stage `libsal_stdlib_ffi.a` for `sal_std_*` externs.
pub fn cmd_build(args: &[String]) -> ExitCode {
    let Ok((args, mut links)) = crate::stdlib_resolve::split_link_flags(args) else { return ExitCode::FAILURE };
    let Ok(mut cfg) = parse_cli_flags(&args) else { return ExitCode::FAILURE };
    if cfg.target == BuildTarget::Wasm && !links.is_empty() {
        eprintln!("error: `--link` applies to `--target native` objects");
        return ExitCode::FAILURE;
    }
    let Ok(loaded) = load_and_check(&cfg.input) else { return ExitCode::FAILURE };
    if let Some(rm) = &loaded.manifest {
        if cfg.entries.is_empty() { cfg.entries.clone_from(&rm.manifest.entries); }
        if cfg.target == BuildTarget::Native { links.extend(rm.manifest.link_flags.iter().cloned()); }
    }
    let target_id = match cfg.target { BuildTarget::Native => sal_core::TargetId::Native, BuildTarget::Wasm => sal_core::TargetId::Wasm };
    if crate::source::verify_dependency_targets(&loaded, &[target_id], &cfg.entries).is_err() {
        return ExitCode::FAILURE;
    }
    let crate::source::Loaded { module, check_us, sources, .. } = loaded;
    cfg.debug = cfg.debug.and(Some(sources));
    let built = match cfg.target {
        BuildTarget::Native if cfg.release => emit_llvm_object(&module, &cfg, check_us),
        BuildTarget::Native => {
            let resolved = sal_core::resolve_module_for_target_cow(&module, sal_core::TargetId::Native);
            let Ok(shaken) = shake_entries(resolved.as_ref(), &cfg.entries, "error") else { return ExitCode::FAILURE };
            let roots: Vec<&str> = cfg.entries.iter().map(String::as_str).collect();
            let entry_slice = (!roots.is_empty()).then_some(roots.as_slice());
            emit_native_object(shaken.as_ref().unwrap_or(resolved.as_ref()), entry_slice, &cfg.out, check_us)
        }
        BuildTarget::Wasm => emit_wasm_bundle(&module, &cfg, check_us),
    };
    if cfg.target == BuildTarget::Native && built == ExitCode::SUCCESS {
        crate::stdlib_resolve::report_link_inputs(&module, &cfg.out, &links);
    }
    built
}

const EMIT_LLVM_USAGE: &str = "usage: sal emit llvm [--size] [-g] [--proofs <facts> [--elide=smt]] [--entry <fn>]... <path>...";

// @sace-calls apply_llvm_flag
// @sace-calls load_proved_facts
// @sace-calls emit_module_llvm_ir_with
// @sace-calls require_inputs
// @sace-calls format_flag
/// Execute `sal emit llvm [--size] [-g] [--proofs <facts>] [--entry <fn>]... <path>...`: print the
/// `SAL-MIR` lowered LLVM IR (without the checks valid `--proofs` facts elide; `-g` adds DWARF).
pub fn cmd_emit_llvm(args: &[String]) -> ExitCode {
    let mut cfg = BuildRequest { target: BuildTarget::Native, input: Vec::new(), out: String::new(), release: true, size: false, entries: Vec::new(), proofs: None, elide_set: false, elide_smt: false, debug: None, wasm_memory_pages: None };
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        match apply_llvm_flag(&mut cur, flag, inline, &mut cfg) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(e) => {
                eprintln!("error: {e}\n{EMIT_LLVM_USAGE}");
                return ExitCode::FAILURE;
            }
        }
        if flag.starts_with('-') {
            eprintln!("error: unexpected argument `{}`\n{EMIT_LLVM_USAGE}", crate::flags::format_flag(flag, inline));
            return ExitCode::FAILURE;
        }
        cfg.input.push(flag.to_owned());
    }
    if require_inputs(&cfg.input, Some(&format!("error: missing input `<path>...`\n{EMIT_LLVM_USAGE}"))).is_err() {
        return ExitCode::FAILURE;
    }
    let Ok(loaded) = load_and_check(&cfg.input) else {
        return ExitCode::FAILURE;
    };
    if cfg.entries.is_empty()
        && let Some(rm) = &loaded.manifest
    {
        cfg.entries.clone_from(&rm.manifest.entries);
    }
    if crate::source::verify_dependency_targets(&loaded, &[sal_core::TargetId::Native], &cfg.entries).is_err() {
        return ExitCode::FAILURE;
    }
    let crate::source::Loaded { module, sources, .. } = loaded;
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
