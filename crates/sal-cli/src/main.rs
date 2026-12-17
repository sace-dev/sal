#![forbid(unsafe_code)]
//! `sal` CLI — check, run (Cranelift JIT), build (native `.o` via Cranelift or LLVM release / `.wasm`),
//! benchmark, emit targets (including LLVM IR), and run `test` items and `law` property tests natively.

use sal_codegen::emit::{CAbi, CEmitOptions, emit_c_with_abi};
use sal_codegen::jit::compile_module_native_for_entry;
use flags::{ArgCursor, require_inputs, shake_entries};
use sal_codegen::{EmitTarget, emit_module};
use std::env;
use std::process::ExitCode;
use std::time::Instant;

mod build;
mod fmt_cmd;
mod gpu_emit;
mod lean_check;
mod lean_cmd;
mod prop_exec;
mod prove_cmd;
mod prove_lean;
mod source;
mod stdlib_resolve;
mod test_cmd;
mod test_guided;
mod web_build;

fn usage() {
    eprintln!(
        "SAL (Symbol-Addressed Language) Stage 0 CLI\n\n\
         USAGE:\n\
           sal check <path>...\n\
           sal fmt   [--check] [--stdout] <path>...\n\
           sal run   <path> <functionName> [intArgs...]\n\
           sal bench <path> <functionName> [intArgs...]\n\
           sal test  [--filter <substr>] [--prop-cases <n>] [--prop-seed <0xhex|u64>] [--exhaustive-limit <n>] [--no-prop-cache] <path>...\n\
           sal build [--target native|wasm|web] [--release] [--size] [--wasm-memory-pages <1..=1024>] [--proofs <facts> [--elide=smt]] [--entry <fn>]... <path>... -o <out_path>\n\
           sal emit  <c|rust|swift|kotlin|js|st|wgsl> [--header] [--abi=auto|native] [--fault=abort|flag] [--entry <fn>]... <path>...\n\
           sal emit  <wgsl|glsl> [--stage=library|fragment|points] [--entry <fn>]... <path>...\n\
           sal emit  llvm [--size] [--entry <fn>]... <path>...\n\
           sal emit  lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <path>...\n\
           sal prove [--solver auto|rust|bitwuzla|z3|cross] [--jobs N] [--timeout-ms N] [--lean] [--json] [--emit-facts <path>] [--cache-dir <dir>] [--no-cache] [--entry <fn>]... <path>...\n\n\
         `sal build` also takes `--link <lib_or_path>` (repeatable). Every command but `fmt` takes:\n\
           --manifest <path>          load a workspace sal.manifest.json and its dependencies (also auto-discovered in input dirs)\n\
           --diag-format=text|json    format diagnostics as human text (default) or structured JSON\n\
           --stdlib[=<dir>]           add every .sal file under the stdlib (default: $SAL_STDLIB_DIR, ./stdlib, <exe_dir>/stdlib, <exe_dir>/../share/sal/stdlib)."
    );
}

// @sace-calls load_projection
// @sace-calls register_extra_jit_symbols
// @sace-calls stdlib_jit_symbols
/// Load and check `inputs`. The `sal_std_*` JIT exports are registered only for a module that
/// declares `sal_std_*` externs (each from the `--stdlib` tree or an exact audited stdlib
/// signature, see `stdlib_resolve::provenance_errors`), never for other user code.
pub(crate) fn load_and_check(inputs: &[String]) -> Result<source::Loaded, ExitCode> {
    let loaded = source::load_projection(inputs)?;
    let prefix = sal_core::symbols::STD_EXTERN_PREFIX;
    if loaded.module.items.iter().any(|item| matches!(item, sal_core::ast::Item::ExternFn(sig) if sal_mir::mir::extern_symbol(&sig.name).starts_with(prefix))) {
        sal_codegen::jit::register_extra_jit_symbols(sal_stdlib_ffi::stdlib_jit_symbols());
    }
    Ok(loaded)
}

/// Unsigned integer width (at most 64 bits) of a named type, e.g. `UInt64`.
fn run_unsigned_width(ty: &sal_core::ast::TypeExpr) -> Option<sal_core::numeric::IntWidth> {
    let sal_core::ast::TypeExpr::Named(name) = ty else { return None };
    sal_core::numeric::IntWidth::from_type_name(name).filter(|w| !w.is_signed() && w.bit_width() <= 64)
}

/// The unsigned parameter widths and unsigned return width of function `fn_name`.
type RunSignature = (Vec<Option<sal_core::numeric::IntWidth>>, Option<sal_core::numeric::IntWidth>);

// @sace-calls run_unsigned_width
/// Unsigned parameter / return widths of `fn_name` from its checked signature (empty if unknown).
fn run_signature(module: &sal_core::Module, fn_name: &str) -> RunSignature {
    let found = module.items.iter().find_map(|item| match item {
        sal_core::ast::Item::Fn(f) if f.sig.name == fn_name || sal_core::ast::qualify(&f.sig.namespace, &f.sig.name) == fn_name => Some(f),
        _ => None,
    });
    found.map_or_else(Default::default, |f| (f.sig.params.iter().map(|p| run_unsigned_width(&p.ty)).collect(), run_unsigned_width(&f.sig.ret)))
}

/// Parses `sal run` arguments: `Int` words, or unsigned values (up to `u64::MAX`) for unsigned
/// parameters, passed as their 64-bit pattern.
fn parse_i64_args(raw: &[String], widths: &[Option<sal_core::numeric::IntWidth>]) -> Result<Vec<i64>, ExitCode> {
    raw.iter()
        .enumerate()
        .map(|(i, s)| match widths.get(i).copied().flatten() {
            Some(w) => s.parse::<u64>().ok().filter(|v| w.in_range(i128::from(*v))).map(u64::cast_signed).ok_or_else(|| {
                eprintln!("error: argument `{s}` is not a valid {w:?}");
                ExitCode::FAILURE
            }),
            None => s.parse::<i64>().map_err(|_| {
                eprintln!("error: argument `{s}` is not a valid Int");
                ExitCode::FAILURE
            }),
        })
        .collect()
}

/// A `sal run` value: unsigned (masked to its width) for an unsigned type, else signed.
fn run_value_text(v: i64, width: Option<sal_core::numeric::IntWidth>) -> String {
    match width.map(sal_core::numeric::IntWidth::bit_width) {
        Some(bits @ 1..64) => (v.cast_unsigned() & ((1u64 << bits) - 1)).to_string(),
        Some(_) => v.cast_unsigned().to_string(),
        None => v.to_string(),
    }
}

// @sace-calls run_value_text
/// `[a, b]` with each argument shown in its parameter's signedness.
fn run_args_text(args: &[i64], widths: &[Option<sal_core::numeric::IntWidth>]) -> String {
    let shown: Vec<String> = args.iter().enumerate().map(|(i, v)| run_value_text(*v, widths.get(i).copied().flatten())).collect();
    format!("[{}]", shown.join(", "))
}

// @sace-calls run_signature
// @sace-calls parse_i64_args
// @sace-calls run_value_text
// @sace-calls run_args_text
pub fn run_native_cmd(args: &[String], bench: bool) -> ExitCode {
    let (inputs, fn_name, raw_args): (&[String], &str, &[String]) = if manifest::manifest_active() {
        if args.is_empty() {
            usage();
            return ExitCode::FAILURE;
        }
        (&[], &args[0], &args[1..])
    } else {
        if args.len() < 2 {
            usage();
            return ExitCode::FAILURE;
        }
        (&args[..1], &args[1], &args[2..])
    };
    let Ok(source::Loaded { module, check_us, .. }) = load_and_check(inputs) else {
        return ExitCode::FAILURE;
    };
    let (param_widths, ret_width) = run_signature(&module, fn_name);
    let Ok(call_args) = parse_i64_args(raw_args, &param_widths) else {
        return ExitCode::FAILURE;
    };
    let shown_args = run_args_text(&call_args, &param_widths);
    let compiled = match compile_module_native_for_entry(&module, fn_name) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("native codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if !bench {
        let t_run = Instant::now();
        return match compiled.call_i64(fn_name, &call_args) {
            Ok(res) => {
                let run_ns = t_run.elapsed().as_nanos();
                crate::output::line!(
                    "{fn_name}({shown_args}) = {}\n  [target: {} | check: {check_us} µs | native JIT compile: {} µs | exec: {run_ns} ns]",
                    run_value_text(res, ret_width),
                    compiled.target_triple,
                    compiled.compile_micros
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("execution error: {e}");
                ExitCode::FAILURE
            }
        };
    }
    let iters = 1_000_000u64;
    let mut last = 0i64;
    let t_run = Instant::now();
    for _ in 0..iters {
        match compiled.call_i64(fn_name, &call_args) {
            Ok(v) => last = v,
            Err(e) => {
                eprintln!("execution error: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    let ns_per_call = (t_run.elapsed().as_nanos() as f64) / (iters as f64);
    crate::output::line!(
        "SAL Native Benchmark ({})\n  fn: {fn_name}({shown_args}) -> {}\n  parse + verify:     {check_us} µs\n  ARM64/x86 codegen:  {} µs\n  1,000,000 calls:    {:.2} ns/call",
        compiled.target_triple, run_value_text(last, ret_width), compiled.compile_micros, ns_per_call
    );
    ExitCode::SUCCESS
}

struct EmitRequest {
    c_opts: CEmitOptions,
    abi: CAbi,
    used_c_flag: bool,
    entries: Vec<String>,
    input: Vec<String>,
}

fn parse_fault_mode(val: &str, c_opts: &mut CEmitOptions) -> Result<(), ExitCode> {
    match val {
        "abort" => {
            c_opts.fault_flag = false;
            Ok(())
        }
        "flag" => {
            c_opts.fault_flag = true;
            Ok(())
        }
        _ => {
            eprintln!("unknown `--fault` mode `{val}` (expected: abort, flag)");
            Err(ExitCode::FAILURE)
        }
    }
}

// @sace-calls parse_fault_mode
// @sace-calls next_arg
// @sace-calls value
// @sace-calls take_entry
// @sace-calls require_inputs
fn parse_emit_flags(target: EmitTarget, args: &[String]) -> Result<EmitRequest, ExitCode> {
    let mut c_opts = CEmitOptions::default();
    let mut abi = CAbi::Auto;
    let mut used_c_flag = false;
    let mut entries = Vec::new();
    let mut input = Vec::new();
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        match cur.take_entry(flag, inline, &mut entries) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(e) => {
                eprintln!("error: {e}");
                return Err(ExitCode::FAILURE);
            }
        }
        match flag {
            "--header" if inline.is_none() => {
                c_opts.emit_header = true;
                used_c_flag = true;
            }
            "--abi" => {
                let val = cur.value(flag, inline).map_err(|e| {
                    eprintln!("{e}");
                    ExitCode::FAILURE
                })?;
                used_c_flag = true;
                abi = match val {
                    "auto" => CAbi::Auto,
                    "native" => CAbi::Native,
                    _ => {
                        eprintln!("unknown `--abi` `{val}` (expected: auto, native)");
                        return Err(ExitCode::FAILURE);
                    }
                };
            }
            "--fault" => {
                let val = cur.value(flag, inline).map_err(|e| {
                    eprintln!("{e} (expected: abort, flag)");
                    ExitCode::FAILURE
                })?;
                used_c_flag = true;
                parse_fault_mode(val, &mut c_opts)?;
            }
            other if other.starts_with('-') => {
                eprintln!("unknown option `{other}`");
                return Err(ExitCode::FAILURE);
            }
            path => input.push(path.to_owned()),
        }
    }
    if used_c_flag && target != EmitTarget::C {
        eprintln!("error: `--header`, `--abi` and `--fault` are only supported for target `c`");
        return Err(ExitCode::FAILURE);
    }
    require_inputs(&input, None)?;
    Ok(EmitRequest { c_opts, abi, used_c_flag, entries, input })
}

// @sace-calls cmd_emit_llvm
// @sace-calls cmd_emit_lean
// @sace-calls parse_emit_flags
// @sace-calls shake_entries
// @sace-calls verify_dependency_targets
// @sace-calls route
fn cmd_emit(args: &[String]) -> ExitCode {
    if args.is_empty() || (args.len() < 2 && !stdlib_resolve::active() && !manifest::manifest_active()) {
        usage();
        return ExitCode::FAILURE;
    }
    if args[0] == "llvm" {
        return build::cmd_emit_llvm(&args[1..]);
    }
    if args[0] == "lean" {
        return lean_cmd::cmd_emit_lean(&args[1..]);
    }
    if let Some(code) = gpu_emit::route(args) { return code; }
    let Some(target) = EmitTarget::parse(&args[0]) else {
        eprintln!(
            "unknown target `{}` (expected: c, rust, swift, kotlin, js, st, wgsl, glsl, llvm, lean)",
            args[0]
        );
        return ExitCode::FAILURE;
    };
    let Ok(mut req) = parse_emit_flags(target, &args[1..]) else {
        return ExitCode::FAILURE;
    };
    let Ok(loaded) = load_and_check(&req.input) else {
        return ExitCode::FAILURE;
    };
    if req.entries.is_empty()
        && let Some(rm) = &loaded.manifest
    {
        req.entries.clone_from(&rm.manifest.entries);
    }
    let target_id = match target {
        EmitTarget::C => sal_core::TargetId::C11,
        EmitTarget::Rust => sal_core::TargetId::Rust,
        EmitTarget::Swift => sal_core::TargetId::Swift,
        EmitTarget::Kotlin => sal_core::TargetId::Kotlin,
        EmitTarget::Js => sal_core::TargetId::Js,
        EmitTarget::St => sal_core::TargetId::St,
        EmitTarget::Wgsl => sal_core::TargetId::Wgsl,
    };
    if source::verify_dependency_targets(&loaded, &[target_id], &req.entries).is_err() {
        return ExitCode::FAILURE;
    }
    let crate::source::Loaded { module, .. } = loaded;
    let resolved = sal_core::resolve_module_for_target_cow(&module, target_id);
    let Ok(shaken) = shake_entries(resolved.as_ref(), &req.entries, "emit error") else {
        return ExitCode::FAILURE;
    };
    let module = shaken.as_ref().unwrap_or(resolved.as_ref());
    let emitted = if target == EmitTarget::C && req.used_c_flag {
        emit_c_with_abi(module, req.c_opts, req.abi)
    } else {
        emit_module(module, target)
    };
    match emitted {
        Ok(code) => {
            crate::output::write(format_args!("{code}"));
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("emit error: {e}");
            ExitCode::FAILURE
        }
    }
}

// @sace-calls cmd_build
// @sace-calls cmd_emit
// @sace-calls cmd_prove
// @sace-calls cmd_fmt
// @sace-calls take_diag_format_flag
// @sace-calls take_stdlib_flag
// @sace-calls take_manifest_flag
// @sace-calls emit_diagnostics
// @sace-calls verify_dependency_targets
// @sace-calls active
// @sace-calls manifest_active
// @sace-calls display_label
// @sace-calls wants_web
// @sace-calls cmd_build_web
fn main() -> ExitCode {
    let mut args: Vec<String> = env::args().collect();
    if args.get(1).is_some_and(|cmd| cmd == "fmt") {
        return fmt_cmd::cmd_fmt(&args[2..]);
    }
    if let Err(e) = source::take_diag_format_flag(&mut args) {
        eprintln!("error: {e}");
        return ExitCode::FAILURE;
    }
    if let Err(e) = stdlib_resolve::take_stdlib_flag(&mut args) {
        source::emit_diagnostics(&[source::SymbolSpanDiagnostic::plain("", format!("error: {e}"))]);
        return ExitCode::FAILURE;
    }
    if let Err(e) = manifest::take_manifest_flag(&mut args) {
        source::emit_diagnostics(&[source::SymbolSpanDiagnostic::plain("", format!("error: {e}"))]);
        return ExitCode::FAILURE;
    }
    if args.len() < 3 && !(args.len() == 2 && (stdlib_resolve::active() || manifest::manifest_active())) {
        usage();
        return ExitCode::FAILURE;
    }
    match args[1].as_str() {
        "check" => match load_and_check(&args[2..]) {
            Ok(loaded) => {
                if let Some(rm) = &loaded.manifest
                    && !rm.manifest.targets.is_empty()
                    && source::verify_dependency_targets(&loaded, &rm.manifest.targets, &rm.manifest.entries).is_err()
                {
                    return ExitCode::FAILURE;
                }
                let label = if args.len() > 2 {
                    args[2..].join(" ").replace(['\r', '\n'], " ")
                } else if let Some(rm) = &loaded.manifest {
                    rm.display_label()
                } else {
                    "--stdlib".to_string()
                };
                crate::output::line!(
                    "OK `{label}` — {} symbol(s) verified (types + units + MVS + effects + linear) in {} µs",
                    loaded.module.items.len(),
                    loaded.check_us
                );
                ExitCode::SUCCESS
            }
            Err(code) => code,
        },
        "run" => run_native_cmd(&args[2..], false),
        "bench" => run_native_cmd(&args[2..], true),
        "build" if web_build::wants_web(&args[2..]) => web_build::cmd_build_web(&args[2..]),
        "build" => build::cmd_build(&args[2..]),
        "test" => test_cmd::cmd_test(&args[2..]),
        "emit" => cmd_emit(&args[2..]),
        "prove" => prove_cmd::cmd_prove(&args[2..]),
        _ => {
            usage();
            ExitCode::FAILURE
        }
    }
}

mod output {
    use std::io::{self, Write as _};

    /// A downstream reader such as head may finish before we do.
    pub(super) fn write(args: std::fmt::Arguments<'_>) {
        let mut stdout = io::stdout().lock();
        if let Err(error) = stdout.write_fmt(args).and_then(|()| stdout.flush()) {
            if error.kind() == io::ErrorKind::BrokenPipe {
                std::process::exit(141);
            }
            eprintln!("cannot write stdout: {error}");
            std::process::exit(1);
        }
    }

    macro_rules! line {
        ($($arg:tt)*) => {
            $crate::output::write(format_args!("{}\n", format_args!($($arg)*)))
        };
    }
    pub(super) use line;
}

mod flags;
mod manifest;
