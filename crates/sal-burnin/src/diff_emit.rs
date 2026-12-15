//! Multi-target source emitter verification helpers (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`, `WGSL`).

#[path = "diff_validators.rs"]
mod diff_validators;

pub use diff_validators::{
    compile_and_run_kotlin_with_tools, compile_and_run_swift_with_tool, execute_wgsl_with_tool,
    validate_and_run_st_with_tool, validate_st_with_tool, validate_wgsl_with_tool,
};

/// Whether the selected ST toolchain can execute code and observe its fault parameters.
#[must_use]
pub fn st_fault_execution_available() -> bool {
    // @sace-calls st_c_include_dir
    st_validator_tool().is_some_and(|(kind, bin)| {
        let lib_dir = diff_validators::find_matiec_lib_dir(bin);
        diff_validators::st_c_include_dir(kind, lib_dir.as_deref()).is_some()
    })
}

use crate::diff_exec::{SUBPROCESS_TIMEOUT, st_validator_tool};
use crate::telemetry::TelemetrySink;
use diff_validators::{ExecutionCheck, check_process, run_tool_cmd, validate_st_maybe_run};
use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::Module;

#[path = "diff_wgsl.rs"]
mod diff_wgsl;

pub use diff_wgsl::verify_wgsl_value;
pub(crate) use diff_wgsl::validate_wgsl_parity;

#[path = "diff_emit_parity.rs"]
mod diff_emit_parity;

pub(crate) use diff_emit_parity::{EntryInput, SourceExpectation, check_source_backends};
use diff_emit_parity::run_emitted_host;
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitCheckKind {
    AllTargets,
    HostTargets,
    ScalarEditTargets,
}

struct EmitProfile {
    emit_targets: &'static [(EmitTarget, &'static str)],
    unsupported_targets: &'static [(EmitTarget, &'static str)],
    sig_prefix: &'static str,
    unsupported_reason: &'static str,
    count: u64,
}

const ALL_TARGETS_PROFILE: EmitProfile = EmitProfile {
    emit_targets: &[
        (EmitTarget::C, "c"), (EmitTarget::Rust, "rust"), (EmitTarget::Js, "js"),
        (EmitTarget::Swift, "swift"), (EmitTarget::Kotlin, "kotlin"), (EmitTarget::St, "st"),
    ],
    unsupported_targets: &[], sig_prefix: "emit", unsupported_reason: "", count: 6,
};

const HOST_TARGETS_PROFILE: EmitProfile = EmitProfile {
    emit_targets: &[
        (EmitTarget::C, "c"), (EmitTarget::Rust, "rust"), (EmitTarget::Js, "js"),
        (EmitTarget::Swift, "swift"), (EmitTarget::Kotlin, "kotlin"),
    ],
    unsupported_targets: &[(EmitTarget::St, "st"), (EmitTarget::Wgsl, "wgsl")],
    sig_prefix: "emit_host", unsupported_reason: "Decimal/payload Choice", count: 7,
};

const SCALAR_EDIT_PROFILE: EmitProfile = EmitProfile {
    emit_targets: &[(EmitTarget::C, "c"), (EmitTarget::Rust, "rust"), (EmitTarget::Swift, "swift")],
    unsupported_targets: &[(EmitTarget::Js, "js"), (EmitTarget::St, "st"), (EmitTarget::Wgsl, "wgsl")],
    sig_prefix: "emit_scalar_edit", unsupported_reason: "scalar edit/Decimal", count: 6,
};

pub(crate) fn is_placeholder_output(code: &str) -> bool {
    code.is_empty() || code.contains("/* match */") || code.contains("unsupported")
}

// @sace-calls run_tool_cmd
fn run_emitted_js(js_code: &str, arg: &str, expected: ExecutionCheck) -> Result<(), (String, String)> {
    let full = format!("{js_code}\nprocess.stdout.write(String(entry({arg})));\n");
    let mut node = Command::new("node");
    node.arg("--input-type=module");
    let out = run_tool_cmd(&mut node, Some(full.as_bytes()), SUBPROCESS_TIMEOUT, "node_js", "emit_js_run_timeout", "emit_js_run_spawn")?;
    check_process(&out, expected, "emit_js", "JS")
}

// @sace-calls run_emitted_host
// @sace-calls validate_st_maybe_run
fn run_compiled_emit_checks(
    emitted: &[(EmitTarget, String)], expected: i64, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    std::thread::scope(|s| {
        let handles: Vec<_> = emitted.iter().map(|(target, code)| {
            let (target, code) = (*target, code.as_str());
            s.spawn(move || match target {
                EmitTarget::St => match st_validator_tool() {
                    Some((kind, bin)) => validate_st_maybe_run(code, Some(expected), kind, bin, SUBPROCESS_TIMEOUT, &format!("{tag}_st"), sink),
                    None => Ok(()),
                },
                EmitTarget::Wgsl => Ok(()),
                _ => run_emitted_host(target, code, expected, tag, sink),
            })
        }).collect();
        for h in handles {
            match h.join() {
                Ok(res) => res?,
                Err(_) => return Err(("emit_worker_panic".to_string(), "target compiler thread panicked".to_string())),
            }
        }
        Ok(())
    })
}

// @sace-calls is_placeholder_output
// @sace-calls run_compiled_emit_checks
fn verify_emit_profile(
    module: &Module, expected: i64, run_compilers: bool, tag: &str, profile: &EmitProfile,
) -> Result<u64, (String, String)> {
    let mut emitted = Vec::with_capacity(profile.emit_targets.len());
    let prefix = profile.sig_prefix;
    for &(target, name) in profile.emit_targets {
        let code = emit_module(module, target).map_err(|e| (format!("{prefix}_{name}_failed"), format!("{e}")))?;
        if is_placeholder_output(&code) {
            return Err((format!("{prefix}_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        emitted.push((target, code));
    }
    for &(target, name) in profile.unsupported_targets {
        match emit_module(module, target) {
            Err(EmitError::Unsupported { .. }) => {}
            Ok(out) => return Err((
                format!("{prefix}_{name}_accepted_unsupported"),
                format!("expected `{name}` fail-closed on {}, got {} bytes", profile.unsupported_reason, out.len()),
            )),
        }
    }
    if run_compilers {
        let sink = if tag.starts_with("shrink_") { TelemetrySink::None } else { TelemetrySink::Global };
        run_compiled_emit_checks(&emitted, expected, tag, sink)?;
    }
    Ok(profile.count)
}

/// Emit a SAL module to all 6 host+PLC targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`),
/// verify non-empty placeholder-free output, and when `run_compilers` is true validate/execute with
/// installed host toolchains (`cc`, `node`, `rustc`, `swiftc`, `kotlinc`+`java`, `iec2c`/`plc`).
// @sace-calls verify_emit_profile
pub fn verify_emitted_targets(
    module: &Module, expected: i64, run_compilers: bool, tag: &str,
) -> Result<u64, (String, String)> {
    verify_emit_profile(module, expected, run_compilers, tag, &ALL_TARGETS_PROFILE)
}

/// Emit a rich SAL module (including `Decimal128` + payload `Choice`) to all 5 host targets
/// (`C`, `Rust`, `JS`, `Swift`, `Kotlin`), assert `ST` and `WGSL` fail closed, and compile/run.
// @sace-calls verify_emit_profile
pub fn verify_emitted_host_targets(
    module: &Module, expected: i64, run_compilers: bool, tag: &str,
) -> Result<u64, (String, String)> {
    verify_emit_profile(module, expected, run_compilers, tag, &HOST_TARGETS_PROFILE)
}

/// Emit a scalar-`edit` SAL module (incl. `edit x: Int`, `edit d: Decimal`, `edit a.inner.v`) to
/// `C11`, `Rust`, and `Swift`, assert `JS`, `ST`, and `WGSL` fail closed, and compile/execute.
// @sace-calls verify_emit_profile
pub fn verify_scalar_edit_emit_targets(
    module: &Module, expected: i64, run_compilers: bool, tag: &str,
) -> Result<u64, (String, String)> {
    verify_emit_profile(module, expected, run_compilers, tag, &SCALAR_EDIT_PROFILE)
}

pub(crate) fn classify_emit_module(
    m: &Module, expected: i64, run_compilers: bool, kind: EmitCheckKind,
) -> Option<String> {
    let res = match kind {
        EmitCheckKind::AllTargets => verify_emitted_targets(m, expected, run_compilers, "shrink_emit"),
        EmitCheckKind::HostTargets => verify_emitted_host_targets(m, expected, run_compilers, "shrink_host"),
        EmitCheckKind::ScalarEditTargets => verify_scalar_edit_emit_targets(m, expected, run_compilers, "shrink_se"),
    };
    res.err().map(|(sig, _)| sig)
}

/// Exact-signature classifier for emitter shrinker predicates (returns `None` on parse/check fail).
// @sace-calls classify_emit_module
pub fn classify_emit_failure(
    src: &str, expected: i64, run_compilers: bool, kind: EmitCheckKind,
) -> Option<String> {
    let m = crate::diff_wave1::parse_checked_int_entry(src)?;
    classify_emit_module(&m, expected, run_compilers, kind)
}

/// Emit a valid GPU-admissible kernel to `EmitTarget::Wgsl`, verify structural tokens, and
/// when `run_compilers` is true validate with `naga` and execute via `sal-wgsl-runner` if installed.
// @sace-calls is_placeholder_output
pub fn verify_wgsl_target(module: &Module, run_compilers: bool, tag: &str) -> Result<u64, (String, String)> {
    let code = emit_module(module, EmitTarget::Wgsl)
        .map_err(|e| ("emit_wgsl_failed".to_string(), format!("{e}")))?;
    if is_placeholder_output(&code) {
        return Err(("emit_wgsl_placeholder".to_string(), "WGSL emitted empty or placeholder output".to_string()));
    }
    for needle in ["alias Meters = f32;", "struct Vec3", "struct Transform", "array<f32, 4>", "ptr<function,", "fn kernelEval"] {
        if !code.contains(needle) {
            return Err(("emit_wgsl_missing_token".to_string(), format!("WGSL output missing `{needle}`")));
        }
    }
    validate_wgsl_parity(module, &code, "kernelEval", run_compilers, tag)?;
    Ok(1)
}

/// Emit a valid GPU-admissible kernel to `EmitTarget::Wgsl` and validate/execute if tools are installed.
pub fn verify_wgsl_supported_target(module: &Module) -> Result<u64, (String, String)> {
    verify_wgsl_target(module, true, "wgsl")
}
