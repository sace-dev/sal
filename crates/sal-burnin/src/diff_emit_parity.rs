//! Execute whichever source emitters accept a parity fixture. Emitters that return
//! `EmitError::Unsupported` are skipped and never counted. Value fixtures cover the
//! host languages only; trap fixtures also run WGSL. ST has no trap channel, so
//! `diff_faults` accounts for it separately.

use super::diff_validators::{
    ExecutionCheck, NativeSpec, compile_kotlin_check, compile_native_check, wrap_c_entry,
    wrap_kotlin_entry, wrap_rust_entry, wrap_swift_entry,
};
use super::diff_wgsl::verify_wgsl_fault;
use super::run_emitted_js;
use crate::diff_exec::{JVM_COMPILE_TIMEOUT, SUBPROCESS_TIMEOUT, cc_available, kotlin_bins, node_available, rustc_available, swiftc_bin};
use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use sal_core::ast::Item;
use sal_core::Module;
use sal_codegen::{EmitTarget, emit_module};
use std::path::Path;

pub(crate) use super::diff_validators::ExecutionCheck as SourceExpectation;

#[derive(Clone, Copy)]
pub(crate) enum EntryInput {
    None,
    Scalar(i64),
    // SAL currently has no Array literal. Supply a fixed-size array at the host boundary.
    Array,
}

#[derive(Clone, Copy)]
enum Tool<'a> {
    C,
    Rust,
    Js,
    Swift(&'a Path),
    Kotlin(&'a Path, &'a Path),
}

fn host_tool(target: EmitTarget) -> Option<(&'static str, &'static str, Tool<'static>, TargetCounter)> {
    match target {
        EmitTarget::C => cc_available().then_some(("c11", "c", Tool::C, TargetCounter::C)),
        EmitTarget::Rust => rustc_available().then_some(("rust", "rs", Tool::Rust, TargetCounter::Rust)),
        EmitTarget::Js => node_available().then_some(("js", "js", Tool::Js, TargetCounter::Js)),
        EmitTarget::Swift => swiftc_bin().map(|b| ("swift", "swift", Tool::Swift(b), TargetCounter::Swift)),
        EmitTarget::Kotlin => kotlin_bins().map(|(kc, java)| ("kotlin", "kt", Tool::Kotlin(kc, java), TargetCounter::Kotlin)),
        EmitTarget::St | EmitTarget::Wgsl | EmitTarget::Quint => None,
    }
}

/// Compile and run one already-emitted host source against `expected`, recording telemetry.
// @sace-calls host_tool
// @sace-calls check_host_source
pub(super) fn run_emitted_host(
    target: EmitTarget, code: &str, expected: i64, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let Some((_, suffix, tool, counter)) = host_tool(target) else { return Ok(()); };
    check_host_source(tool, code, EntryInput::None, ExecutionCheck::Value(expected), &format!("{tag}_{suffix}"))?;
    record_target_exec(counter, 1, sink);
    Ok(())
}

// @sace-calls host_tool
// @sace-calls check_host_source
pub(crate) fn check_source_backends(
    module: &Module, input: EntryInput, expected: ExecutionCheck, tag: &str,
    sink: TelemetrySink<'_>, mut verified: impl FnMut(&'static str),
) -> Vec<String> {
    if module.items.iter().any(|item| matches!(item, Item::ExternFn(_))) {
        return Vec::new();
    }
    let hosts = [EmitTarget::C, EmitTarget::Rust, EmitTarget::Js, EmitTarget::Swift, EmitTarget::Kotlin];
    let emitted: Vec<_> = hosts.into_iter().filter_map(|target| {
        let (name, suffix, tool, counter) = host_tool(target)?;
        let code = emit_module(module, target).ok()?;
        Some((name, suffix, tool, counter, code))
    }).collect();
    let wgsl_code = (matches!(input, EntryInput::None) && matches!(expected, ExecutionCheck::Trap))
        .then(|| emit_module(module, EmitTarget::Wgsl).ok())
        .flatten();
    let mut errors = Vec::new();
    std::thread::scope(|s| {
        let host_handles: Vec<_> = emitted.iter().map(|(name, suffix, tool, counter, code)| {
            let (name, suffix, tool, counter, code) = (*name, *suffix, *tool, *counter, code.as_str());
            s.spawn(move || (name, counter, check_host_source(tool, code, input, expected, &format!("{tag}_{suffix}"))))
        }).collect();
        let wgsl_handle = wgsl_code.as_deref().map(|code| {
            s.spawn(move || verify_wgsl_fault(code, "entry", tag, sink))
        });
        for h in host_handles {
            match h.join() {
                Ok((name, counter, Ok(true))) => {
                    record_target_exec(counter, 1, sink);
                    verified(name);
                }
                Ok((_, _, Ok(false))) => {}
                Ok((name, _, Err((sig, detail)))) => errors.push(format!("{name} [{sig}]: {detail}")),
                Err(_) => errors.push("host_parity [emit_worker_panic]: target compiler thread panicked".to_string()),
            }
        }
        if let Some(h) = wgsl_handle {
            match h.join() {
                Ok(Ok(true)) => verified("wgsl"),
                Ok(Ok(false)) => {}
                Ok(Err((sig, detail))) => errors.push(format!("wgsl [{sig}]: {detail}")),
                Err(_) => errors.push("wgsl [emit_worker_panic]: wgsl thread panicked".to_string()),
            }
        }
    });
    errors
}

// @sace-calls wrap_c_entry
// @sace-calls wrap_rust_entry
// @sace-calls wrap_swift_entry
// @sace-calls wrap_kotlin_entry
// @sace-calls c11
// @sace-calls rust
// @sace-calls swift
fn check_host_source(
    tool: Tool<'_>, code: &str, input: EntryInput, expected: ExecutionCheck, tag: &str,
) -> Result<bool, (String, String)> {
    let arg = match input {
        EntryInput::None => String::new(),
        EntryInput::Scalar(value) => match tool {
            Tool::Js => format!("{value}n"),
            Tool::Kotlin(..) => format!("{value}L"),
            _ => value.to_string(),
        },
        EntryInput::Array => match tool {
            Tool::Rust | Tool::Swift(_) => "[7, 9]".to_string(),
            Tool::Kotlin(..) => "arrayOf(7L, 9L)".to_string(),
            Tool::C | Tool::Js => return Ok(false),
        },
    };
    // A definition in the selected target is required. An undeclared helper,
    // rejected compiler invocation or crashed compiler is a harness failure.
    match tool {
        Tool::Js => run_emitted_js(code, &arg, expected)?,
        Tool::Kotlin(kotlinc, java) => compile_kotlin_check(&wrap_kotlin_entry(code, &arg), expected, kotlinc, java, JVM_COMPILE_TIMEOUT, tag)?,
        Tool::C => compile_native_check(&wrap_c_entry(code, &arg), expected, tag, &NativeSpec::c11(SUBPROCESS_TIMEOUT))?,
        Tool::Rust => compile_native_check(&wrap_rust_entry(code, &arg), expected, tag, &NativeSpec::rust(SUBPROCESS_TIMEOUT))?,
        Tool::Swift(swiftc) => compile_native_check(&wrap_swift_entry(code, &arg), expected, tag, &NativeSpec::swift(swiftc, SUBPROCESS_TIMEOUT))?,
    }
    Ok(true)
}
