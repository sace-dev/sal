//! `sal emit glsl [--stage=library|fragment|points] [--entry <fn>]... <path>...` and
//! `sal emit wgsl --stage=library|fragment|points ...`: pure-SAL GPU shaders for the
//! `packages/sal-web` `sal-gpu` island. `fragment` wraps `shade`, `points` wraps `shadePoint` +
//! `shadeDot` in the `gpu_wgsl.mjs` / `gpu_webgl.mjs` entry points and bindings; `library` (also
//! `compute`, the default) prints the functions only (`sal emit wgsl` without `--stage` stays the
//! plain WGSL emitter). Manifest `entries` are not applied: a shader is shaken only by `--entry`.

use crate::flags::{ArgCursor, format_flag, require_inputs, shake_entries};
use sal_codegen::emit::{GpuStage, emit_glsl_stage_from_module, emit_wgsl_stage_from_module};
use sal_core::TargetId;
use std::process::ExitCode;

/// A parsed GPU emit request.
struct GpuEmitRequest {
    stage: GpuStage,
    entries: Vec<String>,
    input: Vec<String>,
}

/// `Some(exit code)` when the `sal emit` arguments `args` ask for a GPU stage shader: target
/// `glsl`, or target `wgsl` with a `--stage` flag; `None` leaves them to the generic emitter.
// @sace-calls cmd_emit_gpu
pub(crate) fn route(args: &[String]) -> Option<ExitCode> {
    let (target, rest) = args.split_first()?;
    let staged = rest.iter().any(|a| a == "--stage" || a.starts_with("--stage="));
    match target.as_str() {
        "glsl" => Some(cmd_emit_gpu(false, rest)),
        "wgsl" if staged => Some(cmd_emit_gpu(true, rest)),
        _ => None,
    }
}

// @sace-calls parse
// @sace-calls take_entry
// @sace-calls value
// @sace-calls format_flag
fn parse_gpu_flags(args: &[String]) -> Result<GpuEmitRequest, String> {
    let mut req = GpuEmitRequest { stage: GpuStage::Library, entries: Vec::new(), input: Vec::new() };
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        if cur.take_entry(flag, inline, &mut req.entries)? {
            continue;
        }
        match flag {
            "--stage" => {
                let val = cur.value(flag, inline)?;
                req.stage = GpuStage::parse(val).ok_or_else(|| format!("unknown `--stage` `{val}` (expected: library, compute, fragment, points)"))?;
            }
            other if other.starts_with('-') => return Err(format!("unknown option `{}` for a GPU shader emit", format_flag(other, inline))),
            path => req.input.push(path.to_owned()),
        }
    }
    Ok(req)
}

// @sace-calls parse_gpu_flags
// @sace-calls require_inputs
// @sace-calls load_and_check
// @sace-calls verify_dependency_targets
// @sace-calls shake_entries
// @sace-calls emit_wgsl_stage_from_module
// @sace-calls emit_glsl_stage_from_module
/// Loads, checks and tree-shakes the inputs for the WGSL target profile (the GPU subset both
/// shading languages share), then prints the shader for the requested stage.
fn cmd_emit_gpu(wgsl: bool, args: &[String]) -> ExitCode {
    let req = match parse_gpu_flags(args) {
        Ok(req) => req,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if require_inputs(&req.input, None).is_err() {
        return ExitCode::FAILURE;
    }
    let Ok(loaded) = crate::load_and_check(&req.input) else {
        return ExitCode::FAILURE;
    };
    if crate::source::verify_dependency_targets(&loaded, &[TargetId::Wgsl], &req.entries).is_err() {
        return ExitCode::FAILURE;
    }
    let resolved = sal_core::resolve_module_for_target_cow(&loaded.module, TargetId::Wgsl);
    let Ok(shaken) = shake_entries(resolved.as_ref(), &req.entries, "emit error") else {
        return ExitCode::FAILURE;
    };
    let module = shaken.as_ref().unwrap_or(resolved.as_ref());
    let emitted = if wgsl { emit_wgsl_stage_from_module(module, req.stage) } else { emit_glsl_stage_from_module(module, req.stage) };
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
