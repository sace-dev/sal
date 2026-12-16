//! Compare compute readback with the checked interpreter using the runner's zeroed arguments.

use super::diff_validators::{execute_wgsl_exec, run_wgsl, validate_wgsl_exec};
use crate::diff_exec::{SUBPROCESS_TIMEOUT, naga_bin, wgsl_runner_bin};
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args};
use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use sal_codegen::{EmitTarget, emit_module};
use sal_core::ast::{Item, Module, TypeExpr};

pub(super) fn validate_wgsl_naga(code: &str, tag: &str) -> Result<(), (String, String)> {
    if let Some(naga) = naga_bin() {
        validate_wgsl_exec(code, naga, SUBPROCESS_TIMEOUT, tag, TelemetrySink::Global)?;
    }
    Ok(())
}

fn zero_value(module: &Module, ty: &TypeExpr) -> Result<EvalValue, String> {
    match ty {
        TypeExpr::Named(name) => match name.as_str() {
            "Int32" => Ok(EvalValue::Int32(0)),
            "UInt32" => Ok(EvalValue::UInt32(0)),
            "Float32" => Ok(EvalValue::Float32(0.0)),
            "Bool" => Ok(EvalValue::Bool(false)),
            _ => match module.items.iter().find(|item| item.name() == name) {
                Some(Item::Unit(unit)) => zero_value(module, &unit.base),
                Some(Item::TypeAlias(alias)) => zero_value(module, &alias.base),
                Some(Item::Record(record)) => {
                    let fields = record.fields.iter().map(|field| {
                        Ok((field.name.clone(), zero_value(module, &field.ty)?))
                    }).collect::<Result<_, String>>()?;
                    Ok(EvalValue::Record(name.clone(), fields))
                }
                _ => Err(format!("cannot zero WGSL parameter type {ty}")),
            },
        },
        TypeExpr::Array { elem, size } => Ok(EvalValue::List(vec![zero_value(module, elem)?; *size])),
        TypeExpr::Generic { .. } | TypeExpr::Fn { .. } => Err(format!("cannot zero WGSL parameter type {ty}")),
    }
}

// @sace-calls validate_wgsl_naga
// @sace-calls zero_value
// @sace-calls verify_wgsl_fault
// @sace-calls wrap_float_entry
// @sace-calls comparable_float_bits
pub(crate) fn validate_wgsl_parity(
    module: &Module,
    code: &str,
    entry: &str,
    run_compilers: bool,
    tag: &str,
) -> Result<(), (String, String)> {
    if !run_compilers {
        return Ok(());
    }
    validate_wgsl_naga(code, tag)?;
    let Some(runner) = wgsl_runner_bin() else { return Ok(()); };
    let oracle_error = |detail: String| ("emit_wgsl_oracle".to_string(), detail);
    let signature = module.items.iter().find_map(|item| match item {
        Item::Fn(function) if function.sig.name == entry => Some(&function.sig),
        _ => None,
    }).ok_or_else(|| oracle_error(format!("missing WGSL entry {entry}")))?;
    let args = signature.params.iter().map(|param| zero_value(module, &param.ty))
        .collect::<Result<Vec<_>, _>>().map_err(oracle_error)?;
    let mut wrapped = None;
    let expected = match eval_checked_module_with_args(module, entry, &args, 100_000).map_err(oracle_error)? {
        EvalOutcome::Value(EvalValue::Int(value)) => Some(value),
        EvalOutcome::Value(EvalValue::Int32(value)) => Some(i64::from(value)),
        // The runner transports a WGSL u32 bit pattern through an i32 buffer.
        EvalOutcome::Value(EvalValue::UInt32(value)) => Some(i64::from(value.cast_signed())),
        EvalOutcome::Value(EvalValue::Bool(value)) => Some(i64::from(value)),
        EvalOutcome::Value(EvalValue::Float32(value)) => {
            wrapped = Some(wrap_float_entry(code, signature).map_err(oracle_error)?);
            comparable_float_bits(value)
        }
        EvalOutcome::Fault(SalFault::Overflow | SalFault::DivByZero | SalFault::CastOverflow | SalFault::Bounds) => {
            verify_wgsl_fault(code, entry, tag, TelemetrySink::Global)?;
            return Ok(());
        }
        other => return Err(oracle_error(format!("unexpected WGSL oracle outcome: {other:?}"))),
    };
    let (source, function) = wrapped.as_deref().map_or((code, entry), |source| (source, "salParityEntry"));
    execute_wgsl_exec(source, Some(function), expected, runner, SUBPROCESS_TIMEOUT, tag, TelemetrySink::Global)?;
    Ok(())
}

fn wrap_float_entry(code: &str, signature: &sal_core::ast::FnSig) -> Result<String, String> {
    let entry = &signature.name;
    let prefix = format!("fn {entry}(");
    let params = code.lines().find_map(|line| line.strip_prefix(&prefix))
        .and_then(|rest| rest.split_once(')')).map(|(params, _)| params)
        .ok_or_else(|| format!("missing WGSL signature for {entry}"))?;
    let args = signature.params.iter().map(|param| param.name.as_str()).collect::<Vec<_>>().join(", ");
    // Keeping the signature lets the runner supply identical zero values. WGSL lets an
    // implementation ignore the sign of zero, so both zeros read back as `0`.
    Ok(format!("{code}\nfn salParityEntry({params}) -> i32 {{\n    let sal_value: f32 = {entry}({args});\n    if (sal_value == 0.0) {{\n        return 0;\n    }}\n    return bitcast<i32>(sal_value);\n}}\n"))
}

/// Bit pattern the readback must equal. `None` for NaN, whose result WGSL leaves
/// undefined, so only the fault flag is checked.
fn comparable_float_bits(value: f32) -> Option<i64> {
    if value.is_nan() {
        None
    } else if value == 0.0 {
        Some(0)
    } else {
        Some(i64::from(value.to_bits().cast_signed()))
    }
}

pub(crate) fn verify_wgsl_fault(
    code: &str,
    entry: &str,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<bool, (String, String)> {
    let Some(runner) = wgsl_runner_bin() else { return Ok(false); };
    let (out, value, fault) = run_wgsl(code, Some(entry), None, runner, SUBPROCESS_TIMEOUT, tag)?;
    if out.status.code() != Some(1) || fault == 0 {
        return Err(("emit_wgsl_fault_mismatch".to_string(), format!(
            "expected shader fault, got RESULT={value} FAULT={fault} ({})", out.status
        )));
    }
    record_target_exec(TargetCounter::WgslExec, 1, sink);
    Ok(true)
}

/// Compare a WGSL compute shader with the reference interpreter when the runner is available.
/// # Errors
/// Returns shader emission, validator, interpreter or readback failures.
// @sace-calls validate_wgsl_parity
pub fn verify_wgsl_value(module: &Module, entry: &str) -> Result<(), (String, String)> {
    let code = emit_module(module, EmitTarget::Wgsl)
        .map_err(|error| ("emit_wgsl_failed".to_string(), error.to_string()))?;
    validate_wgsl_parity(module, &code, entry, true, "wgsl_parity")
}
