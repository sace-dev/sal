//! Differential checks for generated SAL programs that must trap at runtime.
//!
//! Operands reach the faulting operator through a `faultOp` helper so that no target
//! compiler can reject the program by constant folding. `List`, `Map`, `Bytes` and
//! `Pool` accessors return sentinels by design, so index faults use fixed `Array`s.

use crate::diff_emit::{EntryInput, SourceExpectation, check_source_backends};
use crate::diff_exec::{SUBPROCESS_TIMEOUT, node_available, st_validator_tool};
#[cfg(unix)]
use crate::diff_exec::{cc_available, verify_aot_trap};
use crate::rng::Rng;
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args};
use crate::telemetry::TelemetrySink;
use sal_codegen::jit::JitError;
use sal_codegen::wasm::{WasmError, run_wasm_with_runtime};
#[cfg(unix)]
use sal_codegen::compile_module_object;
use sal_codegen::{EmitTarget, compile_module_native, compile_module_wasm, emit_module};
use sal_core::{Module, check_module, parse_module};
use std::collections::BTreeMap;

/// Number of distinct fault shapes: eight over `Int` / `Array`, then seven over `Int32`.
const FAULT_SHAPES: usize = 15;

#[derive(Debug, Default, PartialEq, Eq)]
pub struct FaultParitySummary {
    pub cases: usize,
    /// Number of observed runtime traps per backend. Backends that reject a case as
    /// unsupported, or whose toolchain is missing, are not counted.
    pub backend_traps: BTreeMap<&'static str, usize>,
    /// Cases emitted as ST that could not be executed with the available toolchain.
    pub st_unobservable: usize,
}

struct FaultCase {
    label: &'static str,
    source: String,
    fault: SalFault,
    input: EntryInput,
    int32: bool,
}

// @sace-calls generate_fault_case
// @sace-calls check_fault_case
// @sace-calls check_st_fault
/// Generate checked operator cases and require runtime traps from each backend that
/// accepts them. Shapes repeat every fifteen cases: add, sub, mul, neg, division by
/// zero, `MIN / -1`, narrowing cast and array bounds over 64-bit values, followed by
/// the first seven over `Int32` (the WGSL-admissible subset).
///
/// # Errors
/// Returns interpreter, compiler, validator, or runtime mismatches with their seed and SAL input.
pub fn run_fault_parity_batch(seed: u64, cases: usize) -> Result<FaultParitySummary, String> {
    let mut rng = Rng::new(seed);
    let generated: Vec<(usize, FaultCase)> = (0..cases).map(|index| (index, generate_fault_case(&mut rng, index))).collect();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().clamp(4, 12));
    let chunk_size = generated.len().div_ceil(workers).max(1);
    let mut summary = FaultParitySummary { cases, ..FaultParitySummary::default() };
    let mut failures = Vec::new();
    std::thread::scope(|s| {
        let handles: Vec<_> = generated.chunks(chunk_size).map(|chunk| {
            s.spawn(move || {
                let mut traps: BTreeMap<&'static str, usize> = BTreeMap::new();
                let mut st_unobs = 0usize;
                let mut errs = Vec::new();
                for (index, case) in chunk {
                    let mut verified = |backend| *traps.entry(backend).or_default() += 1;
                    let mut errors = check_fault_case(case, &mut verified);
                    match check_st_fault(case, &mut verified) {
                        Ok(unobservable) => st_unobs += usize::from(unobservable),
                        Err(error) => errors.push(error),
                    }
                    if !errors.is_empty() {
                        errs.push(format!("seed {seed:#x}, case {index} ({}):\n{}\n{}",
                            case.label, errors.join("\n"), case.source));
                    }
                }
                (traps, st_unobs, errs)
            })
        }).collect();
        for h in handles {
            match h.join() {
                Ok((traps, st_unobs, errs)) => {
                    for (backend, count) in traps {
                        *summary.backend_traps.entry(backend).or_default() += count;
                    }
                    summary.st_unobservable += st_unobs;
                    failures.extend(errs);
                }
                Err(_) => failures.push("fault_parity worker thread panicked".to_string()),
            }
        }
    });
    if failures.is_empty() { Ok(summary) } else { Err(failures.join("\n\n")) }
}

fn generate_fault_case(rng: &mut Rng, index: usize) -> FaultCase {
    let shape = index % FAULT_SHAPES;
    let int32 = shape >= 8;
    let (ty, minimum, maximum) = if int32 {
        ("Int32", i64::from(i32::MIN), i64::from(i32::MAX))
    } else {
        ("Int", i64::MIN, i64::MAX)
    };
    let n = rng.range_i64(2, 32);
    if shape == 7 {
        let at = if rng.range(2) == 0 { n } else { -n };
        let params = "items: Array<Int, 2>";
        return FaultCase {
            label: "array_bounds",
            source: format!("function faultOp({params}, index: Int) returns Int do\n  return arrayGet(items, index)\nend\nfunction entry({params}) returns Int do\n  return faultOp(items, {at})\nend\n"),
            fault: SalFault::Bounds,
            input: EntryInput::Array,
            int32,
        };
    }
    let (label, left, right, expression, fault) = match shape % 8 {
        0 => ("add", maximum, Some(n), "leftOperand + rightOperand", SalFault::Overflow),
        1 => ("sub", minimum, Some(n), "leftOperand - rightOperand", SalFault::Overflow),
        2 => ("mul", maximum / 2, Some(n + 1), "leftOperand * rightOperand", SalFault::Overflow),
        3 => ("neg", minimum, None, "-leftOperand", SalFault::Overflow),
        4 => ("div_zero", n, Some(0), "leftOperand / rightOperand", SalFault::DivByZero),
        5 => ("div_overflow", minimum, Some(-1), "leftOperand / rightOperand", SalFault::Overflow),
        _ if int32 => ("cast", -n, None, "(leftOperand as UInt32) as Int32", SalFault::CastOverflow),
        _ => ("cast", 127 + n, None, "(leftOperand as Int8) as Int", SalFault::CastOverflow),
    };
    let (params, args) = right.map_or_else(
        || (format!("leftOperand: {ty}"), left.to_string()),
        |right| (format!("leftOperand: {ty}, rightOperand: {ty}"), format!("{left}, {right}")),
    );
    let source = format!("function faultOp({params}) returns {ty} do\n  return {expression}\nend\nfunction entry() returns {ty} do\n  return faultOp({args})\nend\n");
    FaultCase { label, source, fault, input: EntryInput::None, int32 }
}

// @sace-calls check_compiled_faults
fn check_fault_case(case: &FaultCase, verified: &mut impl FnMut(&'static str)) -> Vec<String> {
    let module = match parse_module(&case.source) {
        Ok(module) => module,
        Err(error) => return vec![format!("parse: {error}")],
    };
    if let Err(error) = check_module(&module) {
        return vec![format!("check: {error}")];
    }
    let array = matches!(case.input, EntryInput::Array);
    let args = if array { vec![EvalValue::List(vec![EvalValue::Int(7), EvalValue::Int(9)])] } else { Vec::new() };
    let actual = eval_checked_module_with_args(&module, "entry", &args, 100_000);
    if actual != Ok(EvalOutcome::Fault(case.fault.clone())) {
        return vec![format!("interpreter expected {:?}, got {actual:?}", case.fault)];
    }
    verified("interpreter");
    // JIT, WASM and AOT do not lower `arrayGet` over a fixed `Array`.
    let mut errors = if array { Vec::new() } else { check_compiled_faults(&module, case.int32, verified) };
    errors.extend(check_source_backends(
        &module, case.input, SourceExpectation::Trap, "fault_parity", TelemetrySink::None, verified,
    ));
    errors
}

// @sace-calls verify_aot_trap
fn check_compiled_faults(module: &Module, int32: bool, verified: &mut impl FnMut(&'static str)) -> Vec<String> {
    let mut errors = Vec::new();
    match compile_module_native(module) {
        Ok(jit) => {
            let result = if int32 {
                jit.call_i32("entry", &[]).map(i64::from)
            } else {
                jit.call_i64("entry", &[])
            };
            match result {
                Err(JitError::RuntimeTrap { .. }) => verified("jit"),
                other => errors.push(format!("JIT expected runtime trap, got {other:?}")),
            }
        }
        Err(error) => errors.push(format!("JIT compile: {error}")),
    }
    if node_available() {
        match compile_module_wasm(module) {
            Ok(wasm) => match run_wasm_with_runtime(&wasm.bytes, "entry", &[]) {
                Err(WasmError::Trap { message, .. }) if message == "unreachable" => verified("wasm"),
                other => errors.push(format!("WASM expected unreachable trap, got {other:?}")),
            },
            Err(error) => errors.push(format!("WASM compile: {error}")),
        }
    }
    #[cfg(unix)]
    if cc_available() {
        match compile_module_object(module) {
            Ok(object) => match verify_aot_trap(&object.object_bytes, "fault_aot") {
                Ok(()) => verified("aot"),
                Err(error) => errors.push(format!("AOT [{}]: {}", error.sig, error.detail)),
            },
            Err(error) => errors.push(format!("AOT compile: {error}")),
        }
    }
    errors
}

/// Returns whether an emitted case could only be checked for syntax, if at all.
// @sace-calls validate_st_fault
fn check_st_fault(case: &FaultCase, verified: &mut impl FnMut(&'static str)) -> Result<bool, String> {
    let code = match case.fault {
        SalFault::Overflow => 1,
        SalFault::DivByZero => 2,
        SalFault::CastOverflow => 3,
        _ => return Ok(false),
    };
    let module = parse_module(&case.source).map_err(|error| format!("parse: {error}"))?;
    let Ok(st) = emit_module(&module, EmitTarget::St) else { return Ok(false); };
    let Some((kind, bin)) = st_validator_tool() else { return Ok(true); };
    let observed = kind.validate_st_fault(&st, code, bin, SUBPROCESS_TIMEOUT)
        .map_err(|(sig, detail)| format!("st [{sig}]: {detail}"))?;
    if observed {
        verified("st");
    }
    Ok(!observed)
}

#[cfg(test)]
#[path = "../tests/constant_cast_cases/mod.rs"]
mod constant_cast_cases;
