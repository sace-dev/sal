//! Wave 1 differential runners: Decimal128 (JIT/WASM/AOT), nested Record/Choice parity,
//! scalar `edit` parity across Ref/JIT/WASM/AOT/C11/Rust/Swift, and WGSL GPU checks.

use crate::diff::{
    DiffConfig, JitCallOutcome, classify_jit_outcome, classify_wasm_outcome, map_jit_result,
    parse_checked_module, verify_leak_clean,
};
use crate::diff_emit::{EmitCheckKind, classify_emit_module, verify_wgsl_supported_target};
use crate::diff_exec::{
    AotRtCache, AotVerifyError, node_available, run_wasm_i64_batch, verify_aot_i64_binary,
    verify_aot_i64_with_rt_binary,
};
use crate::diff_modes::{
    AotCheck, EmitCase, run_aot_decimal_check, run_aot_i64_check, run_emit_case_check,
};
use crate::gen_numeric::generate_decimal_case;
use crate::gen_rich::RichJitCase;
use crate::gen_wave1::{
    generate_scalar_edit_case, generate_wgsl_illegal_case, generate_wgsl_supported_case,
};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_dec_mark;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{
    EmitError, EmitTarget, WasmError, compile_module_native, compile_module_object,
    compile_module_wasm, emit_module,
};
use sal_core::ast::{Item, Module, TypeExpr};
use std::sync::atomic::Ordering;

const DECIMAL_FNS: [&str; 4] = ["evalMantissa", "evalScale", "evalEq", "evalLt"];

enum WasmEval { Value(i64), Trap, ExecError, Missing }

fn is_int_type(m: &Module, ty: &TypeExpr) -> bool {
    let mut cur = ty;
    for _ in 0..8 {
        match cur {
            TypeExpr::Named(n) if n == "Int" => return true,
            TypeExpr::Named(n) => {
                let Some(next) = m.items.iter().find_map(|it| match it {
                    Item::Unit(u) if u.name == *n => Some(&u.base),
                    Item::TypeAlias(t) if t.name == *n => Some(&t.base),
                    _ => None,
                }) else { return false };
                cur = next;
            }
            _ => return false,
        }
    }
    false
}

fn has_zero_arg_int_fn(m: &Module, name: &str) -> bool {
    m.items.iter().any(|it| {
        matches!(it, Item::Fn(f) if f.sig.name == name && f.sig.params.is_empty() && is_int_type(m, &f.sig.ret))
    })
}

// @sace-calls parse_checked_module
// @sace-calls has_zero_arg_int_fn
pub(crate) fn parse_checked_int_entry(src: &str) -> Option<Module> {
    let m = parse_checked_module(src)?;
    has_zero_arg_int_fn(&m, "entry").then_some(m)
}

#[must_use]
pub fn has_int_entry(src: &str) -> bool {
    parse_checked_int_entry(src).is_some()
}

fn eval_live_jit_i64(m: &Module) -> Option<i64> {
    compile_module_native(m).ok()?.call_i64("entry", &[]).ok()
}

fn eval_wasm_i64(bytes: &[u8], use_wasm_rt: bool) -> WasmEval {
    if use_wasm_rt {
        match run_wasm_with_runtime(bytes, "entry", &[]) {
            Ok(v) => WasmEval::Value(v),
            Err(WasmError::Trap { .. }) => WasmEval::Trap,
            Err(_) => WasmEval::ExecError,
        }
    } else {
        match run_wasm_i64_batch(&[("c", "entry", bytes)]) {
            Ok(map) => match map.get("c").copied() {
                Some(Some(v)) => WasmEval::Value(v),
                Some(None) => WasmEval::Trap,
                None => WasmEval::Missing,
            },
            Err(_) => WasmEval::ExecError,
        }
    }
}

fn eval_decimal_quad(mut call: impl FnMut(&str) -> Option<i64>) -> [Option<i64>; 4] {
    [call(DECIMAL_FNS[0]), call(DECIMAL_FNS[1]), call(DECIMAL_FNS[2]), call(DECIMAL_FNS[3])]
}

// @sace-calls eval_wasm_i64
#[must_use]
pub fn classify_live_jit_i64_failure(src: &str, use_wasm_rt: bool) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(jit) = compile_module_native(&m) else { return Some("jit_compile_fail".to_string()) };
    let outcome = map_jit_result(jit.call_i64("entry", &[]));
    match outcome {
        JitCallOutcome::FunctionNotFound => return Some("jit_function_not_found".to_string()),
        JitCallOutcome::OtherJitError => return Some("jit_call_error".to_string()),
        JitCallOutcome::Value(_) | JitCallOutcome::RuntimeTrap => {}
    }
    if !node_available() { return None; }
    let wasm = compile_module_wasm(&m).ok()?;
    let wasm_oracle = match eval_wasm_i64(&wasm.bytes, use_wasm_rt) {
        WasmEval::Value(v) => Some(v),
        WasmEval::Trap => None,
        WasmEval::ExecError | WasmEval::Missing => return None,
    };
    classify_jit_outcome(outcome, wasm_oracle).map(ToString::to_string)
}

// @sace-calls oracle_value
// @sace-calls eval_wasm_i64
#[must_use]
pub fn classify_live_wasm_i64_failure(src: &str, use_wasm_rt: bool, expected_sig: &str) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(wasm) = compile_module_wasm(&m) else { return Some("wasm_compile".to_string()) };
    let jit = compile_module_native(&m).ok()?;
    let jit_val = map_jit_result(jit.call_i64("entry", &[])).oracle_value()?;
    let wasm_val = match eval_wasm_i64(&wasm.bytes, use_wasm_rt) {
        WasmEval::Value(v) => Some(v),
        WasmEval::Trap => None,
        WasmEval::ExecError => return Some("wasm_exec".to_string()),
        WasmEval::Missing => return None,
    };
    if wasm_val == jit_val { return None; }
    if expected_sig == "wasm_jit_mismatch" { return Some("wasm_jit_mismatch".to_string()); }
    classify_wasm_outcome(wasm_val, jit_val, jit_val).map(ToString::to_string)
}

#[must_use]
pub fn classify_live_emit_failure(src: &str, run_compilers: bool, kind: EmitCheckKind) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let live_expected = if run_compilers { eval_live_jit_i64(&m)? } else { 0 };
    classify_emit_module(&m, live_expected, run_compilers, kind)
}

fn classify_aot_i64_with_mode(src: &str, use_rt: bool, tag: &str) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(art) = compile_module_object(&m) else { return Some("aot_compile_fail".to_string()) };
    let live_expected = eval_live_jit_i64(&m)?;
    let res = if use_rt {
        let mut cache = AotRtCache::new();
        verify_aot_i64_with_rt_binary(&art.object_bytes, live_expected, &mut cache, tag)
    } else {
        verify_aot_i64_binary(&art.object_bytes, live_expected, tag)
    };
    res.err().map(|e| e.sig.to_string())
}

// @sace-calls classify_aot_i64_with_mode
pub fn classify_aot_i64_failure(src: &str, _expected: i64, tag: &str) -> Option<String> {
    classify_aot_i64_with_mode(src, false, tag)
}

// @sace-calls classify_aot_i64_with_mode
pub fn classify_aot_rt_i64_failure(src: &str, _expected: i64, tag: &str) -> Option<String> {
    classify_aot_i64_with_mode(src, true, tag)
}

// @sace-calls parse_checked_module
// @sace-calls has_zero_arg_int_fn
// @sace-calls eval_decimal_quad
pub fn classify_decimal_jit_failure(src: &str, _exp_m: i64, _exp_s: i64, _exp_lt: i64) -> Option<String> {
    if !node_available() { return None; }
    let m = parse_checked_module(src)?;
    if !DECIMAL_FNS.iter().all(|name| has_zero_arg_int_fn(&m, name)) { return None; }
    let jit = compile_module_native(&m).ok()?;
    let wasm = compile_module_wasm(&m).ok()?;
    let jit_vals = eval_decimal_quad(|f| jit.call_i64(f, &[]).ok());
    let wasm_vals = eval_decimal_quad(|f| run_wasm_with_runtime(&wasm.bytes, f, &[]).ok());
    if jit_vals.iter().any(Option::is_none) || wasm_vals.iter().any(Option::is_none) { return None; }
    (jit_vals != wasm_vals).then(|| "decimal_jit_mismatch".to_string())
}

pub fn classify_decimal_wasm_failure(src: &str, exp_m: i64, exp_s: i64, exp_lt: i64) -> Option<String> {
    classify_decimal_jit_failure(src, exp_m, exp_s, exp_lt).map(|_| "decimal_wasm_mismatch".to_string())
}

// @sace-calls eval_wasm_i64
pub fn classify_wasm_rt_i64_failure(src: &str, _expected: i64) -> Option<String> {
    let m = parse_checked_int_entry(src)?;
    let Ok(wasm) = compile_module_wasm(&m) else { return Some("scalar_edit_wasm_compile".to_string()) };
    let live_expected = eval_live_jit_i64(&m)?;
    match eval_wasm_i64(&wasm.bytes, true) {
        WasmEval::Value(v) if v != live_expected => Some("scalar_edit_wasm_mismatch".to_string()),
        WasmEval::Value(_) => None,
        WasmEval::Trap => Some("scalar_edit_wasm_trap".to_string()),
        WasmEval::ExecError | WasmEval::Missing => Some("scalar_edit_wasm_exec".to_string()),
    }
}

pub fn record_aot_error<F>(bugs: &BugRegistry, err: &AotVerifyError, seed: u64, src: &str, classify: F)
where
    F: Fn(&str) -> Option<String>,
{
    if err.sig == "aot_missing_cc" {
        let _ = bugs.record_non_source_bug("aot", err.sig, &err.detail, seed, src);
    } else {
        let _ = bugs.record_classified_bug("aot", err.sig, &err.detail, seed, src, classify);
    }
}

// @sace-calls parse_checked_module
// @sace-calls eval_decimal_quad
// @sace-calls run_aot_decimal_check
/// Execute a seeded `Decimal128` case across JIT, WASM, and AOT, verifying parity and zero leaks.
pub fn run_decimal_diff_case(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, iter_num: u64,
) {
    let dseed = rng.next_u64();
    let dcase = generate_decimal_case(rng, dseed);
    let Some(m) = parse_checked_module(&dcase.source) else { return };
    let expected = [Some(dcase.expected_mantissa), Some(dcase.expected_scale), Some(1), Some(dcase.expected_lt)];
    let check_quad = |sig: &str, label: &str, got: [Option<i64>; 4], classify: fn(&str, i64, i64, i64) -> Option<String>| {
        if got != expected {
            let [a, b, c, d] = got;
            let detail = format!("expected ({}, {}, 1, {}) {label}({a:?}, {b:?}, {c:?}, {d:?})", dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt);
            let _ = bugs.record_classified_bug("decimal", sig, &detail, dcase.seed, &dcase.source, |cand| {
                classify(cand, dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt)
            });
        }
    };
    if let Ok(jit) = compile_module_native(&m) {
        let mark = sal_rt_dec_mark();
        let got = eval_decimal_quad(|f| jit.call_i64(f, &[]).ok());
        verify_leak_clean(mark, cfg.check_global_leaks, "decimal", dcase.seed, &dcase.source, bugs);
        check_quad("decimal_jit_mismatch", "got ", got, classify_decimal_jit_failure);
    }
    if node_available() {
        match compile_module_wasm(&m) {
            Ok(wasm) => {
                let mark = sal_rt_dec_mark();
                let got = eval_decimal_quad(|f| run_wasm_with_runtime(&wasm.bytes, f, &[]).ok());
                verify_leak_clean(mark, cfg.check_global_leaks, "decimal", dcase.seed, &dcase.source, bugs);
                check_quad("decimal_wasm_mismatch", "wasm=", got, classify_decimal_wasm_failure);
            }
            Err(e) => { let _ = bugs.record_non_source_bug("decimal", "decimal_wasm_compile", &format!("{e}"), dcase.seed, &dcase.source); }
        }
    }
    if cfg.run_aot && iter_num.is_multiple_of(8) {
        run_aot_decimal_check(&m, &dcase, dcase.seed, ("dec_diff", "decimal_aot_compile_fail"), rt_cache, telemetry, bugs);
    }
    telemetry.decimal_ops.fetch_add(12, Ordering::Relaxed);
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
}

struct ParitySpec<'a> {
    tag: &'a str,
    seed: u64,
    source: &'a str,
    expected: i64,
    run_heavy: bool,
}

fn verify_parity_wasm(
    m: &Module, spec: &ParitySpec<'_>, use_rt: bool, jit_val: Option<i64>, check_global: bool, bugs: &BugRegistry,
) {
    let wasm = match compile_module_wasm(m) {
        Ok(w) => w,
        Err(e) => {
            let sig = format!("{}_wasm_compile", spec.tag);
            if use_rt {
                let _ = bugs.record_classified_bug("diff", &sig, &format!("{e}"), spec.seed, spec.source, |c| classify_wasm_rt_i64_failure(c, spec.expected));
            } else {
                let _ = bugs.record_non_source_bug("diff", &sig, &format!("{e}"), spec.seed, spec.source);
            }
            return;
        }
    };
    if use_rt {
        let wmark = sal_rt_dec_mark();
        let res = run_wasm_with_runtime(&wasm.bytes, "entry", &[]);
        verify_leak_clean(wmark, check_global, "diff", spec.seed, spec.source, bugs);
        let failure = match res {
            Ok(v) if v == spec.expected => None,
            Ok(v) => Some(("scalar_edit_wasm_mismatch", format!("scalar edit expected {}, wasm={v}", spec.expected))),
            Err(WasmError::Trap { message, .. }) => Some(("scalar_edit_wasm_trap", message)),
            Err(e) => Some(("scalar_edit_wasm_exec", format!("{e}"))),
        };
        if let Some((sig, detail)) = failure {
            let _ = bugs.record_classified_bug("diff", sig, &detail, spec.seed, spec.source, |c| classify_wasm_rt_i64_failure(c, spec.expected));
        }
    } else {
        match run_wasm_i64_batch(&[(spec.tag, "entry", wasm.bytes.as_slice())]) {
            Ok(map) => {
                let wasm_val = map.get(spec.tag).copied().flatten();
                if let Some(sig) = classify_wasm_outcome(wasm_val, Some(spec.expected), jit_val) {
                    let detail = format!("expected {}, wasm={wasm_val:?}", spec.expected);
                    let _ = bugs.record_classified_bug("diff", &format!("{}_{sig}", spec.tag), &detail, spec.seed, spec.source, |c| {
                        classify_live_wasm_i64_failure(c, false, sig).map(|s| format!("{}_{s}", spec.tag))
                    });
                }
            }
            Err(e) => { let _ = bugs.record_non_source_bug("diff", &format!("{}_wasm_exec", spec.tag), &e, spec.seed, spec.source); }
        }
    }
}

// @sace-calls parse_checked_module
// @sace-calls value
// @sace-calls verify_parity_wasm
// @sace-calls run_aot_i64_check
// @sace-calls run_emit_case_check
fn run_i64_parity_case(
    spec: &ParitySpec<'_>, cfg: DiffConfig, rt_cache: Option<&mut AotRtCache>, telemetry: &Telemetry, bugs: &BugRegistry,
) {
    let Some(m) = parse_checked_module(spec.source) else { return };
    let use_rt = rt_cache.is_some();
    let detail_prefix = if use_rt { "scalar edit " } else { "" };
    let mark = sal_rt_dec_mark();
    let mut jit_val = None;
    match compile_module_native(&m) {
        Ok(jit) => {
            let outcome = map_jit_result(jit.call_i64("entry", &[]));
            verify_leak_clean(mark, cfg.check_global_leaks, "diff", spec.seed, spec.source, bugs);
            jit_val = outcome.value();
            if let Some(sig) = classify_jit_outcome(outcome, Some(spec.expected)) {
                let detail = format!("{detail_prefix}expected {}, got {outcome:?}", spec.expected);
                let _ = bugs.record_classified_bug("diff", &format!("{}_{sig}", spec.tag), &detail, spec.seed, spec.source, |c| {
                    classify_live_jit_i64_failure(c, use_rt).map(|s| format!("{}_{s}", spec.tag))
                });
            }
        }
        Err(e) if use_rt => {
            let _ = bugs.record_classified_bug("diff", &format!("{}_jit_compile_fail", spec.tag), &format!("{e}"), spec.seed, spec.source, |c| {
                classify_live_jit_i64_failure(c, true).map(|s| format!("{}_{s}", spec.tag))
            });
        }
        Err(_) => {}
    }
    if node_available() { verify_parity_wasm(&m, spec, use_rt, jit_val, cfg.check_global_leaks, bugs); }
    if cfg.run_aot && spec.run_heavy {
        let (aot_tag, shrink_tag) = if use_rt { ("scalar_edit_aot", "shrink_se_aot") } else { (spec.tag, "shrink_aot") };
        run_aot_i64_check(
            &m,
            &AotCheck { expected: spec.expected, seed: spec.seed, src: spec.source, tag: aot_tag, shrink_tag, compile_sig: None },
            rt_cache, telemetry, bugs,
        );
    }
    if cfg.run_emit && use_rt {
        run_emit_case_check(
            &m,
            &EmitCase {
                expected: spec.expected, seed: spec.seed, src: spec.source, run_compilers: spec.run_heavy,
                tag: "scalar_edit_emit", sig_prefix: "", kind: EmitCheckKind::ScalarEditTargets,
            },
            telemetry, bugs,
        );
    }
    telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
}

// @sace-calls run_i64_parity_case
/// Run a Record/Choice/nested-aggregate case across `Ref == JIT == WASM == AOT`.
pub fn run_agg_parity_case(
    tag: &str, rcase: &RichJitCase, cfg: DiffConfig, telemetry: &Telemetry, bugs: &BugRegistry, run_aot_now: bool,
) {
    let spec = ParitySpec { tag, seed: rcase.seed, source: &rcase.source, expected: rcase.expected, run_heavy: run_aot_now };
    run_i64_parity_case(&spec, cfg, None, telemetry, bugs);
}

// @sace-calls run_i64_parity_case
/// Verify scalar `edit` (`Int`, `Decimal`, nested record field) across `Ref == JIT == WASM == AOT == C11 == Rust == Swift`.
pub fn run_scalar_edit_parity_case(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, run_heavy: bool,
) {
    let seed = rng.next_u64();
    let scase = generate_scalar_edit_case(rng, seed);
    let spec = ParitySpec { tag: "scalar_edit", seed: scase.seed, source: &scase.source, expected: scase.expected, run_heavy };
    run_i64_parity_case(&spec, cfg, Some(rt_cache), telemetry, bugs);
}

// @sace-calls parse_checked_module
pub(crate) fn verify_wgsl_illegal_rejection(
    src: &str, seed: u64, sigs: (&str, &str), detail_prefix: &str, telemetry: &Telemetry, bugs: &BugRegistry,
) {
    if let Some(m) = parse_checked_module(src) {
        match emit_module(&m, EmitTarget::Wgsl) {
            Err(EmitError::Unsupported { target: "wgsl", .. }) => { telemetry.emit_checks.fetch_add(1, Ordering::Relaxed); }
            Ok(out) => { let _ = bugs.record_non_source_bug("emit", sigs.0, &format!("{detail_prefix} ({} bytes)", out.len()), seed, src); }
            Err(other) => { let _ = bugs.record_non_source_bug("emit", sigs.1, &format!("{other}"), seed, src); }
        }
    }
}

// @sace-calls parse_checked_module
// @sace-calls verify_wgsl_illegal_rejection
/// Exercise `EmitTarget::Wgsl` on valid GPU kernels and GPU-illegal fail-closed negative cases.
pub fn run_wgsl_emit_checks(rng: &mut Rng, seed: u64, telemetry: &Telemetry, bugs: &BugRegistry) {
    let wseed = rng.next_u64();
    let wcase = generate_wgsl_supported_case(rng, wseed);
    if let Some(m) = parse_checked_module(&wcase.source) {
        match verify_wgsl_supported_target(&m) {
            Ok(count) => { telemetry.emit_checks.fetch_add(count, Ordering::Relaxed); }
            Err((sig, detail)) => { let _ = bugs.record_non_source_bug("emit", &sig, &detail, wcase.seed, &wcase.source); }
        }
    }
    let wbad = generate_wgsl_illegal_case(rng);
    let accepted_sig = format!("wgsl_accepted_{}", wbad.label);
    verify_wgsl_illegal_rejection(
        &wbad.source, seed, (&accepted_sig, "wgsl_wrong_error"), "WGSL accepted GPU-illegal module", telemetry, bugs,
    );
}
