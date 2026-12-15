//! Differential runner for recursive random Rich-SAL ASTs and random WGSL GPU kernels.

#[path = "diff_lean.rs"]
mod diff_lean;

pub use diff_lean::run_lean_numeric_parity_sample;
use crate::diff_emit::{EmitCheckKind, validate_wgsl_parity};
use crate::diff_exec::{AotRtCache, node_available};
use crate::diff_modes::{AotCheck, EmitCase, run_aot_i64_check, run_emit_case_check};
use crate::diff_wave1::{
    classify_live_jit_i64_failure, classify_live_wasm_i64_failure, verify_wgsl_illegal_rejection,
};
use crate::gen_ast::{AstProgram, generate_ast_program, render_ast_program};
use crate::gen_ast_eval::eval_ast_program;
use crate::gen_wgsl_ast::{generate_wgsl_ast_case, generate_wgsl_illegal_ast};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_dec_mark;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{
    EmitTarget, WasmError, compile_module_native, compile_module_wasm, emit_module,
};
use sal_core::Module;
use std::sync::atomic::Ordering;
use crate::diff::{DiffConfig, PendingWasm, check_live_allocations_zero, classify_jit_outcome, classify_wasm_outcome, flush_wasm_i64_batch, map_jit_result, parse_and_check_or_record, verify_leak_clean};
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module};

struct PendingEmit {
    seed: u64,
    has_scalar_edit: bool,
    module: Module,
    src: String,
    exp: i64,
}

fn run_chunked<T: Sync, F: Fn(&T, bool) + Sync>(items: &[T], check_single: bool, f: F) {
    if items.len() <= 1 {
        for item in items {
            f(item, check_single);
        }
        return;
    }
    let chunk_size = items.len().div_ceil(4).max(1);
    std::thread::scope(|s| {
        for chunk in items.chunks(chunk_size) {
            let f_ref = &f;
            s.spawn(move || {
                for item in chunk {
                    f_ref(item, false);
                }
            });
        }
    });
}

// @sace-calls check_live_allocations_zero
// @sace-calls value
fn eval_ast_jit(
    m: &Module,
    prog: &AstProgram,
    src: &str,
    expected: Option<i64>,
    cfg: DiffConfig,
    bugs: &BugRegistry,
) -> Option<Option<i64>> {
    match compile_module_native(m) {
        Ok(jit) => {
            let mark = sal_rt_dec_mark();
            let outcome = map_jit_result(jit.call_i64("entry", &[]));
            verify_leak_clean(mark, cfg.check_global_leaks, "diff", prog.seed, src, bugs);
            if prog.use_decimal {
                let _ = check_live_allocations_zero(
                    cfg.check_global_leaks,
                    ("diff", "ast_decimal_live_leak"),
                    "after Decimal AST call",
                    prog.seed,
                    src,
                    bugs,
                );
            }
            if let Some(sig) = classify_jit_outcome(outcome, expected) {
                let full = format!("ast_{sig}");
                let detail = format!("ref={expected:?} jit={outcome:?}");
                let _ = bugs.record_classified_bug("diff", &full, &detail, prog.seed, src, |c| {
                    classify_live_jit_i64_failure(c, prog.use_decimal).map(|s| format!("ast_{s}"))
                });
            }
            Some(outcome.value())
        }
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "ast_jit_compile_fail", &format!("{e}"), prog.seed, src, |c| {
                classify_live_jit_i64_failure(c, prog.use_decimal).map(|s| format!("ast_{s}"))
            });
            None
        }
    }
}

fn check_wasm_result(
    use_decimal: bool,
    seed: u64,
    src: &str,
    expected: Option<i64>,
    jit_val: Option<i64>,
    wasm_val: Option<i64>,
    bugs: &BugRegistry,
) {
    if let Some(sig) = classify_wasm_outcome(wasm_val, expected, jit_val) {
        let full = format!("ast_{sig}");
        let detail = format!("ref={expected:?} jit={jit_val:?} wasm={wasm_val:?}");
        let _ = bugs.record_classified_bug("diff", &full, &detail, seed, src, |c| {
            classify_live_wasm_i64_failure(c, use_decimal, sig).map(|s| format!("ast_{s}"))
        });
    }
}

fn verify_wasm_decimal(p: &PendingWasm, check_global: bool, bugs: &BugRegistry) {
    let wmark = sal_rt_dec_mark();
    let res = run_wasm_with_runtime(&p.bytes, "entry", &[]);
    verify_leak_clean(wmark, check_global, "diff", p.seed, &p.src, bugs);
    let wasm_val = match res {
        Ok(v) => Some(v),
        Err(WasmError::Trap { .. }) => None,
        Err(e) => {
            let _ = bugs.record_classified_bug("diff", "ast_wasm_exec", &format!("{e}"), p.seed, &p.src, |c| {
                classify_live_wasm_i64_failure(c, true, "wasm_exec").map(|s| format!("ast_{s}"))
            });
            return;
        }
    };
    check_wasm_result(true, p.seed, &p.src, p.expected, p.jit_val, wasm_val, bugs);
}

// @sace-calls flush_wasm_i64_batch
fn flush_wasm_batch(pending: &[PendingWasm], bugs: &BugRegistry) {
    flush_wasm_i64_batch(
        pending,
        |p, wasm_val| check_wasm_result(false, p.seed, &p.src, p.expected, p.jit_val, wasm_val, bugs),
        |p| {
            let _ = bugs.record_non_source_bug("diff", "ast_wasm_missing", "missing WASM result", p.seed, &p.src);
        },
        |e| {
            if let Some(first) = pending.first() {
                let _ = bugs.record_non_source_bug("diff", "ast_wasm_batch_err", e, first.seed, &first.src);
            }
        },
    );
}

// @sace-calls run_aot_i64_check
fn verify_aot_ast(
    m: &Module,
    prog: &AstProgram,
    src: &str,
    exp: i64,
    rt_cache: &mut AotRtCache,
    (telemetry, bugs): (&Telemetry, &BugRegistry),
) {
    let (tag, shrink_tag, cache) = if prog.use_decimal {
        ("ast_aot_rt", "shrink_ast_rt", Some(rt_cache))
    } else {
        ("ast_aot", "shrink_ast", None)
    };
    run_aot_i64_check(
        m,
        &AotCheck { expected: exp, seed: prog.seed, src, tag, shrink_tag, compile_sig: Some("ast_aot_compile_fail") },
        cache,
        telemetry,
        bugs,
    );
}

// @sace-calls run_emit_case_check
fn run_pending_emit(item: &PendingEmit, telemetry: &Telemetry, bugs: &BugRegistry) {
    let (kind, tag) = if item.has_scalar_edit {
        (EmitCheckKind::ScalarEditTargets, "ast_se_emit")
    } else {
        (EmitCheckKind::HostTargets, "ast_host_emit")
    };
    run_emit_case_check(
        &item.module,
        &EmitCase {
            expected: item.exp, seed: item.seed, src: &item.src,
            run_compilers: true, tag, sig_prefix: "ast_", kind,
        },
        telemetry,
        bugs,
    );
}

// @sace-calls parse_and_check_or_record
// @sace-calls run_chunked
// @sace-calls check_live_allocations_zero
/// Run a batch of generated `AstProgram`s across `Ref == JIT == WASM` (batching non-Decimal
/// WASM runs into one Node process, and fanning out Decimal WASM and heavy compiler checks).
pub fn run_ast_batch(
    cases: &[(AstProgram, bool)],
    cfg: DiffConfig,
    rt_cache: &mut AotRtCache,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
) {
    let mut pending_wasm = Vec::new();
    let mut pending_dec_wasm = Vec::new();
    let mut pending_emits = Vec::new();
    for (idx, (prog, run_heavy)) in cases.iter().enumerate() {
        let src = render_ast_program(prog);
        let expected = eval_ast_program(prog).ok();
        let Some(m) = parse_and_check_or_record(
            "diff", ("ast_gen_parse_fail", "ast_gen_check_fail"), "", prog.seed, &src, bugs,
        ) else {
            continue;
        };
        let oracle = eval_checked_module(&m, "entry", 100_000);
        let agrees = match &oracle {
            Ok(EvalOutcome::Value(EvalValue::Int(value))) => expected == Some(*value),
            Ok(EvalOutcome::Fault(SalFault::Overflow | SalFault::DivByZero | SalFault::CastOverflow)) => expected.is_none(),
            _ => false,
        };
        if !agrees {
            let detail = format!("generated oracle={expected:?}, SAL interpreter={oracle:?}");
            let _ = bugs.record_non_source_bug("diff", "ast_interpreter_mismatch", &detail, prog.seed, &src);
        }
        let Some(jit_val) = eval_ast_jit(&m, prog, &src, expected, cfg, bugs) else {
            continue;
        };
        if node_available() {
            match compile_module_wasm(&m) {
                Ok(w) => {
                    let entry = PendingWasm {
                        name: format!("ast_{idx}"),
                        seed: prog.seed,
                        src: src.clone(),
                        expected,
                        jit_val,
                        bytes: w.bytes,
                    };
                    if prog.use_decimal { pending_dec_wasm.push(entry); } else { pending_wasm.push(entry); }
                }
                Err(e) => {
                    let _ = bugs.record_classified_bug("diff", "ast_wasm_compile", &format!("{e}"), prog.seed, &src, |c| {
                        classify_live_wasm_i64_failure(c, prog.use_decimal, "wasm_compile").map(|s| format!("ast_{s}"))
                    });
                }
            }
        }
        if *run_heavy && let Some(exp) = expected {
            if cfg.run_aot {
                verify_aot_ast(&m, prog, &src, exp, rt_cache, (telemetry, bugs));
            }
            if cfg.run_emit {
                pending_emits.push(PendingEmit { seed: prog.seed, has_scalar_edit: prog.has_scalar_edit, module: m, src, exp });
            }
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }

    flush_wasm_batch(&pending_wasm, bugs);
    run_chunked(&pending_dec_wasm, cfg.check_global_leaks, |p, check_global| {
        verify_wasm_decimal(p, check_global, bugs);
    });
    if pending_dec_wasm.len() > 1 && let Some(first) = pending_dec_wasm.first() {
        let _ = check_live_allocations_zero(
            cfg.check_global_leaks,
            ("diff", "ast_wasm_decimal_live_leak"),
            "after Decimal WASM batch",
            first.seed,
            &first.src,
            bugs,
        );
    }
    run_chunked(&pending_emits, false, |item, _| run_pending_emit(item, telemetry, bugs));
}

fn has_balanced_delims(code: &str) -> bool {
    let (mut braces, mut parens) = (0i64, 0i64);
    for ch in code.chars() {
        match ch {
            '{' => braces += 1,
            '}' => { braces -= 1; if braces < 0 { return false; } }
            '(' => parens += 1,
            ')' => { parens -= 1; if parens < 0 { return false; } }
            _ => {}
        }
    }
    braces == 0 && parens == 0
}

/// Emit a random GPU-admissible AST module to `EmitTarget::Wgsl`, verify structure,
/// and validate via `naga` when installed.
pub fn verify_wgsl_ast_module(module: &Module, expected_fns: &[String]) -> Result<u64, (String, String)> {
    let code = emit_module(module, EmitTarget::Wgsl)
        .map_err(|e| ("emit_wgsl_ast_failed".to_string(), format!("{e}")))?;
    if crate::diff_emit::is_placeholder_output(&code) {
        return Err(("emit_wgsl_ast_placeholder".to_string(), "WGSL emitted empty/placeholder output".to_string()));
    }
    if !has_balanced_delims(&code) {
        return Err(("emit_wgsl_ast_unbalanced".to_string(), "WGSL output has unbalanced braces/parens".to_string()));
    }
    for fname in expected_fns {
        let needle = format!("fn {fname}(");
        if !code.contains(&needle) {
            return Err(("emit_wgsl_ast_missing_fn".to_string(), format!("WGSL missing `{needle}`")));
        }
    }
    if let Some(entry) = expected_fns.last() {
        validate_wgsl_parity(module, &code, entry, true, "wgsl_ast")?;
    }
    Ok(1)
}

// @sace-calls parse_and_check_or_record
// @sace-calls verify_wgsl_illegal_rejection
/// Exercise `EmitTarget::Wgsl` on random valid GPU AST modules and random GPU-illegal modules.
pub fn run_wgsl_ast_checks(rng: &mut Rng, telemetry: &Telemetry, bugs: &BugRegistry) {
    let wseed = rng.next_u64();
    let wcase = generate_wgsl_ast_case(rng, wseed);
    if let Some(m) = parse_and_check_or_record(
        "emit", ("wgsl_ast_gen_parse", "wgsl_ast_gen_check"), "", wcase.seed, &wcase.source, bugs,
    ) {
        match verify_wgsl_ast_module(&m, &wcase.expected_fns) {
            Ok(n) => { telemetry.emit_checks.fetch_add(n, Ordering::Relaxed); }
            Err((sig, detail)) => { let _ = bugs.record_non_source_bug("emit", &sig, &detail, wcase.seed, &wcase.source); }
        }
    }

    let bseed = rng.next_u64();
    let bcase = generate_wgsl_illegal_ast(rng, bseed);
    let accepted_sig = format!("wgsl_ast_accepted_{}", bcase.label);
    verify_wgsl_illegal_rejection(
        &bcase.source, bcase.seed, (&accepted_sig, "wgsl_ast_wrong_err"), "WGSL accepted illegal module", telemetry, bugs,
    );
}

/// Run one differential step of recursive random Rich-SAL ASTs + random WGSL GPU kernels.
pub fn run_ast_diff_step(
    rng: &mut Rng,
    cfg: DiffConfig,
    rt_cache: &mut AotRtCache,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
    iter_num: u64,
) {
    let run_heavy = iter_num.is_multiple_of(8);
    let safe_seed = rng.next_u64();
    let safe_prog = generate_ast_program(rng, safe_seed, false);
    let trap_seed = rng.next_u64();
    let trap_prog = generate_ast_program(rng, trap_seed, true);
    run_ast_batch(&[(safe_prog, run_heavy), (trap_prog, false)], cfg, rt_cache, telemetry, bugs);

    if cfg.run_emit {
        run_wgsl_ast_checks(rng, telemetry, bugs);
    }
}
