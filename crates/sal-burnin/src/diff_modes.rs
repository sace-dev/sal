//! Rich feature, nested aggregate, scalar edit, negative soundness, multi-target emitter (incl. WGSL),
//! and AOT native ELF/Mach-O differential checks.

use crate::diff::{DiffConfig, generate_non_decimal_ast, parse_checked_module, verify_leak_clean};
use crate::diff_emit::{
    EmitCheckKind, verify_emitted_host_targets, verify_emitted_targets,
    verify_scalar_edit_emit_targets,
};
use crate::diff_exec::{
    AotRtCache, verify_aot_decimal_binary, verify_aot_i64_binary, verify_aot_i64_with_rt_binary,
};
use crate::diff_wave1::{
    classify_aot_i64_failure, classify_aot_rt_i64_failure, classify_live_emit_failure,
    record_aot_error, run_agg_parity_case, run_scalar_edit_parity_case, run_wgsl_emit_checks,
};
use crate::gen_ast::render_ast_program;
use crate::gen_ast_eval::eval_ast_program;
use crate::gen_numeric::{DecimalCase, generate_decimal_case};
use crate::gen_rich::{
    generate_emit_edge_case, generate_emit_supported_case, generate_emit_unsupported_case,
    generate_negative_case, generate_pool_cow_case, generate_rich_jit_case,
};
use crate::gen_wave1::{
    generate_emit_rich_host_case, generate_nested_agg_case, generate_scalar_edit_case,
};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::sal_rt_dec_mark;
use sal_codegen::{EmitError, compile_module_native, compile_module_object, emit_module};
use sal_core::{Module, check_module, parse_module};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

pub(crate) struct AotCheck<'a> {
    pub expected: i64,
    pub seed: u64,
    pub src: &'a str,
    pub tag: &'a str,
    pub shrink_tag: &'a str,
    pub compile_sig: Option<&'a str>,
}

pub(crate) fn run_aot_i64_check(
    m: &Module, check: &AotCheck<'_>, rt_cache: Option<&mut AotRtCache>, telemetry: &Telemetry, bugs: &BugRegistry,
) {
    let use_rt = rt_cache.is_some();
    let classify = |c: &str| {
        if use_rt { classify_aot_rt_i64_failure(c, check.expected, check.shrink_tag) }
        else { classify_aot_i64_failure(c, check.expected, check.shrink_tag) }
    };
    match compile_module_object(m) {
        Ok(art) => {
            let res = match rt_cache {
                Some(cache) => verify_aot_i64_with_rt_binary(&art.object_bytes, check.expected, cache, check.tag),
                None => verify_aot_i64_binary(&art.object_bytes, check.expected, check.tag),
            };
            match res {
                Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
                Err(e) => record_aot_error(bugs, &e, check.seed, check.src, classify),
            }
        }
        Err(e) => {
            if let Some(sig) = check.compile_sig {
                let _ = bugs.record_non_source_bug("aot", sig, &format!("{e}"), check.seed, check.src);
            } else {
                let _ = bugs.record_classified_bug("aot", "aot_compile_fail", &format!("{e}"), check.seed, check.src, classify);
            }
        }
    }
}

pub(crate) fn run_aot_decimal_check(
    m: &Module, dcase: &DecimalCase, seed: u64, tags: (&str, &str),
    rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry,
) {
    match compile_module_object(m) {
        Ok(art) => match verify_aot_decimal_binary(
            &art.object_bytes, dcase.expected_mantissa, dcase.expected_scale, dcase.expected_lt, rt_cache, tags.0,
        ) {
            Ok(()) => { telemetry.aot_binaries.fetch_add(1, Ordering::Relaxed); }
            Err(e) => { let _ = bugs.record_non_source_bug("aot", e.sig, &e.detail, seed, &dcase.source); }
        },
        Err(e) => { let _ = bugs.record_non_source_bug("aot", tags.1, &format!("{e}"), seed, &dcase.source); }
    }
}

pub(crate) struct EmitCase<'a> {
    pub expected: i64,
    pub seed: u64,
    pub src: &'a str,
    pub run_compilers: bool,
    pub tag: &'a str,
    pub sig_prefix: &'a str,
    pub kind: EmitCheckKind,
}

pub(crate) fn run_emit_case_check(m: &Module, case: &EmitCase<'_>, telemetry: &Telemetry, bugs: &BugRegistry) {
    let res = match case.kind {
        EmitCheckKind::AllTargets => verify_emitted_targets(m, case.expected, case.run_compilers, case.tag),
        EmitCheckKind::HostTargets => verify_emitted_host_targets(m, case.expected, case.run_compilers, case.tag),
        EmitCheckKind::ScalarEditTargets => verify_scalar_edit_emit_targets(m, case.expected, case.run_compilers, case.tag),
    };
    match res {
        Ok(count) => { telemetry.emit_checks.fetch_add(count, Ordering::Relaxed); }
        Err((sig, detail)) => {
            let full_sig = if case.sig_prefix.is_empty() { sig } else { format!("{}{sig}", case.sig_prefix) };
            let _ = bugs.record_classified_bug("emit", &full_sig, &detail, case.seed, case.src, |c| {
                classify_live_emit_failure(c, case.run_compilers, case.kind)
                    .map(|s| if case.sig_prefix.is_empty() { s } else { format!("{}{s}", case.sig_prefix) })
            });
        }
    }
}

// @sace-calls parse_checked_module
pub fn run_rich_and_negative_step(
    rng: &mut Rng, cfg: DiffConfig, rt_cache: &mut AotRtCache, telemetry: &Telemetry, bugs: &BugRegistry, iter_num: u64,
) {
    let run_aot_now = iter_num.is_multiple_of(8);

    // 1. Record + edit + Choice + exhaustive match + as cast (Ref == JIT == WASM == AOT)
    let rseed = rng.next_u64();
    let rcase = generate_rich_jit_case(rng, rseed);
    run_agg_parity_case("rich", &rcase, cfg, telemetry, bugs, run_aot_now);

    // 2. Nested Record-in-Record + nested Choice-with-Record + nested edit (Ref == JIT == WASM == AOT)
    let nseed = rng.next_u64();
    let ncase = generate_nested_agg_case(rng, nseed);
    run_agg_parity_case("nested", &ncase, cfg, telemetry, bugs, run_aot_now);

    // 3. Scalar edit (Int, Decimal, nested record field) across Ref == JIT == WASM == AOT == C11 == Rust == Swift
    run_scalar_edit_parity_case(rng, cfg, rt_cache, telemetry, bugs, run_aot_now);

    // 4. Pool/Id + CoW List/Map zero-leak JIT check
    let pseed = rng.next_u64();
    let pcase = generate_pool_cow_case(rng, pseed);
    if let Some(m) = parse_checked_module(&pcase.source)
        && let Ok(jit) = compile_module_native(&m)
    {
        let mark = sal_rt_dec_mark();
        let got = jit.call_i64("entry", &[]).ok();
        verify_leak_clean(mark, cfg.check_global_leaks, "diff", pcase.seed, &pcase.source, bugs);
        if got != Some(pcase.expected) {
            let _ = bugs.record_non_source_bug(
                "diff", "pool_cow_jit_mismatch", &format!("expected {}, got {got:?}", pcase.expected),
                pcase.seed, &pcase.source,
            );
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }

    // 5. Adversarial negative soundness check (must ALWAYS fail check_module!)
    for _ in 0..2 {
        let ncase = generate_negative_case(rng);
        match parse_module(&ncase.source) {
            Ok(m) => match check_module(&m) {
                Ok(()) => {
                    let _ = bugs.record_non_source_bug(
                        "soundness", &format!("negative_accepted_{}", ncase.label),
                        "Stage 0 checker accepted an unsound program!", rng.next_u64(), &ncase.source,
                    );
                }
                Err(err) => {
                    if !err.diagnostics.iter().any(|d| d.message.contains(ncase.expected_substr)) {
                        let _ = bugs.record_non_source_bug(
                            "soundness", &format!("negative_wrong_diag_{}", ncase.label),
                            &format!("expected `{}` in {:?}", ncase.expected_substr, err.diagnostics),
                            rng.next_u64(), &ncase.source,
                        );
                    }
                }
            },
            Err(e) => {
                let _ = bugs.record_non_source_bug(
                    "soundness", &format!("negative_parse_{}", ncase.label), &format!("{e}"), 0, &ncase.source,
                );
            }
        }
        telemetry.diff_programs.fetch_add(1, Ordering::Relaxed);
    }
}

// @sace-calls parse_checked_module
// @sace-calls run_emit_case_check
pub fn run_emit_step(rng: &mut Rng, telemetry: &Telemetry, bugs: &BugRegistry, run_compilers: bool) {
    let seed = rng.next_u64();
    let scase = generate_emit_supported_case(rng, seed);
    let hseed = rng.next_u64();
    let hcase = generate_emit_rich_host_case(rng, hseed);
    let eseed = rng.next_u64();
    let ecase = generate_scalar_edit_case(rng, eseed);

    for (case_seed, src, expected, tag, kind) in [
        (scase.seed, scase.source.as_str(), scase.expected, "emit", EmitCheckKind::AllTargets),
        (hcase.seed, hcase.source.as_str(), hcase.expected, "emit_host", EmitCheckKind::HostTargets),
        (ecase.seed, ecase.source.as_str(), ecase.expected, "emit_se", EmitCheckKind::ScalarEditTargets),
    ] {
        if let Some(m) = parse_checked_module(src) {
            run_emit_case_check(
                &m,
                &EmitCase { expected, seed: case_seed, src, run_compilers, tag, sig_prefix: "", kind },
                telemetry, bugs,
            );
        }
    }

    run_wgsl_emit_checks(rng, seed, telemetry, bugs);

    let ucase = generate_emit_unsupported_case(rng);
    if let Some(m) = parse_checked_module(&ucase.source) {
        for &target in ucase.must_reject_targets {
            match emit_module(&m, target) {
                Err(EmitError::Unsupported { .. }) => { telemetry.emit_checks.fetch_add(1, Ordering::Relaxed); }
                Ok(out) => {
                    let _ = bugs.record_non_source_bug(
                        "emit", &format!("emit_accepted_unsupported_{}_{target:?}", ucase.label),
                        &format!("expected fail-closed EmitError, emitted {} bytes", out.len()), seed, &ucase.source,
                    );
                }
            }
        }
    }

    let (elabel, esrc) = generate_emit_edge_case(rng);
    if let Some(m) = parse_checked_module(&esrc) {
        for target in crate::quality_suites::TARGETS {
            match emit_module(&m, target) {
                Ok(code) if !crate::diff_emit::is_placeholder_output(&code) => {
                    telemetry.emit_checks.fetch_add(1, Ordering::Relaxed);
                }
                Err(EmitError::Unsupported { .. }) => { telemetry.emit_checks.fetch_add(1, Ordering::Relaxed); }
                Ok(_) => {
                    let _ = bugs.record_non_source_bug(
                        "emit", &format!("emit_edge_placeholder_{elabel}_{target:?}"),
                        "emitter produced placeholder or empty output on advanced construct", seed, &esrc,
                    );
                }
            }
        }
    }
}

// @sace-calls parse_checked_module
// @sace-calls generate_non_decimal_ast
// @sace-calls run_aot_decimal_check
// @sace-calls run_aot_i64_check
pub fn run_aot_worker(seed: u64, telemetry: Arc<Telemetry>, bugs: Arc<BugRegistry>, stop: Arc<AtomicBool>) {
    let mut rng = Rng::new(seed);
    let mut rt_cache = AotRtCache::new();
    let mut iter = 0u64;
    while !stop.load(Ordering::Acquire) {
        let case_seed = rng.next_u64();
        match iter % 5 {
            3 => {
                let dcase = generate_decimal_case(&mut rng, case_seed);
                if let Some(m) = parse_checked_module(&dcase.source) {
                    run_aot_decimal_check(
                        &m, &dcase, case_seed, ("aot_dec", "aot_decimal_compile_fail"),
                        &mut rt_cache, &telemetry, &bugs,
                    );
                }
            }
            4 => {
                let scase = generate_scalar_edit_case(&mut rng, case_seed);
                if let Some(m) = parse_checked_module(&scase.source) {
                    run_aot_i64_check(
                        &m,
                        &AotCheck {
                            expected: scase.expected, seed: case_seed, src: &scase.source,
                            tag: "aot_se", shrink_tag: "shrink_aot_se", compile_sig: None,
                        },
                        Some(&mut rt_cache), &telemetry, &bugs,
                    );
                }
            }
            bucket => {
                let (src, expected) = match bucket {
                    0 => { let r = generate_rich_jit_case(&mut rng, case_seed); (r.source, Some(r.expected)) }
                    1 => { let n = generate_nested_agg_case(&mut rng, case_seed); (n.source, Some(n.expected)) }
                    _ => { let p = generate_non_decimal_ast(&mut rng, false); (render_ast_program(&p), eval_ast_program(&p).ok()) }
                };
                if let Some(exp) = expected && let Some(m) = parse_checked_module(&src) {
                    run_aot_i64_check(
                        &m,
                        &AotCheck {
                            expected: exp, seed: case_seed, src: &src,
                            tag: "aot_mode", shrink_tag: "shrink_aot", compile_sig: None,
                        },
                        None, &telemetry, &bugs,
                    );
                }
            }
        }
        iter = iter.wrapping_add(1);
    }
}

pub fn run_emit_worker(seed: u64, telemetry: Arc<Telemetry>, bugs: Arc<BugRegistry>, stop: Arc<AtomicBool>) {
    let mut rng = Rng::new(seed);
    let mut iter = 0u64;
    while !stop.load(Ordering::Acquire) {
        run_emit_step(&mut rng, &telemetry, &bugs, iter.is_multiple_of(4));
        iter = iter.wrapping_add(1);
    }
}
