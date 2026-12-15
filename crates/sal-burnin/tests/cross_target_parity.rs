mod common;

use sal_burnin::diff_emit::{st_fault_execution_available, verify_wgsl_value};
use sal_burnin::diff_exec::wgsl_runner_available;
use sal_burnin::gen_wave1::generate_wgsl_supported_case;
use sal_burnin::rng::Rng;

#[test]
fn wgsl_compute_matches_checked_interpreter() {
    if !wgsl_runner_available() {
        eprintln!("live WGSL skipped: sal-wgsl-runner unavailable");
        return;
    }
    let seed = 0x5a1_1234;
    let mut rng = Rng::new(seed);
    let case = generate_wgsl_supported_case(&mut rng, seed);
    let module = common::check_sal(&case.source);
    // @sace-calls verify_wgsl_value
    verify_wgsl_value(&module, "kernelEval").expect("match the live float bit pattern");

    let module =
        common::check_sal("function entry() returns Int32 do return (123456789 as Int32) end");
    verify_wgsl_value(&module, "entry").expect("match the live integer readback");
}

#[test]
fn wgsl_edit_of_record_fields_matches_checked_interpreter() {
    // Nested fields, an `edit` parameter as root, unit returns, two field edits in one
    // call and a call in a loop condition. Skips execution without a runner.
    let source = "\
record Leaf\n\
\x20 v: Int32\n\
\x20 w: Int32\n\
end\n\
record Box\n\
\x20 leaf: Leaf\n\
\x20 n: Int32\n\
end\n\
function bump(edit x: Int32, by: Int32) returns Int32\n\
\x20 effects none\n\
do\n\
\x20 x = x + by\n\
\x20 return x\n\
end\n\
function tick(edit x: Int32)\n\
\x20 effects none\n\
do\n\
\x20 x = x + (1 as Int32)\n\
\x20 return\n\
end\n\
function swapAdd(edit x: Int32, edit y: Int32)\n\
\x20 effects none\n\
do\n\
\x20 let keep: Int32 = x\n\
\x20 x = y\n\
\x20 y = keep + (100 as Int32)\n\
\x20 return\n\
end\n\
function drive(edit b: Box) returns Int32\n\
\x20 effects none\n\
do\n\
\x20 tick(edit b.leaf.v)\n\
\x20 tick(edit b.n)\n\
\x20 return bump(edit b.leaf.w, (5 as Int32))\n\
end\n\
function entry() returns Int32\n\
\x20 effects none\n\
do\n\
\x20 let mut a: Box = Box(leaf: Leaf(v: (1 as Int32), w: (2 as Int32)), n: (3 as Int32))\n\
\x20 let mut c: Box = Box(leaf: Leaf(v: (4 as Int32), w: (5 as Int32)), n: (6 as Int32))\n\
\x20 let first: Int32 = drive(edit a)\n\
\x20 swapAdd(edit a.leaf.v, edit c.n)\n\
\x20 while bump(edit c.leaf.v, (1 as Int32)) < (8 as Int32)\n\
\x20   tick(edit c.n)\n\
\x20 end\n\
\x20 return first * (1000000 as Int32) + a.leaf.v * (100000 as Int32) + c.n * (1000 as Int32) + c.leaf.v * (100 as Int32) + a.n + a.leaf.w\n\
end\n\
";
    let module = common::check_sal(source);
    verify_wgsl_value(&module, "entry").expect("match the field write-backs");
}

#[test]
fn lean_numeric_sample_matches_checked_interpreter() {
    use sal_burnin::diff_ast::run_lean_numeric_parity_sample;
    use sal_burnin::lean_oracle::LeanBatchOracle;

    let available = LeanBatchOracle::discover().is_ok();
    // @sace-calls run_lean_numeric_parity_sample
    let checked = run_lean_numeric_parity_sample(0x5a1_1ea4, 24).expect("agree with Lean");
    assert_eq!(checked, if available { 24 } else { 0 });
    eprintln!("Lean oracle samples checked: {checked}");
}

#[test]
fn generated_collections_and_decimal_match_available_backends() {
    use sal_burnin::diff::DiffConfig;
    use sal_burnin::diff_exec::{AotRtCache, cc_available, kotlin_available, node_available, rustc_available, swiftc_available};
    use sal_burnin::diff_heap_ast::{verify_heap_host_backends, verify_valid_heap_ast_case};
    use sal_burnin::gen_heap_ast::{HeapAstFamily, generate_heap_ast_case};
    use sal_burnin::shrink::BugRegistry;
    use sal_burnin::telemetry::Telemetry;
    use std::sync::Arc;
    use std::sync::atomic::Ordering;

    let output = common::make_temp_dir("cross_target");
    let telemetry = Arc::new(Telemetry::new(60, output.0.clone()).expect("initialize counters"));
    let bugs = BugRegistry::new(output.0.clone(), Arc::clone(&telemetry));
    let cfg = DiffConfig { run_aot: true, run_emit: true, check_global_leaks: false };
    let mut cache = AotRtCache::new();
    let mut failures = Vec::new();
    // Most Pool programs touch a stale handle, where the interpreter only confirms the
    // fault. Add one that never does so Pool values are compared as well.
    let live_pool = (0x5a1_c000_u64..)
        .map(|seed| generate_heap_ast_case(&mut Rng::new(seed), seed, HeapAstFamily::GenPool))
        .find(|case| !case.expected_stale)
        .expect("a Pool program without stale handles");
    let families = [HeapAstFamily::StringBytes, HeapAstFamily::CowListMap, HeapAstFamily::GenPool,
        HeapAstFamily::ValidSecretMust, HeapAstFamily::Decimal];
    let mut cases = families.into_iter().enumerate().map(|(index, family)| {
        let seed = 0x5a1_b000 + index as u64;
        generate_heap_ast_case(&mut Rng::new(seed), seed, family)
    }).collect::<Vec<_>>();
    cases.push(live_pool);
    for seed in 0x5a1_d000..0x5a1_d004 {
        cases.push(generate_heap_ast_case(&mut Rng::new(seed), seed, HeapAstFamily::Decimal));
    }
    for case in &cases {
        let (family, seed) = (case.family, case.seed);
        if !verify_valid_heap_ast_case(case, cfg, &telemetry, &bugs) {
            let reports = common::dump_bugs(&output.0, false);
            failures.push(format!("{family:?} {seed:#x}: {reports}\n{}", case.source));
        }
        // @sace-calls verify_heap_host_backends
        if let Err(error) = verify_heap_host_backends(case, cfg, &mut cache, &telemetry) {
            failures.push(format!("{family:?} {seed:#x}: {error}\n{}", case.source));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let total = cases.len() as u64;
    // Source emitters accept the Decimal programs and the `must`-only (no `Secret<T>`) ones;
    // heap and secret programs are rejected as unsupported and never counted.
    let emitted = cases.iter().filter(|case| case.family == HeapAstFamily::Decimal
        || (case.family == HeapAstFamily::ValidSecretMust && !case.source.contains("Secret<"))).count() as u64;
    assert_eq!(telemetry.diff_programs.load(Ordering::Relaxed), total);
    let count = |counter: &std::sync::atomic::AtomicU64| counter.load(Ordering::Relaxed);
    if cc_available() {
        assert_eq!(count(&telemetry.aot_binaries), total);
        assert_eq!(count(&telemetry.c_binaries), emitted);
    }
    if node_available() {
        let wasm = cases.iter().filter(|case| case.wasm_supported).count() as u64;
        assert_eq!(count(&telemetry.wasm_runs), wasm);
        // JS lowers every `sal_rt_dec_*` builtin, so each Decimal program runs.
        assert_eq!(count(&telemetry.js_runs), emitted);
    }
    if rustc_available() {
        assert_eq!(count(&telemetry.rust_binaries), emitted);
    }
    if swiftc_available() {
        assert_eq!(count(&telemetry.swift_binaries), emitted);
    }
    if kotlin_available() {
        assert_eq!(count(&telemetry.kotlin_binaries), emitted);
    }
}

#[test]
fn generated_checked_faults_trap_on_available_backends() {
    use sal_burnin::diff_exec::{cc_available, kotlin_available, node_available, rustc_available, swiftc_available};
    use sal_burnin::diff_faults::run_fault_parity_batch;

    // @sace-calls run_fault_parity_batch
    let summary = run_fault_parity_batch(0x5a1_fa11, 30).expect("fault parity");
    eprintln!("{summary:?}");
    assert_eq!(summary.cases, 30);
    // Two rounds of fifteen shapes: one array shape (interpreter, Rust, Swift, Kotlin
    // only) and seven `Int32` shapes (the only ones WGSL admits).
    assert_eq!(summary.backend_traps.get("interpreter"), Some(&30));
    assert_eq!(summary.backend_traps.get("jit"), Some(&28));
    for (backend, available, count) in [
        ("wasm", node_available(), 28),
        ("aot", cfg!(unix) && cc_available(), 28),
        ("c11", cc_available(), 28),
        ("js", node_available(), 28),
        ("rust", rustc_available(), 30),
        ("swift", swiftc_available(), 30),
        ("kotlin", kotlin_available(), 30),
        ("wgsl", wgsl_runner_available(), 14),
    ] {
        assert_eq!(summary.backend_traps.get(backend), available.then_some(&count), "{backend}");
    }
    // @sace-calls st_fault_execution_available
    if st_fault_execution_available() {
        assert_eq!(summary.backend_traps.get("st"), Some(&28));
        assert_eq!(summary.st_unobservable, 0);
    } else {
        assert_eq!(summary.backend_traps.get("st"), None);
        assert_eq!(summary.st_unobservable, 28);
    }
}
