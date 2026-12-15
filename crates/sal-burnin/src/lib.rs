#![forbid(unsafe_code)]
//! Monster Burn-In Suite library for SAL: multi-core differential, hostile, concurrency, and SACE stress.

pub mod bigdec;
pub mod cli;
pub mod concurrency;
pub mod diff;
pub mod diff_emit;
pub mod diff_exec;
pub mod diff_faults;
pub mod diff_modes;
pub mod diff_wave1;
pub mod gen_numeric;
pub mod gen_rich;
pub mod gen_wave1;
pub mod hostile;
pub mod rng;
pub mod sace_stress;
pub mod shrink;
pub mod telemetry;

use cli::{CliConfig, Mode, parse_args, usage};
use concurrency::{run_concurrency_step, run_concurrency_worker};
use diff::{DiffConfig, run_diff_step, run_diff_worker};
use diff_exec::AotRtCache;
use diff_modes::{run_aot_worker, run_emit_worker};
use hostile::{run_hostile_step, run_hostile_worker};
use rng::Rng;
use sace_stress::{SaceGraph, SaceWorkerState, build_sace_graph, run_sace_step, run_sace_worker};
use sal_codegen::runtime::sal_rt_live_allocations;
use shrink::BugRegistry;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, JoinHandle};
use std::time::Duration;
use telemetry::{Telemetry, run_reporter};

const HOSTILE_STACK_BYTES: usize = 16 * 1024 * 1024;

fn spawn_guarded<F>(
    name: String,
    stack_size: Option<usize>,
    bugs: Arc<BugRegistry>,
    seed: u64,
    f: F,
) -> Result<JoinHandle<()>, String>
where
    F: FnOnce() + Send + 'static,
{
    let mut builder = thread::Builder::new().name(name.clone());
    if let Some(sz) = stack_size {
        builder = builder.stack_size(sz);
    }
    let panic_name = name.clone();
    builder
        .spawn(move || {
            if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
                let msg = payload
                    .downcast_ref::<&str>()
                    .copied()
                    .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                    .unwrap_or("unknown worker panic");
                let _ = bugs.record_non_source_bug(
                    "panic",
                    &format!("worker_panic_{panic_name}"),
                    msg,
                    seed,
                    msg,
                );
            }
        })
        .map_err(|e| format!("spawn thread `{name}`: {e}"))
}

fn run_hybrid_worker(
    seed: u64,
    cfg_diff: DiffConfig,
    graph: Arc<SaceGraph>,
    telemetry: Arc<Telemetry>,
    bugs: Arc<BugRegistry>,
    stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    let mut rt_cache = AotRtCache::new();
    let mut sace_state = SaceWorkerState::from_graph(&graph);
    let mut iter = 0u64;
    while !stop.load(Ordering::Acquire) {
        run_diff_step(&mut rng, cfg_diff, &mut rt_cache, &telemetry, &bugs, iter);
        run_hostile_step(&mut rng, &telemetry, &bugs);
        run_concurrency_step(&mut rng, &telemetry, &bugs);
        run_sace_step(&mut rng, &graph, &mut sace_state, &telemetry, &bugs);
        iter = iter.wrapping_add(1);
    }
}

fn spawn_all_mode(
    cfg: &CliConfig,
    diff_cfg: DiffConfig,
    master_rng: &mut Rng,
    sace_graph: Option<Arc<SaceGraph>>,
    telemetry: &Arc<Telemetry>,
    bugs: &Arc<BugRegistry>,
    stop: &Arc<AtomicBool>,
) -> Result<Vec<JoinHandle<()>>, String> {
    let mut handles = Vec::with_capacity(cfg.threads);
    if cfg.threads < 4 {
        if let Some(g) = sace_graph {
            for i in 0..cfg.threads {
                let s = master_rng.fork(i as u64).next_u64();
                let (gr, t, b, st) = (Arc::clone(&g), Arc::clone(telemetry), Arc::clone(bugs), Arc::clone(stop));
                handles.push(spawn_guarded(
                    format!("hybrid-{i}"),
                    Some(HOSTILE_STACK_BYTES),
                    Arc::clone(bugs),
                    s,
                    move || run_hybrid_worker(s, diff_cfg, gr, t, b, st),
                )?);
            }
        }
        return Ok(handles);
    }

    let sace_n = (cfg.threads / 16).clamp(1, 4);
    let hostile_n = (cfg.threads / 4).max(1);
    let conc_n = (cfg.threads / 4).max(1);
    let diff_n = cfg.threads.saturating_sub(sace_n + hostile_n + conc_n).max(1);
    for i in 0..diff_n {
        let s = master_rng.fork(i as u64).next_u64();
        let (t, b, st) = (Arc::clone(telemetry), Arc::clone(bugs), Arc::clone(stop));
        handles.push(spawn_guarded(format!("diff-{i}"), None, Arc::clone(bugs), s, move || {
            run_diff_worker(s, diff_cfg, t, b, st);
        })?);
    }
    for i in 0..hostile_n {
        let s = master_rng.fork(10_000 + i as u64).next_u64();
        let (t, b, st) = (Arc::clone(telemetry), Arc::clone(bugs), Arc::clone(stop));
        handles.push(spawn_guarded(
            format!("hostile-{i}"),
            Some(HOSTILE_STACK_BYTES),
            Arc::clone(bugs),
            s,
            move || run_hostile_worker(s, t, b, st),
        )?);
    }
    for i in 0..conc_n {
        let s = master_rng.fork(20_000 + i as u64).next_u64();
        let (t, b, st) = (Arc::clone(telemetry), Arc::clone(bugs), Arc::clone(stop));
        handles.push(spawn_guarded(format!("conc-{i}"), None, Arc::clone(bugs), s, move || {
            run_concurrency_worker(s, t, b, st);
        })?);
    }
    if let Some(g) = sace_graph {
        for i in 0..sace_n {
            let s = master_rng.fork(30_000 + i as u64).next_u64();
            let (gr, t, b, st) = (Arc::clone(&g), Arc::clone(telemetry), Arc::clone(bugs), Arc::clone(stop));
            handles.push(spawn_guarded(format!("sace-{i}"), None, Arc::clone(bugs), s, move || {
                run_sace_worker(s, gr, t, b, st);
            })?);
        }
    }
    Ok(handles)
}

fn spawn_single_mode(
    cfg: &CliConfig,
    diff_cfg: DiffConfig,
    master_rng: &mut Rng,
    sace_graph: Option<Arc<SaceGraph>>,
    telemetry: &Arc<Telemetry>,
    bugs: &Arc<BugRegistry>,
    stop: &Arc<AtomicBool>,
) -> Result<Vec<JoinHandle<()>>, String> {
    let count = if cfg.mode == Mode::Sace { cfg.threads.min(8) } else { cfg.threads };
    let mut handles = Vec::with_capacity(count);
    for i in 0..count {
        let s = master_rng.fork(i as u64).next_u64();
        let (t, b, st) = (Arc::clone(telemetry), Arc::clone(bugs), Arc::clone(stop));
        let h = match cfg.mode {
            Mode::Diff => spawn_guarded(format!("diff-{i}"), None, Arc::clone(bugs), s, move || {
                run_diff_worker(s, diff_cfg, t, b, st);
            })?,
            Mode::Hostile => spawn_guarded(
                format!("hostile-{i}"),
                Some(HOSTILE_STACK_BYTES),
                Arc::clone(bugs),
                s,
                move || run_hostile_worker(s, t, b, st),
            )?,
            Mode::Concurrency => spawn_guarded(format!("conc-{i}"), None, Arc::clone(bugs), s, move || {
                run_concurrency_worker(s, t, b, st);
            })?,
            Mode::Sace => {
                let Some(gr) = sace_graph.as_ref().map(Arc::clone) else {
                    return Err("SACE graph missing".to_string());
                };
                spawn_guarded(format!("sace-{i}"), None, Arc::clone(bugs), s, move || {
                    run_sace_worker(s, gr, t, b, st);
                })?
            }
            Mode::Aot => spawn_guarded(format!("aot-{i}"), None, Arc::clone(bugs), s, move || {
                run_aot_worker(s, t, b, st);
            })?,
            Mode::Emit => spawn_guarded(format!("emit-{i}"), None, Arc::clone(bugs), s, move || {
                run_emit_worker(s, t, b, st);
            })?,
            Mode::All | Mode::Quality => continue,
        };
        handles.push(h);
    }
    Ok(handles)
}

fn run(cfg: &CliConfig) -> Result<ExitCode, String> {
    if cfg.mode == Mode::Quality {
        // @sace-calls run_quality
        return run_quality(cfg);
    }
    let telemetry = Arc::new(Telemetry::new(cfg.duration_secs, cfg.out_dir.clone())?);
    let bugs = Arc::new(BugRegistry::new(cfg.out_dir.clone(), Arc::clone(&telemetry)));
    telemetry.log_event(
        "start",
        &format!(
            "mode={:?} duration={}s threads={} seed=0x{:x} sace_symbols={} no_aot={}",
            cfg.mode, cfg.duration_secs, cfg.threads, cfg.seed, cfg.sace_symbols, cfg.no_aot
        ),
    );

    let sace_graph = if matches!(cfg.mode, Mode::All | Mode::Sace) {
        Some(Arc::new(build_sace_graph(cfg.sace_symbols)?))
    } else {
        None
    };
    let stop = Arc::new(AtomicBool::new(false));
    let rep_stop = Arc::new(AtomicBool::new(false));
    let (rep_t, rep_flag) = (Arc::clone(&telemetry), Arc::clone(&rep_stop));
    let reporter = thread::Builder::new()
        .name("telemetry-reporter".to_string())
        .spawn(move || run_reporter(rep_t, rep_flag))
        .map_err(|e| format!("spawn reporter: {e}"))?;

    let mut master_rng = Rng::new(cfg.seed);
    let diff_cfg = DiffConfig {
        run_aot: !cfg.no_aot,
        run_emit: true,
        check_global_leaks: cfg.threads == 1 && cfg.mode == Mode::Diff,
    };
    let workers = if cfg.mode == Mode::All {
        spawn_all_mode(cfg, diff_cfg, &mut master_rng, sace_graph, &telemetry, &bugs, &stop)?
    } else {
        spawn_single_mode(cfg, diff_cfg, &mut master_rng, sace_graph, &telemetry, &bugs, &stop)?
    };

    let target = Duration::from_secs(cfg.duration_secs);
    while telemetry.elapsed() < target {
        let left = target.saturating_sub(telemetry.elapsed());
        thread::sleep(left.min(Duration::from_millis(100)));
    }
    stop.store(true, Ordering::Release);

    for handle in workers {
        if handle.join().is_err() {
            let _ = bugs.record_non_source_bug(
                "panic",
                "worker_join_error",
                "worker thread terminated abnormally",
                cfg.seed,
                "",
            );
        }
    }

    let leaked = sal_rt_live_allocations();
    if leaked != 0 {
        let _ = bugs.record_non_source_bug(
            "runtime",
            "post_join_live_allocations_leak",
            &format!("sal_rt_live_allocations() == {leaked} after all workers joined"),
            cfg.seed,
            "",
        );
    }

    rep_stop.store(true, Ordering::Release);
    let _ = reporter.join();
    let total_bugs = bugs.bug_count();
    telemetry.log_event("done", &format!("unique_bugs={total_bugs}"));
    Ok(if total_bugs == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

/// Parse CLI arguments and run the SAL burn-in suite.
pub fn run_cli() -> ExitCode {
    // Internal entry point for a bounded compiler limits probe.
    if std::env::args_os().skip(1).eq([quality_suites::CLI_CASE_ARG]) {
        return match quality_suites::run_adversarial_compiler_case() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        };
    }
    let cfg = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("sal-burnin error: {msg}");
            return ExitCode::FAILURE;
        }
    };
    if cfg.show_help {
        print!("{}", usage());
        return ExitCode::SUCCESS;
    }
    match run(&cfg) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("sal-burnin fatal: {msg}");
            ExitCode::FAILURE
        }
    }
}

pub mod diff_ast;
pub mod gen_ast;
pub mod gen_ast_eval;
pub mod gen_wgsl_ast;
pub mod diff_heap_ast;
pub mod gen_heap_ast;
pub mod lean_oracle;
pub mod sal_interp;
pub mod metamorphic;
pub mod quality_suites;

#[derive(Debug, Default, serde::Serialize)]
pub(crate) struct QualityTotals {
    checked_cases: std::collections::BTreeMap<&'static str, usize>,
    fault_backend_traps: std::collections::BTreeMap<&'static str, usize>,
    st_unobservable: usize,
    skipped: Vec<&'static str>,
    failed: Vec<&'static str>,
}

// @sace-calls record_quality_result
// @sace-calls emit_quality_summary
// @sace-calls check_cli_compiler_limits
fn run_quality(cfg: &CliConfig) -> Result<ExitCode, String> {
    use quality_suites::{
        check_boundary_torture_matrix, check_cli_compiler_limits, check_compiler_determinism,
        check_live_hotswap_execution, check_roundtrip_idempotency,
    };

    let telemetry = Telemetry::new(0, cfg.out_dir.clone())?;
    telemetry.log_event("start", &format!("mode=quality seed={:#x}", cfg.seed));
    let mut totals = QualityTotals::default();

    if !diff_exec::wgsl_runner_available() {
        let reason = "WGSL execution requires a working sal-wgsl-runner";
        if std::env::var_os("SAL_WGSL_RUNNER_BIN").is_some() {
            record_quality_result(&telemetry, &mut totals, "wgsl_execution", Err(reason.into()));
        } else {
            record_quality_result(&telemetry, &mut totals, "wgsl_execution", Ok(0));
        }
    }

    type QualityCheck = fn(u64) -> Result<usize, String>;
    let checks: [(&str, QualityCheck); 7] = [
        ("metamorphic", |seed| metamorphic::run_metamorphic_batch(seed, 24)),
        ("lean_numeric", |seed| diff_ast::run_lean_numeric_parity_sample(seed, 24)),
        ("determinism", |seed| check_compiler_determinism(seed, 16)),
        ("roundtrip", |seed| check_roundtrip_idempotency(seed, 128)),
        ("boundary", |_| check_boundary_torture_matrix()),
        ("limits", |_| check_cli_compiler_limits()),
        ("hotswap", |_| check_live_hotswap_execution()),
    ];
    for (suite, check) in checks {
        record_quality_result(&telemetry, &mut totals, suite, check(cfg.seed));
    }

    let faults = diff_faults::run_fault_parity_batch(cfg.seed, 15).map(|summary| {
        for backend in [
            "interpreter", "jit", "wasm", "aot", "c11", "js", "rust", "swift", "kotlin", "st", "wgsl",
        ] {
            totals.fault_backend_traps.insert(backend, 0);
        }
        totals.fault_backend_traps.extend(summary.backend_traps);
        totals.st_unobservable = summary.st_unobservable;
        summary.cases
    });
    record_quality_result(&telemetry, &mut totals, "fault_parity", faults);
    telemetry.emit_quality_summary(&totals);
    Ok(if totals.failed.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn record_quality_result(
    telemetry: &Telemetry,
    totals: &mut QualityTotals,
    suite: &'static str,
    result: Result<usize, String>,
) {
    let (kind, detail) = match result {
        Ok(0) => {
            totals.skipped.push(suite);
            let reason = match suite {
                "lean_numeric" => "build sal-lean-oracle or set SAL_LEAN_ORACLE_BIN",
                "wgsl_execution" => "build sal-wgsl-runner or set SAL_WGSL_RUNNER_BIN",
                _ => "no cases verified",
            };
            ("quality_skip", format!("{suite} skipped: {reason}"))
        }
        Ok(count) => {
            totals.checked_cases.insert(suite, count);
            ("quality_pass", format!("{suite}: verified {count} cases"))
        }
        Err(error) => {
            totals.failed.push(suite);
            ("quality_fail", format!("{suite}: {error}"))
        }
    };
    eprintln!("[quality] {detail}");
    telemetry.log_event(kind, &detail);
}
