//! Lock-free atomic burn-in counters, 1-second live terminal scoreboard, and JSON/JSONL telemetry.

use serde::Serialize;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(usize)]
pub enum TargetCounter {
    C = 0,
    Rust = 1,
    Js = 2,
    Wasm = 3,
    Swift = 4,
    Kotlin = 5,
    WgslNaga = 6,
    WgslExec = 7,
    St = 8,
    StExec = 9,
}

const TARGET_COUNT: usize = 10;

#[derive(Clone, Copy)]
pub enum TelemetrySink<'a> {
    Global,
    Direct(&'a Telemetry),
    None,
}

type TargetTotals = [u64; TARGET_COUNT];

static GLOBAL_TARGETS: [AtomicU64; TARGET_COUNT] = [
    AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0),
    AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0),
];

fn snapshot_global_targets() -> TargetTotals {
    std::array::from_fn(|i| GLOBAL_TARGETS[i].load(Ordering::Relaxed))
}

/// Record a real, verified target toolchain execution into the chosen `TelemetrySink`.
// @sace-calls target_slot
pub fn record_target_exec(kind: TargetCounter, count: u64, sink: TelemetrySink<'_>) {
    if count == 0 {
        return;
    }
    match sink {
        TelemetrySink::None => {}
        TelemetrySink::Global => {
            GLOBAL_TARGETS[kind as usize].fetch_add(count, Ordering::Relaxed);
        }
        TelemetrySink::Direct(t) => {
            t.target_slot(kind).fetch_add(count, Ordering::Relaxed);
        }
    }
}

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct CounterValues {
    pub diff_programs: u64,
    pub decimal_ops: u64,
    pub aot_binaries: u64,
    pub emit_checks: u64,
    pub c_binaries: u64,
    pub rust_binaries: u64,
    pub js_runs: u64,
    pub wasm_runs: u64,
    pub swift_binaries: u64,
    pub kotlin_binaries: u64,
    pub wgsl_naga_validated: u64,
    pub wgsl_executed: u64,
    pub st_validated: u64,
    pub st_executed: u64,
    pub hostile_inputs: u64,
    pub concurrency_ops: u64,
    pub sace_edits: u64,
    pub unique_bugs: u64,
}

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct SaceLatencyUs {
    pub p50: u64,
    pub p99: u64,
}

#[derive(Debug, Serialize)]
struct StatusFile<'a> {
    elapsed_secs: u64,
    remaining_secs: u64,
    duration_secs: u64,
    finished: bool,
    totals: CounterValues,
    #[serde(skip_serializing_if = "Option::is_none")]
    quality: Option<&'a crate::QualityTotals>,
    rates_per_sec: CounterValues,
    sace_latency_us: SaceLatencyUs,
}

#[derive(Debug, Serialize)]
struct EventRecord<'a> {
    elapsed_ms: u64,
    kind: &'a str,
    detail: &'a str,
}

pub struct Telemetry {
    started: Instant,
    duration_secs: u64,
    out_dir: PathBuf,
    include_global: bool,
    global_base: TargetTotals,
    pub diff_programs: AtomicU64,
    pub decimal_ops: AtomicU64,
    pub aot_binaries: AtomicU64,
    pub emit_checks: AtomicU64,
    pub c_binaries: AtomicU64,
    pub rust_binaries: AtomicU64,
    pub js_runs: AtomicU64,
    pub wasm_runs: AtomicU64,
    pub swift_binaries: AtomicU64,
    pub kotlin_binaries: AtomicU64,
    pub wgsl_naga_validated: AtomicU64,
    pub wgsl_executed: AtomicU64,
    pub st_validated: AtomicU64,
    pub st_executed: AtomicU64,
    pub hostile_inputs: AtomicU64,
    pub concurrency_ops: AtomicU64,
    pub sace_edits: AtomicU64,
    pub unique_bugs: AtomicU64,
    pub sace_p50_us: AtomicU64,
    pub sace_p99_us: AtomicU64,
    io_lock: Mutex<()>,
}

impl Telemetry {
    fn target_slot(&self, kind: TargetCounter) -> &AtomicU64 {
        match kind {
            TargetCounter::C => &self.c_binaries,
            TargetCounter::Rust => &self.rust_binaries,
            TargetCounter::Js => &self.js_runs,
            TargetCounter::Wasm => &self.wasm_runs,
            TargetCounter::Swift => &self.swift_binaries,
            TargetCounter::Kotlin => &self.kotlin_binaries,
            TargetCounter::WgslNaga => &self.wgsl_naga_validated,
            TargetCounter::WgslExec => &self.wgsl_executed,
            TargetCounter::St => &self.st_validated,
            TargetCounter::StExec => &self.st_executed,
        }
    }

    // @sace-calls snapshot_global_targets
    pub fn new(duration_secs: u64, out_dir: PathBuf) -> Result<Self, String> {
        fs::create_dir_all(&out_dir)
            .map_err(|e| format!("create output dir `{}`: {e}", out_dir.display()))?;
        Ok(Self {
            started: Instant::now(),
            duration_secs,
            out_dir,
            include_global: true,
            global_base: snapshot_global_targets(),
            diff_programs: AtomicU64::new(0),
            decimal_ops: AtomicU64::new(0),
            aot_binaries: AtomicU64::new(0),
            emit_checks: AtomicU64::new(0),
            c_binaries: AtomicU64::new(0),
            rust_binaries: AtomicU64::new(0),
            js_runs: AtomicU64::new(0),
            wasm_runs: AtomicU64::new(0),
            swift_binaries: AtomicU64::new(0),
            kotlin_binaries: AtomicU64::new(0),
            wgsl_naga_validated: AtomicU64::new(0),
            wgsl_executed: AtomicU64::new(0),
            st_validated: AtomicU64::new(0),
            st_executed: AtomicU64::new(0),
            hostile_inputs: AtomicU64::new(0),
            concurrency_ops: AtomicU64::new(0),
            sace_edits: AtomicU64::new(0),
            unique_bugs: AtomicU64::new(0),
            sace_p50_us: AtomicU64::new(0),
            sace_p99_us: AtomicU64::new(0),
            io_lock: Mutex::new(()),
        })
    }

    /// Create an isolated `Telemetry` instance that ignores process-wide counters (for unit tests).
    pub fn new_isolated(duration_secs: u64, out_dir: PathBuf) -> Result<Self, String> {
        let mut tel = Self::new(duration_secs, out_dir)?;
        tel.include_global = false;
        tel.global_base = [0; TARGET_COUNT];
        Ok(tel)
    }

    #[must_use]
    pub fn elapsed(&self) -> Duration {
        self.started.elapsed()
    }

    // @sace-calls snapshot_global_targets
    // @sace-calls target_slot
    #[must_use]
    pub fn snapshot(&self) -> CounterValues {
        let g = if self.include_global { snapshot_global_targets() } else { [0; TARGET_COUNT] };
        let b = self.global_base;
        let t = |kind: TargetCounter| {
            self.target_slot(kind).load(Ordering::Relaxed)
                + g[kind as usize].saturating_sub(b[kind as usize])
        };
        CounterValues {
            diff_programs: self.diff_programs.load(Ordering::Relaxed),
            decimal_ops: self.decimal_ops.load(Ordering::Relaxed),
            aot_binaries: self.aot_binaries.load(Ordering::Relaxed),
            emit_checks: self.emit_checks.load(Ordering::Relaxed),
            c_binaries: t(TargetCounter::C),
            rust_binaries: t(TargetCounter::Rust),
            js_runs: t(TargetCounter::Js),
            wasm_runs: t(TargetCounter::Wasm),
            swift_binaries: t(TargetCounter::Swift),
            kotlin_binaries: t(TargetCounter::Kotlin),
            wgsl_naga_validated: t(TargetCounter::WgslNaga),
            wgsl_executed: t(TargetCounter::WgslExec),
            st_validated: t(TargetCounter::St),
            st_executed: t(TargetCounter::StExec),
            hostile_inputs: self.hostile_inputs.load(Ordering::Relaxed),
            concurrency_ops: self.concurrency_ops.load(Ordering::Relaxed),
            sace_edits: self.sace_edits.load(Ordering::Relaxed),
            unique_bugs: self.unique_bugs.load(Ordering::Relaxed),
        }
    }

    pub fn update_sace_latency(&self, p50_us: u64, p99_us: u64) {
        self.sace_p50_us.store(p50_us, Ordering::Relaxed);
        self.sace_p99_us.store(p99_us, Ordering::Relaxed);
    }

    pub fn log_event(&self, kind: &str, detail: &str) {
        let _guard = self.io_lock.lock().unwrap_or_else(PoisonError::into_inner);
        self.append_event_locked(kind, detail);
    }

    pub fn alert_new_bug(&self, bug_idx: usize, pillar: &str, signature: &str, repro_path: &Path) {
        let detail = format!("bug#{bug_idx} [{pillar}] {signature} -> {}", repro_path.display());
        let _guard = self.io_lock.lock().unwrap_or_else(PoisonError::into_inner);
        eprintln!("[ALERT] {detail}");
        self.append_event_locked("bug", &detail);
    }

    fn append_event_locked(&self, kind: &str, detail: &str) {
        let elapsed_ms = u64::try_from(self.started.elapsed().as_millis()).unwrap_or(u64::MAX);
        let rec = EventRecord { elapsed_ms, kind, detail };
        if let Ok(line) = serde_json::to_string(&rec)
            && let Ok(mut file) = OpenOptions::new().create(true).append(true).open(self.out_dir.join("events.jsonl"))
        {
            let _ = writeln!(file, "{line}");
        }
    }

    fn write_status_locked(&self, status: &StatusFile<'_>) {
        if let Ok(json) = serde_json::to_string_pretty(status) {
            let tmp = self.out_dir.join("status.json.tmp");
            let dst = self.out_dir.join("status.json");
            if fs::write(&tmp, json.as_bytes()).is_ok() {
                let _ = fs::rename(&tmp, &dst);
            }
        }
    }

    pub fn emit_tick(&self, prev: CounterValues, dt_ms: u64, finished: bool) -> CounterValues {
        self.emit_status(prev, dt_ms, finished, None)
    }

    pub(crate) fn emit_quality_summary(&self, totals: &crate::QualityTotals) {
        let _ = self.emit_status(CounterValues::default(), 1, true, Some(totals));
    }

    fn emit_status(
        &self,
        prev: CounterValues,
        dt_ms: u64,
        finished: bool,
        quality: Option<&crate::QualityTotals>,
    ) -> CounterValues {
        let cur = self.snapshot();
        let elapsed_secs = self.started.elapsed().as_secs();
        let remaining_secs = self.duration_secs.saturating_sub(elapsed_secs);
        let rates = compute_rates(prev, cur, dt_ms.max(1));
        let lat = SaceLatencyUs {
            p50: self.sace_p50_us.load(Ordering::Relaxed),
            p99: self.sace_p99_us.load(Ordering::Relaxed),
        };
        let status = StatusFile {
            elapsed_secs, remaining_secs, duration_secs: self.duration_secs,
            finished, totals: cur, quality, rates_per_sec: rates, sace_latency_us: lat,
        };
        let line = format_scoreboard_line(elapsed_secs, remaining_secs, cur, rates, lat, finished);
        let _guard = self.io_lock.lock().unwrap_or_else(PoisonError::into_inner);
        println!("{line}");
        self.write_status_locked(&status);
        self.append_event_locked(if finished { "summary" } else { "tick" }, &line);
        cur
    }
}

fn rate_of(delta: u64, dt_ms: u64) -> u64 {
    delta.saturating_mul(1000) / dt_ms.max(1)
}

fn compute_rates(prev: CounterValues, cur: CounterValues, dt_ms: u64) -> CounterValues {
    let r = |now: u64, then: u64| rate_of(now.saturating_sub(then), dt_ms);
    CounterValues {
        diff_programs: r(cur.diff_programs, prev.diff_programs),
        decimal_ops: r(cur.decimal_ops, prev.decimal_ops),
        aot_binaries: r(cur.aot_binaries, prev.aot_binaries),
        emit_checks: r(cur.emit_checks, prev.emit_checks),
        c_binaries: r(cur.c_binaries, prev.c_binaries),
        rust_binaries: r(cur.rust_binaries, prev.rust_binaries),
        js_runs: r(cur.js_runs, prev.js_runs),
        wasm_runs: r(cur.wasm_runs, prev.wasm_runs),
        swift_binaries: r(cur.swift_binaries, prev.swift_binaries),
        kotlin_binaries: r(cur.kotlin_binaries, prev.kotlin_binaries),
        wgsl_naga_validated: r(cur.wgsl_naga_validated, prev.wgsl_naga_validated),
        wgsl_executed: r(cur.wgsl_executed, prev.wgsl_executed),
        st_validated: r(cur.st_validated, prev.st_validated),
        st_executed: r(cur.st_executed, prev.st_executed),
        hostile_inputs: r(cur.hostile_inputs, prev.hostile_inputs),
        concurrency_ops: r(cur.concurrency_ops, prev.concurrency_ops),
        sace_edits: r(cur.sace_edits, prev.sace_edits),
        unique_bugs: cur.unique_bugs.saturating_sub(prev.unique_bugs),
    }
}

fn fmt_mmss(secs: u64) -> String {
    format!("{:02}:{:02}", secs / 60, secs % 60)
}

fn format_scoreboard_line(
    elapsed_secs: u64,
    remaining_secs: u64,
    totals: CounterValues,
    rates: CounterValues,
    lat: SaceLatencyUs,
    finished: bool,
) -> String {
    let tag = if finished { "FINAL" } else { "LIVE " };
    format!(
        "[{tag} {} rem {}] diff={} ({}/s) dec={} ({}/s) aot={} ({}/s) emit={} ({}/s) targets[c={} rs={} js={} wasm={} swift={} kt={} wgsl={} wgsl_exec={} st={} st_exec={}] hostile={} ({}/s) conc={} ({}/s) sace={} ({}/s p50={}us p99={}us) bugs={}",
        fmt_mmss(elapsed_secs), fmt_mmss(remaining_secs),
        totals.diff_programs, rates.diff_programs, totals.decimal_ops, rates.decimal_ops,
        totals.aot_binaries, rates.aot_binaries, totals.emit_checks, rates.emit_checks,
        totals.c_binaries, totals.rust_binaries, totals.js_runs, totals.wasm_runs,
        totals.swift_binaries, totals.kotlin_binaries, totals.wgsl_naga_validated,
        totals.wgsl_executed, totals.st_validated, totals.st_executed,
        totals.hostile_inputs, rates.hostile_inputs, totals.concurrency_ops, rates.concurrency_ops,
        totals.sace_edits, rates.sace_edits, lat.p50, lat.p99, totals.unique_bugs,
    )
}

pub fn run_reporter(telemetry: Arc<Telemetry>, stop: Arc<AtomicBool>) {
    let mut prev = telemetry.snapshot();
    let mut last_tick = Instant::now();
    while !stop.load(Ordering::Acquire) {
        thread::sleep(Duration::from_millis(100));
        let dt_ms = u64::try_from(last_tick.elapsed().as_millis()).unwrap_or(1000);
        if dt_ms >= 1000 {
            prev = telemetry.emit_tick(prev, dt_ms, false);
            last_tick = Instant::now();
        }
    }
    let final_dt = u64::try_from(last_tick.elapsed().as_millis()).unwrap_or(1000);
    let _ = telemetry.emit_tick(prev, final_dt.max(1), true);
}
