//! `sal test` law runner: every `law` is JIT-compiled into a property harness
//! ([`compile_law_harnesses_native`]) and checked by `sal-prop` (exhaustive on small domains,
//! otherwise boundary-biased random inputs), with shrunk counterexamples printed as SAL literals
//! and failing inputs persisted in `.sal-cache/regressions/` next to the source file.
//!
//! ```text
//! EXHAUSTED law invisibleIsWithheld (8 cases, complete domain)
//! PASS law   unionCommutes (1000 cases, 0 discarded)
//! FAIL law   broken (shrunk in 16 steps, seed 0x5c6f0a4b1e2d3c4f)
//!     a = 100
//!     failure: ensures clause 1 of 1 is false
//!     replay: sal test --filter broken --prop-seed 0x5c6f0a4b1e2d3c4f file.sal
//! ```

use sal_codegen::jit::{LawCallOutcome, LawHarnessModule, compile_law_harnesses_native};
use sal_codegen::mir::props::{LawHarness, LawHarnessEntry};
use sal_codegen::mir::TRAP_CONTRACT;
use sal_core::Module;
use sal_mir::trap::TrapCode;
use sal_prop::{CaseExecutor, Counterexample, ExecOutcome, LawReport, LawStatus, PropConfig, PropLaw, RegressionStore};
use std::path::Path;
use std::process::ExitCode;
use std::time::Instant;

/// `sal test` property-testing flags.
pub(crate) struct PropOptions {
    pub cases: u32,
    pub seed: Option<u64>,
    pub exhaustive_limit: u64,
    /// Persist and replay `.sal-cache/regressions/`.
    pub cache: bool,
}

impl Default for PropOptions {
    fn default() -> Self {
        Self { cases: 1000, seed: None, exhaustive_limit: 4096, cache: true }
    }
}

/// Law verdict counts.
#[derive(Debug, Default)]
pub(crate) struct LawTally {
    pub exhausted: usize,
    pub passed: usize,
    pub failed: usize,
    pub skipped: usize,
}

/// A law whose run cases pass less often than this percentage, because some exceeded the
/// per-case budget, is untestable: `sal test` counts it as a failure instead of skipping it.
const MIN_RUNAWAY_PASS_PERCENT: u64 = 5;

/// Runs laws through their JIT harnesses. It keeps no state: a case past the loop iteration
/// budget is [`ExecOutcome::BudgetExceeded`] and a native error [`ExecOutcome::HarnessError`],
/// so `sal-prop` does all the accounting and a replay after a runaway case still runs.
pub(crate) struct JitLawExecutor<'m> {
    module: &'m LawHarnessModule,
}

impl<'m> JitLawExecutor<'m> {
    pub(crate) const fn new(module: &'m LawHarnessModule) -> Self {
        Self { module }
    }
}

impl CaseExecutor for JitLawExecutor<'_> {
    // @sace-calls harness
    // @sace-calls run
    fn run_law(&mut self, law_name: &str, words: &[i64]) -> ExecOutcome {
        let outcome = match self.module.harness(law_name) {
            Some(h) => self.module.run(h, words).map_err(|e| e.to_string()),
            None => Err(format!("no harness for law `{law_name}`")),
        };
        match outcome {
            Ok(LawCallOutcome::BudgetExceeded) => ExecOutcome::BudgetExceeded,
            Ok(LawCallOutcome::Pass) => ExecOutcome::Pass,
            Ok(LawCallOutcome::Discard) => ExecOutcome::Discard,
            Ok(LawCallOutcome::EnsuresFalse(i)) => ExecOutcome::Fail { trap_code: Some(TRAP_CONTRACT), site_id: Some(i) },
            Ok(LawCallOutcome::Trapped(code)) => ExecOutcome::Fail { trap_code: Some(code), site_id: None },
            Err(e) => ExecOutcome::HarnessError(e),
        }
    }
}

// @sace-calls from_u8
// @sace-calls message
/// Human name of a `TRAP_*` code: its [`TrapCode::message`] (a contract trap in a law is a
/// callee's: a false `ensures` of the law itself is reported by clause).
fn prop_trap_name(code: u8) -> &'static str {
    match TrapCode::from_u8(code) {
        Some(TrapCode::Contract) => "contract violation in a callee",
        Some(trap) => trap.message(),
        None => "unknown trap",
    }
}

/// One-line description of a counterexample's failure.
fn prop_failure_text(cx: &Counterexample, harness: &LawHarness) -> String {
    match cx.outcome {
        ExecOutcome::Fail { trap_code: Some(TRAP_CONTRACT), site_id: Some(i) } => {
            format!("ensures clause {} of {} is false", u64::from(i) + 1, harness.ensures)
        }
        ExecOutcome::Fail { trap_code: Some(code), .. } => format!("trapped: {} (trap code {code})", prop_trap_name(code)),
        _ => "failed".to_string(),
    }
}

// @sace-calls path_for
/// The `replay:` hint of a failure: a stored regression replays from the cache (its seed did not
/// find it), a fresh failure from its seed (and the `--prop-cases` budget the stream depends on).
/// It names every input path, so a multi-file module replays as a whole.
fn prop_replay_hint(report: &LawReport, cx: &Counterexample, harness: &LawHarness, src: &LawSource<'_>, opts: &PropOptions) -> String {
    let name = &report.name;
    let inputs = src.inputs.join(" ").replace(['\r', '\n'], " ");
    let store = opts.cache.then(|| RegressionStore::for_source(Path::new(src.anchor)));
    if let (true, Some(store)) = (cx.from_regression, store) {
        let path = store.path_for(&PropLaw { name: &harness.law, params: &harness.params });
        return format!("sal test --filter {name} {inputs} (input stored in {}; pass --no-prop-cache to skip it)", path.display());
    }
    let cases = if opts.cases == PropOptions::default().cases { String::new() } else { format!("--prop-cases {} ", opts.cases) };
    format!("sal test --filter {name} {cases}--prop-seed 0x{:016x} {inputs}", report.seed)
}

/// Where the laws come from: the regression-cache anchor file and every input path.
pub(crate) struct LawSource<'a> {
    pub anchor: &'a str,
    pub inputs: &'a [String],
}

// @sace-calls prop_failure_text
// @sace-calls prop_replay_hint
// @sace-calls format_sal_literal
/// Prints one law verdict and counts it; `guided` holds the `requires`-guided `(cases, discarded)`.
// @sace-calls prop_print_runaway
fn prop_print_report(report: &LawReport, harness: &LawHarness, guided: Option<(u64, u64)>, src: &LawSource<'_>, opts: &PropOptions, tally: &mut LawTally) {
    let name = &report.name;
    match &report.status {
        LawStatus::Exhausted { cases, discarded } => {
            tally.exhausted += 1;
            let note = if *discarded == 0 { String::new() } else { format!(", {discarded} discarded") };
            crate::output::line!("EXHAUSTED law {name} ({cases} cases{note}, complete domain)");
        }
        LawStatus::Passed { cases, discarded } => {
            tally.passed += 1;
            let note = guided.map_or(String::new(), |(g, d)| format!("; {g} requires-guided cases, {d} discarded"));
            // A pass needs passing cases: when every plain case missed `requires`, the guided ones passed.
            let plain = if cases == discarded && guided.is_some() { "all discarded by `requires`".to_string() } else { format!("{discarded} discarded") };
            crate::output::line!("PASS law   {name} ({cases} cases, {plain}{note})");
        }
        LawStatus::GaveUp { cases, discarded } => {
            tally.failed += 1;
            let passed = cases.saturating_sub(*discarded);
            let verdict = if passed == 0 {
                "none passed".to_string()
            } else {
                let need = 100 - u64::from(sal_prop::PropConfig::default().max_discard_percent.min(100));
                format!("only {passed} passed; at least {need}% must satisfy `requires`")
            };
            crate::output::line!("FAIL law   {name}: too many discarded inputs ({discarded} of {cases} rejected by `requires`, {verdict})");
        }
        LawStatus::OverBudget { cases, passed, over_budget } => prop_print_runaway(name, (*cases, *passed, *over_budget), tally),
        LawStatus::HarnessError(e) => {
            tally.failed += 1;
            crate::output::line!("FAIL law   {name}: the law harness could not run: {e}");
        }
        LawStatus::Failed(cx) => {
            tally.failed += 1;
            let origin = if cx.from_regression { "replayed from .sal-cache regression, " } else { "" };
            crate::output::line!("FAIL law   {name} ({origin}shrunk in {} steps, seed 0x{:016x})", cx.shrink_steps, report.seed);
            for (param, value) in &cx.values {
                crate::output::line!("    {param} = {}", sal_prop::format_sal_literal(value));
            }
            crate::output::line!("    failure: {}", prop_failure_text(cx, harness));
            crate::output::line!("    replay: {}", prop_replay_hint(report, cx, harness, src, opts));
        }
    }
}

/// The verdict of an unrefuted law with runaway cases: skipped while enough of its run cases
/// passed, else untestable and counted as a failure (a law whose every case runs away must
/// never pass `sal test`).
fn prop_print_runaway(law: &str, (ran, passed, runaway): (u64, u64, u64), tally: &mut LawTally) {
    let counts = format!("case iteration budget exceeded on {runaway} of {ran} cases run, {passed} passed");
    if passed.saturating_mul(100) < ran.saturating_mul(MIN_RUNAWAY_PASS_PERCENT) {
        tally.failed += 1;
        crate::output::line!("SKIP law   {law}: {counts}: too few cases completed to test the law, counted as a failure");
    } else {
        tally.skipped += 1;
        crate::output::line!("SKIP law   {law}: {counts}");
    }
}

// @sace-calls compile_law_harnesses_native
// @sace-calls entries
// @sace-calls run_law
// @sace-calls prop_print_report
// @sace-calls for_source
// @sace-calls guided_verdict
/// Property-tests every `law` of `module` and prints one verdict per law plus a timing line.
pub(crate) fn run_module_laws(module: &Module, src: &LawSource<'_>, opts: &PropOptions) -> Result<LawTally, ExitCode> {
    let start = Instant::now();
    let harnesses = compile_law_harnesses_native(module).map_err(|e| {
        eprintln!("native codegen error: {e}");
        ExitCode::FAILURE
    })?;
    let config = PropConfig {
        cases: opts.cases,
        seed: opts.seed,
        exhaustive_limit: opts.exhaustive_limit,
        regressions: opts.cache.then(|| RegressionStore::for_source(Path::new(src.anchor))),
        ..PropConfig::default()
    };
    let mut exec = JitLawExecutor::new(&harnesses);
    let mut tally = LawTally::default();
    for entry in harnesses.entries() {
        let harness = match entry {
            LawHarnessEntry::Ready(h) => h,
            LawHarnessEntry::Unsupported { law, reason } => {
                tally.skipped += 1;
                crate::output::line!("SKIP law   {law}: {reason}");
                continue;
            }
        };
        let report = sal_prop::run_law(&mut exec, &PropLaw { name: &harness.law, params: &harness.params }, &config);
        let (report, guided) = crate::test_guided::guided_verdict(&mut exec, &harnesses, harness, report, &config);
        if let LawStatus::HarnessError(err) = &report.status {
            eprintln!("native error while testing law `{}`: {err}", harness.law);
            return Err(ExitCode::FAILURE);
        }
        prop_print_report(&report, harness, guided, src, opts, &mut tally);
    }
    let us = start.elapsed().as_micros();
    crate::output::line!(
        "laws: {} exhausted, {} passed, {} failed, {} skipped in {}.{} ms (compile {} ms)",
        tally.exhausted,
        tally.passed,
        tally.failed,
        tally.skipped,
        us / 1000,
        (us % 1000) / 100,
        harnesses.compile_micros() / 1000
    );
    Ok(tally)
}
