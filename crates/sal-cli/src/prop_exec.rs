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
use sal_codegen::mir::{TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST, TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use sal_core::Module;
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

/// Runs laws through their JIT harnesses (the first native error is kept and reported).
pub(crate) struct JitLawExecutor<'m> {
    module: &'m LawHarnessModule,
    over_budget: Option<String>,
    error: Option<String>,
}

impl<'m> JitLawExecutor<'m> {
    pub(crate) const fn new(module: &'m LawHarnessModule) -> Self {
        Self { module, over_budget: None, error: None }
    }
}

impl CaseExecutor for JitLawExecutor<'_> {
    // @sace-calls harness
    // @sace-calls run
    fn run_law(&mut self, law_name: &str, words: &[i64]) -> ExecOutcome {
        if self.over_budget.as_deref() == Some(law_name) {
            return ExecOutcome::Discard;
        }
        let outcome = match self.module.harness(law_name) {
            Some(h) => self.module.run(h, words).map_err(|e| e.to_string()),
            None => Err(format!("no harness for law `{law_name}`")),
        };
        match outcome {
            Ok(LawCallOutcome::BudgetExceeded) => {
                self.over_budget = Some(law_name.to_owned());
                ExecOutcome::Discard
            }
            Ok(LawCallOutcome::Pass) => ExecOutcome::Pass,
            Ok(LawCallOutcome::Discard) => ExecOutcome::Discard,
            Ok(LawCallOutcome::EnsuresFalse(i)) => ExecOutcome::Fail { trap_code: Some(TRAP_CONTRACT), site_id: Some(i) },
            Ok(LawCallOutcome::Trapped(code)) => ExecOutcome::Fail { trap_code: Some(code), site_id: None },
            Err(e) => {
                self.error.get_or_insert(e);
                ExecOutcome::Fail { trap_code: None, site_id: None }
            }
        }
    }
}

/// Human name of a `TRAP_*` code.
fn prop_trap_name(code: u8) -> &'static str {
    match code {
        TRAP_OVERFLOW => "integer overflow",
        TRAP_DIV_ZERO => "division by zero",
        TRAP_CAST => "cast out of range",
        TRAP_CONTRACT => "contract violation in a callee",
        TRAP_BOUNDS => "index out of bounds",
        TRAP_ASSERT => "assertion failed",
        _ => "unknown trap",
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
fn prop_replay_hint(report: &LawReport, cx: &Counterexample, harness: &LawHarness, input: &str, opts: &PropOptions) -> String {
    let name = &report.name;
    let store = opts.cache.then(|| RegressionStore::for_source(Path::new(input)));
    if let (true, Some(store)) = (cx.from_regression, store) {
        let path = store.path_for(&PropLaw { name: &harness.law, params: &harness.params });
        return format!("sal test --filter {name} {input} (input stored in {}; pass --no-prop-cache to skip it)", path.display());
    }
    let cases = if opts.cases == PropOptions::default().cases { String::new() } else { format!("--prop-cases {} ", opts.cases) };
    format!("sal test --filter {name} {cases}--prop-seed 0x{:016x} {input}", report.seed)
}

// @sace-calls prop_failure_text
// @sace-calls prop_replay_hint
// @sace-calls format_sal_literal
/// Prints one law verdict and counts it.
fn prop_print_report(report: &LawReport, harness: &LawHarness, input: &str, opts: &PropOptions, tally: &mut LawTally) {
    let name = &report.name;
    match &report.status {
        LawStatus::Exhausted { cases, discarded } => {
            tally.exhausted += 1;
            let note = if *discarded == 0 { String::new() } else { format!(", {discarded} discarded") };
            crate::output::line!("EXHAUSTED law {name} ({cases} cases{note}, complete domain)");
        }
        LawStatus::Passed { cases, discarded } => {
            tally.passed += 1;
            crate::output::line!("PASS law   {name} ({cases} cases, {discarded} discarded)");
        }
        LawStatus::GaveUp { cases, discarded } => {
            tally.failed += 1;
            crate::output::line!("FAIL law   {name}: too many discarded inputs ({discarded} of {cases} rejected by `requires`, none passed)");
        }
        LawStatus::Failed(cx) => {
            tally.failed += 1;
            let origin = if cx.from_regression { "replayed from .sal-cache regression, " } else { "" };
            crate::output::line!("FAIL law   {name} ({origin}shrunk in {} steps, seed 0x{:016x})", cx.shrink_steps, report.seed);
            for (param, value) in &cx.values {
                crate::output::line!("    {param} = {}", sal_prop::format_sal_literal(value));
            }
            crate::output::line!("    failure: {}", prop_failure_text(cx, harness));
            crate::output::line!("    replay: {}", prop_replay_hint(report, cx, harness, input, opts));
        }
    }
}

// @sace-calls compile_law_harnesses_native
// @sace-calls entries
// @sace-calls run_law
// @sace-calls prop_print_report
// @sace-calls for_source
/// Property-tests every `law` of `module` and prints one verdict per law plus a timing line.
pub(crate) fn run_module_laws(module: &Module, input: &str, opts: &PropOptions) -> Result<LawTally, ExitCode> {
    let start = Instant::now();
    let harnesses = compile_law_harnesses_native(module).map_err(|e| {
        eprintln!("native codegen error: {e}");
        ExitCode::FAILURE
    })?;
    let config = PropConfig {
        cases: opts.cases,
        seed: opts.seed,
        exhaustive_limit: opts.exhaustive_limit,
        regressions: opts.cache.then(|| RegressionStore::for_source(Path::new(input))),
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
        if let Some(err) = exec.error.take() {
            eprintln!("native error while testing law `{}`: {err}", harness.law);
            return Err(ExitCode::FAILURE);
        }
        if exec.over_budget.take().is_some() && !matches!(report.status, LawStatus::Failed(_)) {
            tally.skipped += 1;
            crate::output::line!("SKIP law   {}: case iteration budget exceeded", harness.law);
            continue;
        }
        prop_print_report(&report, harness, input, opts, &mut tally);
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
