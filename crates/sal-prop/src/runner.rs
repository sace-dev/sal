//! Running laws: regression replay, exhaustive or boundary-biased random cases, shrinking,
//! discard and budget accounting, and the time-boxed pre-filter for `sal prove`.

use crate::generate::{
    GenMode, decode_tape, default_seed, domain_size, key_boundary_case, key_boundary_count, nth_values, random_tape, values_to_tape,
};
use crate::regressions::RegressionStore;
use crate::rng::{ChoiceTape, SplitMix64};
use crate::shrink::{DEFAULT_MAX_SHRINK_PROBES, shrink_failure};
use crate::value::{PropValue, encode_words};
use crate::{CaseExecutor, ExecOutcome, PropLaw};
use std::time::{Duration, Instant};

/// Default [`PropConfig::max_budget_exceeded`]: each such case costs the whole per-case budget.
pub const DEFAULT_MAX_BUDGET_EXCEEDED: u64 = 64;

/// Property-test settings.
#[derive(Debug, Clone)]
pub struct PropConfig {
    /// Random cases per law (when the domain is not enumerated).
    pub cases: u32,
    /// Seed for every law; `None` derives one per law ([`default_seed`]).
    pub seed: Option<u64>,
    /// Domains with at most this many values are enumerated exhaustively.
    pub exhaustive_limit: u64,
    /// A law gives up ([`gave_up`]) when none of its cases passed or more than this percentage
    /// of them were discarded by `requires`.
    pub max_discard_percent: u32,
    pub max_shrink_probes: u32,
    /// Cases a law may run past the executor's per-case budget ([`ExecOutcome::BudgetExceeded`])
    /// before its remaining cases are left unrun.
    pub max_budget_exceeded: u64,
    /// Where failing tapes are persisted and replayed first.
    pub regressions: Option<RegressionStore>,
}

impl Default for PropConfig {
    fn default() -> Self {
        Self {
            cases: 1000,
            seed: None,
            exhaustive_limit: 4096,
            max_discard_percent: 95,
            max_shrink_probes: DEFAULT_MAX_SHRINK_PROBES,
            max_budget_exceeded: DEFAULT_MAX_BUDGET_EXCEEDED,
            regressions: None,
        }
    }
}

/// A shrunk failing input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counterexample {
    /// `(parameter name, shrunk value)` in parameter order.
    pub values: Vec<(String, PropValue)>,
    /// The failure every shrink step preserved.
    pub outcome: ExecOutcome,
    pub shrink_steps: u32,
    pub shrink_probes: u32,
    /// Canonical tape of the shrunk values (what the regression store keeps).
    pub tape: ChoiceTape,
    /// Index of the failing case before shrinking (`0` for a regression replay).
    pub case_index: u64,
    /// The failure came from a stored regression tape.
    pub from_regression: bool,
}

/// Verdict for one law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LawStatus {
    /// Every value of the (small) domain was checked.
    Exhausted { cases: u64, discarded: u64 },
    /// `cases` random / boundary inputs were checked.
    Passed { cases: u64, discarded: u64 },
    Failed(Box<Counterexample>),
    /// Too many inputs were discarded by `requires` to say anything ([`gave_up`]).
    GaveUp { cases: u64, discarded: u64 },
    /// Nothing failed, but `over_budget` of the `cases` run exceeded the per-case budget
    /// (`passed` passed): the law is not tested by them.
    OverBudget { cases: u64, passed: u64, over_budget: u64 },
    /// The executor could not run the law.
    HarnessError(String),
}

/// Result of running one law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawReport {
    pub name: String,
    /// The seed the random stream used (replay with the same seed).
    pub seed: u64,
    pub status: LawStatus,
    pub elapsed: Duration,
    /// The whole domain was enumerated: no further case can add anything.
    pub exhaustive: bool,
}

/// Case counts of one batch of cases.
#[derive(Debug, Clone, Copy, Default)]
struct Tally {
    passed: u64,
    discarded: u64,
    over_budget: u64,
}

impl Tally {
    const fn cases(self) -> u64 {
        self.passed + self.discarded + self.over_budget
    }
}

/// Counts of one batch of cases, and what stopped it.
struct CaseRun {
    tally: Tally,
    failure: Option<(Vec<PropValue>, ExecOutcome, u64)>,
    error: Option<String>,
}

/// `true` when a law's cases say nothing: none passed, or more than `max_percent` of them were
/// discarded by `requires` (the one threshold `sal test` and the guided stream share).
#[must_use]
pub fn gave_up(passed: u64, discarded: u64, max_percent: u32) -> bool {
    let total = passed.saturating_add(discarded);
    total > 0 && (passed == 0 || discarded.saturating_mul(100) > total.saturating_mul(u64::from(max_percent)))
}

// @sace-calls encode_words
// @sace-calls run_law
/// Runs cases until the first failure or harness error, the end of `cases`, `deadline`, or
/// `max_over_budget` cases past the per-case budget.
fn prop_run_cases(
    exec: &mut dyn CaseExecutor,
    law: &PropLaw<'_>,
    cases: impl Iterator<Item = Vec<PropValue>>,
    deadline: Option<Instant>,
    max_over_budget: u64,
) -> CaseRun {
    let shapes = law.shapes();
    let mut run = CaseRun { tally: Tally::default(), failure: None, error: None };
    for (index, values) in (0u64..).zip(cases) {
        if deadline.is_some_and(|d| Instant::now() >= d) || run.tally.over_budget >= max_over_budget {
            break;
        }
        match exec.run_law(law.name, &encode_words(&shapes, &values)) {
            ExecOutcome::Pass => run.tally.passed += 1,
            ExecOutcome::Discard => run.tally.discarded += 1,
            ExecOutcome::BudgetExceeded => run.tally.over_budget += 1,
            ExecOutcome::HarnessError(e) => {
                run.error = Some(e);
                break;
            }
            fail @ ExecOutcome::Fail { .. } => {
                run.failure = Some((values, fail, index));
                break;
            }
        }
    }
    run
}

// @sace-calls random_tape
// @sace-calls key_boundary_count
// @sace-calls key_boundary_case
/// The case stream of `seed` (exactly `cases` inputs): one all-zero case, the deterministic
/// key-boundary cases (`MIN`, `MAX`, `1`, `-1` per leaf; at most half the budget), ~10%
/// random boundary combinations, then mixed boundary / small / uniform draws.
fn prop_random_cases(shapes: &[crate::PropShape], seed: u64, cases: u32) -> impl Iterator<Item = Vec<PropValue>> + '_ {
    let mut rng = SplitMix64::new(seed);
    let keys = u32::try_from(key_boundary_count(shapes)).unwrap_or(u32::MAX).min(cases / 2);
    let boundary = keys.saturating_add((cases / 10).max(1));
    (0..cases).map(move |i| match i {
        0 => decode_tape(shapes, &ChoiceTape::new()),
        i if i <= keys => key_boundary_case(shapes, usize::try_from(i - 1).unwrap_or(0)),
        i if i <= boundary => random_tape(shapes, &mut rng, GenMode::Boundary).1,
        _ => random_tape(shapes, &mut rng, GenMode::Mixed).1,
    })
}

// @sace-calls shrink_failure
// @sace-calls values_to_tape
/// Shrinks a failure into a [`Counterexample`].
fn prop_counterexample(
    exec: &mut dyn CaseExecutor,
    law: &PropLaw<'_>,
    (values, outcome, case_index): (Vec<PropValue>, ExecOutcome, u64),
    max_probes: u32,
    from_regression: bool,
) -> Counterexample {
    let shrunk = shrink_failure(exec, law, values, outcome.clone(), max_probes);
    let tape = values_to_tape(&law.shapes(), &shrunk.values);
    let values = law.params.iter().map(|(n, _)| n.clone()).zip(shrunk.values).collect();
    Counterexample {
        values,
        outcome,
        shrink_steps: shrunk.steps,
        shrink_probes: shrunk.probes,
        tape,
        case_index,
        from_regression,
    }
}

// @sace-calls prop_counterexample
// @sace-calls save
/// The status a finished batch implies on its own: its harness error, or its (shrunk, and
/// with a regression store persisted) failure.
fn prop_stop_status(exec: &mut dyn CaseExecutor, law: &PropLaw<'_>, run: CaseRun, config: &PropConfig) -> Result<Tally, LawStatus> {
    if let Some(e) = run.error {
        return Err(LawStatus::HarnessError(e));
    }
    let Some(failure) = run.failure else { return Ok(run.tally) };
    let cx = prop_counterexample(exec, law, failure, config.max_shrink_probes, false);
    if let Some(store) = &config.regressions {
        let _ = store.save(law, &cx.tape);
    }
    Err(LawStatus::Failed(Box::new(cx)))
}

// @sace-calls gave_up
// @sace-calls cases
/// The verdict of unrefuted counts (`passed_as`: the counts a pass reports). An enumerated
/// domain checked every input `requires` admits, so it gives up only when none passed.
fn prop_status(t: Tally, exhaustive: bool, passed_as: Tally, max_percent: u32) -> LawStatus {
    if t.over_budget > 0 {
        LawStatus::OverBudget { cases: t.cases(), passed: t.passed, over_budget: t.over_budget }
    } else if gave_up(t.passed, t.discarded, if exhaustive { 100 } else { max_percent }) {
        LawStatus::GaveUp { cases: t.cases(), discarded: t.discarded }
    } else if exhaustive {
        LawStatus::Exhausted { cases: t.cases(), discarded: t.discarded }
    } else {
        LawStatus::Passed { cases: passed_as.cases(), discarded: passed_as.discarded }
    }
}

// @sace-calls default_seed
// @sace-calls prop_run_cases
// @sace-calls prop_random_cases
// @sace-calls prop_counterexample
// @sace-calls prop_stop_status
// @sace-calls prop_status
// @sace-calls load
// @sace-calls domain_size
// @sace-calls nth_values
/// Property-tests one law: stored regressions first, then the whole domain when it has at most
/// `exhaustive_limit` values, else `cases` boundary-biased random inputs. A failure is shrunk
/// and (with a regression store) persisted.
pub fn run_law(exec: &mut dyn CaseExecutor, law: &PropLaw<'_>, config: &PropConfig) -> LawReport {
    let start = Instant::now();
    let seed = config.seed.unwrap_or_else(|| default_seed(law));
    let shapes = law.shapes();
    let size = domain_size(&shapes).filter(|n| *n <= config.exhaustive_limit);
    let exhaustive = size.is_some();
    let finish = |status: LawStatus| LawReport { name: law.name.to_string(), seed, status, elapsed: start.elapsed(), exhaustive };
    let stored = config.regressions.as_ref().map(|s| s.load(law)).unwrap_or_default();
    let replay = prop_run_cases(exec, law, stored.iter().map(|t| decode_tape(&shapes, t)), None, u64::MAX);
    if let Some(e) = replay.error {
        return finish(LawStatus::HarnessError(e));
    }
    if let Some(failure) = replay.failure {
        let cx = prop_counterexample(exec, law, (failure.0, failure.1, 0), config.max_shrink_probes, true);
        return finish(LawStatus::Failed(Box::new(cx)));
    }
    let run = match size {
        Some(size) => prop_run_cases(exec, law, (0..size).map(|i| nth_values(&shapes, i)), None, config.max_budget_exceeded),
        None => prop_run_cases(exec, law, prop_random_cases(&shapes, seed, config.cases), None, config.max_budget_exceeded),
    };
    finish(match prop_stop_status(exec, law, run, config) {
        Ok(t) => prop_status(t, exhaustive, t, config.max_discard_percent),
        Err(status) => status,
    })
}

// @sace-calls prop_run_cases
// @sace-calls prop_stop_status
// @sace-calls prop_status
// @sace-calls cases
/// Extends `report` (a [`run_law`] verdict) with caller-drawn `extra` cases, e.g. inputs inside
/// the law's `requires` bounds, under the same accounting: the first failure is shrunk and
/// persisted, the budget cap counts both streams, and [`gave_up`] judges the combined counts.
/// A pass keeps reporting the plain stream's counts; the extra `(cases, discarded)` are
/// returned. A law that already failed or errored, or whose whole domain was enumerated, is
/// returned unchanged with `None` (nothing is run again).
pub fn run_extra_cases(
    exec: &mut dyn CaseExecutor,
    law: &PropLaw<'_>,
    mut report: LawReport,
    extra: impl Iterator<Item = Vec<PropValue>>,
    config: &PropConfig,
) -> (LawReport, Option<(u64, u64)>) {
    let prior = match report.status {
        LawStatus::Passed { cases, discarded } | LawStatus::GaveUp { cases, discarded } => Tally { passed: cases.saturating_sub(discarded), discarded, over_budget: 0 },
        LawStatus::OverBudget { cases, passed, over_budget } => Tally { passed, discarded: cases.saturating_sub(passed + over_budget), over_budget },
        _ => return (report, None),
    };
    if report.exhaustive {
        return (report, None);
    }
    let run = prop_run_cases(exec, law, extra, None, config.max_budget_exceeded.saturating_sub(prior.over_budget));
    let counts = (run.tally.cases(), run.tally.discarded);
    report.status = match prop_stop_status(exec, law, run, config) {
        Ok(t) => {
            let total = Tally { passed: prior.passed + t.passed, discarded: prior.discarded + t.discarded, over_budget: prior.over_budget + t.over_budget };
            prop_status(total, false, prior, config.max_discard_percent)
        }
        Err(status) => status,
    };
    (report, Some(counts))
}

// @sace-calls run_law
/// Property-tests every law in order.
pub fn run_laws(exec: &mut dyn CaseExecutor, laws: &[PropLaw<'_>], config: &PropConfig) -> Vec<LawReport> {
    laws.iter().map(|law| run_law(exec, law, config)).collect()
}

/// Result of [`run_prefilter`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrefilterOutcome {
    /// A shrunk counterexample: the law is false, no proof attempt is needed.
    Counterexample(Box<Counterexample>),
    /// No counterexample within the budget; `exhausted` when every value of the domain ran to
    /// completion.
    NoCounterexample { cases: u64, discarded: u64, exhausted: bool },
    /// The executor could not run the law: nothing was learned.
    HarnessError(String),
}

// @sace-calls default_seed
// @sace-calls prop_run_cases
// @sace-calls prop_random_cases
// @sace-calls prop_counterexample
// @sace-calls domain_size
// @sace-calls nth_values
// @sace-calls cases
/// Fast fail-first pre-check before a proof attempt: at most `max_cases` inputs (exhaustive
/// when the domain fits) within the `budget` wall-clock time (e.g. 256 cases / 5 ms), with the
/// law's default seed. Shrinking a found failure is not time-boxed (it is bounded by probes).
pub fn run_prefilter(exec: &mut dyn CaseExecutor, law: &PropLaw<'_>, max_cases: u32, budget: Duration) -> PrefilterOutcome {
    let deadline = Instant::now().checked_add(budget);
    let shapes = law.shapes();
    let size = domain_size(&shapes).filter(|n| *n <= u64::from(max_cases));
    let run = match size {
        Some(size) => prop_run_cases(exec, law, (0..size).map(|i| nth_values(&shapes, i)), deadline, DEFAULT_MAX_BUDGET_EXCEEDED),
        None => prop_run_cases(exec, law, prop_random_cases(&shapes, default_seed(law), max_cases), deadline, DEFAULT_MAX_BUDGET_EXCEEDED),
    };
    if let Some(e) = run.error {
        return PrefilterOutcome::HarnessError(e);
    }
    if let Some(failure) = run.failure {
        let cx = prop_counterexample(exec, law, failure, DEFAULT_MAX_SHRINK_PROBES, false);
        return PrefilterOutcome::Counterexample(Box::new(cx));
    }
    let t = run.tally;
    PrefilterOutcome::NoCounterexample { cases: t.cases(), discarded: t.discarded, exhausted: t.over_budget == 0 && size == Some(t.cases()) }
}
