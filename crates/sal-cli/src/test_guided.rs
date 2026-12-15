//! `requires`-guided law cases for `sal test`.
//!
//! Plain random generation rarely satisfies a narrow precondition such as
//! `requires x >= 2 and x <= 9` on an `Int64`. Almost every case is then discarded, and a false
//! `ensures` can pass on a handful of samples. After the plain [`sal_prop::run_law`] stream,
//! every law with simple `requires` bounds on a top-level integer parameter
//! ([`LawHarnessModule::requires_bounds`]) also gets `cases` inputs drawn inside those bounds.
//! The stream is seeded from the law's seed, so `--prop-seed` replays it.
//!
//! The guided stream runs through [`sal_prop::run_extra_cases`], so it shares the plain run's
//! accounting: one discard threshold ([`sal_prop::gave_up`] over the combined counts, printed as
//! `FAIL ... too many discarded inputs`), one per-case budget cap, and nothing is re-run on a
//! domain that was already enumerated.

use sal_codegen::jit::LawHarnessModule;
use sal_codegen::mir::props::LawHarness;
use sal_prop::{CaseExecutor, GenMode, LawReport, PropConfig, PropLaw, PropShape, PropValue, SplitMix64};

/// Separates the guided stream from the plain stream of the same seed.
const GUIDED_SALT: u64 = 0x6775_6964_6564_5f31;

/// A bounded top-level integer parameter: its index, inclusive range and excluded values.
struct GuidedParam {
    index: usize,
    lo: i128,
    hi: i128,
    excluded: Vec<i128>,
}

// @sace-calls requires_bounds
/// The guided parameters of `harness` (integers of at most 64 bits with a non-empty range).
fn guided_params(module: &LawHarnessModule, harness: &LawHarness) -> Vec<GuidedParam> {
    let bounds = module.requires_bounds(&harness.law);
    let param = |(index, (name, shape)): (usize, &(String, PropShape))| {
        let PropShape::Int(w) = shape else { return None };
        let (_, b) = bounds.iter().find(|(n, _)| n == name)?;
        let lo = b.lo.map_or(w.min_val(), |lo| lo.max(w.min_val()));
        let hi = b.hi.map_or(w.max_val(), |hi| hi.min(w.max_val()));
        (w.bit_width() <= 64 && lo <= hi).then(|| GuidedParam { index, lo, hi, excluded: b.excluded.clone() })
    };
    harness.params.iter().enumerate().filter_map(param).collect()
}

/// One in-range value: the range ends and middle first, then values near either end or
/// uniform over the range, stepping past excluded values.
fn guided_pick(p: &GuidedParam, case: u32, rng: &mut SplitMix64) -> i128 {
    let width = u128::try_from(p.hi - p.lo).unwrap_or(0);
    let offset = |k: u128| i128::try_from(k % width.saturating_add(1)).unwrap_or(0);
    let mut v = match case {
        0 => p.lo,
        1 => p.hi,
        2 => p.lo + (p.hi - p.lo) / 2,
        _ => match rng.below(4) {
            0 => p.lo + offset(u128::from(rng.below(16))),
            1 => p.hi - offset(u128::from(rng.below(16))),
            _ => p.lo + offset(u128::from(rng.next_u64())),
        },
    };
    for _ in 0..=p.excluded.len() {
        if !p.excluded.contains(&v) {
            break;
        }
        v = if v < p.hi { v + 1 } else { p.lo };
    }
    v
}

// @sace-calls guided_pick
// @sace-calls random_tape
/// The `cases` guided inputs of `shapes` seeded by `seed`: random values with every bounded
/// parameter of `params` drawn inside its range.
fn guided_cases<'a>(shapes: &'a [PropShape], params: &'a [GuidedParam], seed: u64, cases: u32) -> impl Iterator<Item = Vec<PropValue>> + 'a {
    let mut rng = SplitMix64::new(seed ^ GUIDED_SALT);
    (0..cases).map(move |case| {
        let mut values = sal_prop::generate::random_tape(shapes, &mut rng, GenMode::Mixed).1;
        for p in params {
            if let Some(PropValue::Int(v, _)) = values.get_mut(p.index) {
                *v = guided_pick(p, case, &mut rng);
            }
        }
        values
    })
}

// @sace-calls guided_params
// @sace-calls guided_cases
// @sace-calls run_extra_cases
/// Adds the guided stream to the plain `report` of `harness` (see [`sal_prop::run_extra_cases`]):
/// the report (a guided failure, or the verdict of the combined counts) and the guided
/// `(cases, discarded)` counts (`None` when no parameter is bounded or nothing was run).
pub(crate) fn guided_verdict(
    exec: &mut dyn CaseExecutor,
    module: &LawHarnessModule,
    harness: &LawHarness,
    report: LawReport,
    config: &PropConfig,
) -> (LawReport, Option<(u64, u64)>) {
    let params = guided_params(module, harness);
    if params.is_empty() {
        return (report, None);
    }
    let law = PropLaw { name: &harness.law, params: &harness.params };
    let shapes = law.shapes();
    let seed = report.seed;
    sal_prop::run_extra_cases(exec, &law, report, guided_cases(&shapes, &params, seed, config.cases), config)
}
