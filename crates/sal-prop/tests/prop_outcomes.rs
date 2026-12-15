//! SSOT wave 1D: every case outcome is accounted for in `sal-prop` itself. A case past the
//! executor's per-case budget ([`ExecOutcome::BudgetExceeded`]) and a harness error
//! ([`ExecOutcome::HarnessError`]) are outcomes of their own, never a smuggled discard or an
//! all-zero counterexample; one discard threshold ([`gave_up`]) judges the plain and the extra
//! (`requires`-guided) streams; and an enumerated domain is never run again.

use sal_core::numeric::IntWidth;
use sal_prop::{
    CaseExecutor, ExecOutcome, LawStatus, PrefilterOutcome, PropConfig, PropLaw, PropShape, PropValue, decode_words, gave_up,
    run_extra_cases, run_law, run_prefilter,
};
use std::time::Duration;

/// Evaluates `law` on the decoded values of every call, counting calls.
struct Mock<F: FnMut(&[PropValue]) -> ExecOutcome> {
    shapes: Vec<PropShape>,
    law: F,
    calls: u64,
}

impl<F: FnMut(&[PropValue]) -> ExecOutcome> CaseExecutor for Mock<F> {
    fn run_law(&mut self, _law: &str, words: &[i64]) -> ExecOutcome {
        self.calls += 1;
        let values = decode_words(&self.shapes, words).unwrap_or_else(|| panic!("malformed words {words:?}"));
        (self.law)(&values)
    }
}

/// A value no plain random stream draws.
const MARK: i128 = 0x5eed_0000_1234_5678;

fn int(v: &PropValue) -> i128 {
    if let PropValue::Int(x, _) = v { *x } else { panic!("not an int: {v:?}") }
}

fn one(w: IntWidth) -> Vec<(String, PropShape)> {
    vec![("x".to_string(), PropShape::Int(w))]
}

#[test]
fn budget_overruns_are_capped_and_reported_not_discarded() {
    for w in [IntWidth::UInt8, IntWidth::Int64] {
        let ps = one(w);
        let law = PropLaw { name: "spin", params: &ps };
        let mut exec = Mock { shapes: vec![PropShape::Int(w)], law: |_: &[PropValue]| ExecOutcome::BudgetExceeded, calls: 0 };
        let report = run_law(&mut exec, &law, &PropConfig::default());
        assert_eq!(report.status, LawStatus::OverBudget { cases: 64, passed: 0, over_budget: 64 }, "{w:?}");
        assert_eq!(exec.calls, 64, "{w:?}: cases after the cap are never run");
    }
}

#[test]
fn a_budget_overrun_never_hides_a_failure_on_another_input() {
    let ps = one(IntWidth::UInt32);
    let law = PropLaw { name: "slowAtZero", params: &ps };
    let mut exec = Mock {
        shapes: vec![PropShape::Int(IntWidth::UInt32)],
        law: |v: &[PropValue]| if int(&v[0]) == 0 { ExecOutcome::BudgetExceeded } else { ExecOutcome::Fail { trap_code: Some(4), site_id: Some(0) } },
        calls: 0,
    };
    match run_law(&mut exec, &law, &PropConfig::default()).status {
        LawStatus::Failed(cx) => assert_ne!(int(&cx.values[0].1), 0, "the counterexample terminates"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn harness_errors_are_never_counterexamples() {
    let ps = one(IntWidth::Int64);
    let law = PropLaw { name: "broken", params: &ps };
    let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::Int64)], law: |_: &[PropValue]| ExecOutcome::HarnessError("no harness".into()), calls: 0 };
    assert_eq!(run_law(&mut exec, &law, &PropConfig::default()).status, LawStatus::HarnessError("no harness".into()));
    assert_eq!(exec.calls, 1, "the run stops at the first harness error");
    assert_eq!(run_prefilter(&mut exec, &law, 256, Duration::from_secs(5)), PrefilterOutcome::HarnessError("no harness".into()));
}

#[test]
fn one_discard_threshold_and_enumerated_domains_never_give_up_on_a_pass() {
    assert!(gave_up(0, 10, 95) && gave_up(4, 96, 95) && !gave_up(5, 95, 95) && !gave_up(0, 0, 95));
    let ps = one(IntWidth::UInt8);
    let law = PropLaw { name: "narrowU8", params: &ps };
    let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::UInt8)], law: |v: &[PropValue]| if int(&v[0]) > 250 { ExecOutcome::Pass } else { ExecOutcome::Discard }, calls: 0 };
    let report = run_law(&mut exec, &law, &PropConfig::default());
    assert_eq!(report.status, LawStatus::Exhausted { cases: 256, discarded: 251 }, "every input was checked");
    let ps = one(IntWidth::Int64);
    let law = PropLaw { name: "sparse", params: &ps };
    let mut n = 0u32;
    let every_40th = move |_: &[PropValue]| {
        n += 1;
        if n.is_multiple_of(40) { ExecOutcome::Pass } else { ExecOutcome::Discard }
    };
    let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::Int64)], law: every_40th, calls: 0 };
    let status = run_law(&mut exec, &law, &PropConfig::default()).status;
    assert_eq!(status, LawStatus::GaveUp { cases: 1000, discarded: 975 }, "97.5% discarded random cases never pass");
}

#[test]
fn extra_cases_skip_enumerated_domains_and_rescue_with_plain_counts() {
    let ps = one(IntWidth::UInt8);
    let law = PropLaw { name: "vacuous", params: &ps };
    let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::UInt8)], law: |_: &[PropValue]| ExecOutcome::Discard, calls: 0 };
    let config = PropConfig::default();
    let report = run_law(&mut exec, &law, &config);
    assert_eq!(report.status, LawStatus::GaveUp { cases: 256, discarded: 256 });
    let extra = (0..1000).map(|_| vec![PropValue::Int(1, IntWidth::UInt8)]);
    let (again, counts) = run_extra_cases(&mut exec, &law, report.clone(), extra, &config);
    assert_eq!((again, counts, exec.calls), (report, None, 256), "an enumerated domain is never run again");
    let ps = one(IntWidth::Int64);
    let law = PropLaw { name: "narrow", params: &ps };
    let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::Int64)], law: |v: &[PropValue]| if int(&v[0]) == MARK { ExecOutcome::Pass } else { ExecOutcome::Discard }, calls: 0 };
    let report = run_law(&mut exec, &law, &PropConfig { cases: 100, ..PropConfig::default() });
    assert_eq!(report.status, LawStatus::GaveUp { cases: 100, discarded: 100 });
    let extra = (0..100).map(|_| vec![PropValue::Int(MARK, IntWidth::Int64)]);
    let (rescued, counts) = run_extra_cases(&mut exec, &law, report, extra, &PropConfig { cases: 100, ..PropConfig::default() });
    assert_eq!((rescued.status, counts), (LawStatus::Passed { cases: 100, discarded: 100 }, Some((100, 0))));
}

#[test]
fn the_budget_cap_spans_the_plain_and_extra_streams() {
    let ps = one(IntWidth::Int64);
    let law = PropLaw { name: "slow", params: &ps };
    let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::Int64)], law: |v: &[PropValue]| if int(&v[0]) < 0 { ExecOutcome::BudgetExceeded } else { ExecOutcome::Pass }, calls: 0 };
    let config = PropConfig::default();
    let report = run_law(&mut exec, &law, &config);
    let LawStatus::OverBudget { over_budget, .. } = report.status else { panic!("{report:?}") };
    let before = exec.calls;
    let extra = (0..1000).map(|_| vec![PropValue::Int(-1, IntWidth::Int64)]);
    let (after, counts) = run_extra_cases(&mut exec, &law, report, extra, &config);
    assert_eq!(exec.calls - before, 64 - over_budget, "the extra stream only spends what the plain one left");
    assert!(matches!(after.status, LawStatus::OverBudget { over_budget: 64, .. }), "{after:?} {counts:?}");
}
