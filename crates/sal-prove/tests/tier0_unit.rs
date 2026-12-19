//! Tier 0 discharges trivial obligations (guarded shift counts, widening casts, loop-bounded
//! slice indices, small bounded accumulators, `requires`-bounded arithmetic) and leaves every
//! genuine overflow unknown: it never false-proves.

mod common;

use sal_mir::fir::SiteKind;
use sal_prop::{CaseExecutor, ExecOutcome, PropShape};
use sal_prove::{ObligationVerdict, PrefilterLaw, ProveInput, ProveOptions, TrustLevel, prove_module, tier0_module};
use std::time::Instant;

const SRC: &str = "record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\
choice FieldPolicy\n  Open\n  Sensitive\n  Capability(slot: UInt32)\n  Secret\nend\n\
function holdsBuiltin(rights: Rights, bit: UInt16) returns Bool\n  return bit < 16 and ((rights.builtin >> bit) & 1) == 1\nend\n\
function holdsCustom(rights: Rights, slot: UInt32) returns Bool\n  return slot < 64 and ((rights.custom >> (slot as UInt64)) & 1) == 1\nend\n\
function rank(p: FieldPolicy) returns Int\n  return match p\n    case Open\n      0\n    case Sensitive\n      1\n    case Capability(slot)\n      2\n    case Secret\n      3\n  end\nend\n\
function strictest(policies: Slice<FieldPolicy>) returns Int\n  var best = 0\n  for i in 0..sliceLength(policies)\n    let r = rank(sliceGet(policies, i))\n    if r > best\n      best = r\n    end\n  end\n  return best\nend\n\
function widen(x: UInt16) returns UInt64\n  return x as UInt64\nend\n\
function narrowed(x: UInt64) returns UInt16\n  return x as UInt16\nend\n\
function bump(x: Int) returns Int\n  return x + 1\nend\n\
function shiftAny(x: UInt16, n: UInt16) returns UInt16\n  return x >> n\nend\n\
function offByOne(s: Slice<Int>) returns Int\n  var acc = 0\n  for i in 0..sliceLength(s)\n    acc = sliceGet(s, i + 1)\n  end\n  return acc\nend\n\
function tenSteps(seed: Int32) returns Int\n  var acc = 0\n  for i in 0..10\n    acc = acc + 3\n  end\n  return acc\nend\n\
function guardedAdd(a: Int32, b: Int32) returns Int32\n  requires a < 1000 and a > -1000\n  requires b < 1000 and b > -1000\n  return a + b\nend\n\
law addComm(a: Int32, b: Int32)\n  requires a < 100 and a > -100 and b < 100 and b > -100\n  ensures a + b == b + a\nend\n\
law unbounded(a: Int32)\n  ensures a + 1 > a\nend\n";

#[test]
fn tier0_discharges_guarded_shift_counts() {
    let fir = common::fir_of(SRC);
    assert_eq!(common::tier0_proved(&fir, "holdsBuiltin", SiteKind::ShiftCount), vec![true]);
    assert_eq!(common::tier0_proved(&fir, "holdsCustom", SiteKind::ShiftCount), vec![true], "`slot < 64` survives the widening cast");
    assert_eq!(common::tier0_proved(&fir, "shiftAny", SiteKind::ShiftCount), vec![false], "an unguarded count stays unknown");
}

#[test]
fn tier0_discharges_loop_bounded_slice_index_but_not_off_by_one() {
    let fir = common::fir_of(SRC);
    assert_eq!(common::tier0_proved(&fir, "strictest", SiteKind::SliceBounds), vec![true]);
    assert_eq!(common::tier0_proved(&fir, "offByOne", SiteKind::SliceBounds), vec![false], "`sliceGet(s, i + 1)` is a real bug");
}

#[test]
fn tier0_discharges_widening_casts_bounded_loops_and_requires() {
    let fir = common::fir_of(SRC);
    assert!(fir.function("widen").expect("widen").sites.is_empty(), "widening casts have no site at all");
    assert_eq!(common::tier0_proved(&fir, "narrowed", SiteKind::CastOverflow), vec![false]);
    assert_eq!(common::tier0_proved(&fir, "tenSteps", SiteKind::AddOverflow), vec![true], "10 trips of `+ 3` stay in range");
    assert_eq!(common::tier0_proved(&fir, "guardedAdd", SiteKind::AddOverflow), vec![true], "`requires` bound the operands");
    assert_eq!(common::tier0_proved(&fir, "addComm", SiteKind::AddOverflow), vec![true, true]);
}

#[test]
fn tier0_never_proves_a_genuine_overflow() {
    let fir = common::fir_of(SRC);
    assert_eq!(common::tier0_proved(&fir, "bump", SiteKind::AddOverflow), vec![false], "`x + 1` on an unbounded Int");
    assert_eq!(common::tier0_proved(&fir, "unbounded", SiteKind::AddOverflow), vec![false]);
    assert_eq!(common::tier0_proved(&fir, "unbounded", SiteKind::Ensures), vec![false]);
}

#[test]
fn tier0_whole_module_runs_in_microseconds() {
    let fir = common::fir_of(SRC);
    let start = Instant::now();
    for _ in 0..100 {
        let _ = tier0_module(&fir);
    }
    let per_run = start.elapsed().as_micros() / 100;
    assert!(per_run < 20_000, "tier0 took {per_run} µs per module");
}

/// A mock executor: law `unbounded` traps with overflow at `a = 2147483647`.
struct OverflowAtMax;

impl CaseExecutor for OverflowAtMax {
    fn run_law(&mut self, law: &str, words: &[i64]) -> ExecOutcome {
        match (law, words) {
            ("unbounded", [a]) if *a == i64::from(i32::MAX) => ExecOutcome::Fail { trap_code: Some(1), site_id: None },
            _ => ExecOutcome::Pass,
        }
    }
}

#[test]
fn prefilter_refutes_broken_law_with_shrunk_counterexample() {
    let fir = common::fir_of(SRC);
    let int32 = PropShape::Int(sal_core::IntWidth::Int32);
    let laws = vec![PrefilterLaw { name: "unbounded".into(), params: vec![("a".into(), int32)] }];
    let input = ProveInput { fir: &fir, skipped: &[], laws: &laws };
    let report = prove_module(input, Some(&mut OverflowAtMax), &ProveOptions::default());
    let id = common::site_id(&fir, "unbounded", SiteKind::AddOverflow);
    match report.verdict(&id) {
        Some(ObligationVerdict::Refuted { counterexample, replay_verified: true }) => assert_eq!(counterexample, "a = 2147483647"),
        other => panic!("expected a refutation, got {other:?}\n{}", report.render_human()),
    }
    assert!(!report.is_ok());
    assert!(report.soundness_errors.is_empty());
    assert_eq!(report.verdict("holdsBuiltin#s0"), Some(&ObligationVerdict::Proved(TrustLevel::Tier0)));
    assert!(report.render_ndjson().lines().all(|l| l.starts_with('{') && l.ends_with('}')));
}

const REQ_SRC: &str = "function reqBounded(a: Int32) returns Int32\n  requires a >= 0 and a <= 1000\n  return a\nend\n\
function reqPair(a: Int32, b: Int32) returns Int32\n  requires a >= 0 and a <= 1000\n  requires b >= 1 and b <= 1000\n  return a\nend\n\
function reqCallerOk(x: Int32) returns Int32\n  requires x >= 0 and x <= 500\n  return reqBounded(x + 1) + reqPair(x, x + 1)\nend\n\
function reqCallerOob(x: Int32) returns Int32\n  requires x >= 0 and x <= 1000\n  return reqBounded(x + 1)\nend\n\
function reqCallerPartial(x: Int32) returns Int32\n  requires x >= 0\n  return reqBounded(x)\nend\n\
function reqCallerFree(x: Int32) returns Int32\n  return reqBounded(x)\nend\n\
function reqDown(n: Int32) returns Int32\n  requires n >= 0 and n <= 100\n  return reqDown(n - 1)\nend\n";

#[test]
fn tier0_proves_call_site_requires_from_caller_bounds() {
    let fir = common::fir_of(REQ_SRC);
    assert_eq!(common::tier0_proved(&fir, "reqCallerOk", SiteKind::Requires), vec![true, true, true], "x + 1 <= 501 and x <= 500");
    let id = common::site_id(&fir, "reqCallerOk", SiteKind::Requires);
    let input = ProveInput { fir: &fir, skipped: &[], laws: &[] };
    let report = prove_module(input, None, &ProveOptions::default());
    assert_eq!(report.verdict(&id), Some(&ObligationVerdict::Proved(TrustLevel::Tier0)), "{}", report.render_human());
}

#[test]
fn tier0_never_proves_an_unbounded_call_site_requires() {
    let fir = common::fir_of(REQ_SRC);
    assert_eq!(common::tier0_proved(&fir, "reqCallerOob", SiteKind::Requires), vec![false], "x + 1 may be 1001");
    assert_eq!(common::tier0_proved(&fir, "reqCallerPartial", SiteKind::Requires), vec![false], "only a lower bound");
    assert_eq!(common::tier0_proved(&fir, "reqCallerFree", SiteKind::Requires), vec![false], "no bound at all");
    assert_eq!(common::tier0_proved(&fir, "reqDown", SiteKind::Requires), vec![false], "recursive n - 1 may be -1");
    assert_eq!(common::tier0_proved(&fir, "reqDown", SiteKind::SubOverflow), vec![true], "the caller's own sites still prove");
}
