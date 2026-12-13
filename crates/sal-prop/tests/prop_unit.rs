//! `sal-prop` unit tests against in-process mock executors: exhaustive enumeration, exact
//! shrinking of planted bugs, SAL literal round-trips through `sal-core`, deterministic seed
//! replay, discard handling, regression persistence and the pre-filter.

use sal_core::numeric::IntWidth;
use sal_prop::generate::{boundary_values, draw_from_int, int_from_draw};
use sal_prop::{
    CaseExecutor, ChoiceTape, ExecOutcome, LawStatus, PrefilterOutcome, PropConfig, PropLaw, PropShape, PropValue,
    PropVariant, RegressionStore, decode_tape, decode_words, encode_words, format_sal_literal, run_law, run_prefilter,
    values_to_tape,
};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::time::Duration;

const FAIL_ENSURES_0: ExecOutcome = ExecOutcome::Fail { trap_code: Some(4), site_id: Some(0) };

/// Decodes the words of every call and evaluates `law` on the values.
struct MockExec<F: FnMut(&[PropValue]) -> ExecOutcome> {
    shapes: Vec<PropShape>,
    law: F,
    seen: Vec<Vec<PropValue>>,
}

impl<F: FnMut(&[PropValue]) -> ExecOutcome> CaseExecutor for MockExec<F> {
    fn run_law(&mut self, _law_name: &str, words: &[i64]) -> ExecOutcome {
        let values = decode_words(&self.shapes, words).unwrap_or_else(|| panic!("malformed words {words:?}"));
        self.seen.push(values.clone());
        (self.law)(&values)
    }
}

fn mock<F: FnMut(&[PropValue]) -> ExecOutcome>(params: &[(String, PropShape)], law: F) -> MockExec<F> {
    MockExec { shapes: params.iter().map(|(_, s)| s.clone()).collect(), law, seen: Vec::new() }
}

fn option_bool() -> PropShape {
    PropShape::Choice {
        name: "__sal_opt_Bool".into(),
        variants: vec![
            PropVariant { name: "__sal_opt_Bool__None".into(), tag: 0, fields: vec![] },
            PropVariant { name: "__sal_opt_Bool__Some".into(), tag: 1, fields: vec![("value".into(), PropShape::Bool)] },
        ],
    }
}

fn rights() -> PropShape {
    PropShape::Record {
        name: "Rights".into(),
        fields: vec![("builtin".into(), PropShape::Int(IntWidth::UInt16)), ("custom".into(), PropShape::Int(IntWidth::UInt64))],
    }
}

fn field_policy() -> PropShape {
    let unit = |name: &str, tag| PropVariant { name: name.into(), tag, fields: vec![] };
    PropShape::Choice {
        name: "FieldPolicy".into(),
        variants: vec![
            unit("Open", 0),
            unit("Sensitive", 1),
            PropVariant { name: "Capability".into(), tag: 2, fields: vec![("slot".into(), PropShape::Int(IntWidth::UInt32))] },
            unit("Secret", 3),
        ],
    }
}

fn params(list: &[(&str, PropShape)]) -> Vec<(String, PropShape)> {
    list.iter().map(|(n, s)| ((*n).to_string(), s.clone())).collect()
}

fn int_of(v: &PropValue) -> i128 {
    match v {
        PropValue::Int(x, _) => *x,
        other => panic!("not an int: {other:?}"),
    }
}

fn field<'v>(v: &'v PropValue, name: &str) -> &'v PropValue {
    match v {
        PropValue::Record(_, fields) | PropValue::Choice(_, _, _, fields) => {
            &fields.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("no field {name}")).1
        }
        other => panic!("no fields: {other:?}"),
    }
}

fn failed(status: &LawStatus) -> &sal_prop::Counterexample {
    match status {
        LawStatus::Failed(cx) => cx,
        other => panic!("expected a failure, got {other:?}"),
    }
}

#[test]
fn exhaustive_bool_bool_option_bool_checks_all_twelve_inputs() {
    let ps = params(&[("a", PropShape::Bool), ("b", PropShape::Bool), ("o", option_bool())]);
    let law = PropLaw { name: "small", params: &ps };
    let mut exec = mock(&ps, |_| ExecOutcome::Pass);
    let report = run_law(&mut exec, &law, &PropConfig::default());
    assert_eq!(report.status, LawStatus::Exhausted { cases: 12, discarded: 0 });
    let distinct: BTreeSet<Vec<PropValue>> = exec.seen.iter().cloned().collect();
    assert_eq!(distinct.len(), 12, "every combination exactly once: {:?}", exec.seen);
    assert_eq!(exec.seen[0], vec![PropValue::Bool(false), PropValue::Bool(false), sal_prop::nth_values(&[option_bool()], 0)[0].clone()]);
    let literals: BTreeSet<String> = exec.seen.iter().map(|v| format_sal_literal(&v[2])).collect();
    assert_eq!(literals, ["None", "Some(false)", "Some(true)"].map(String::from).into_iter().collect());
}

#[test]
fn planted_unsigned_threshold_shrinks_to_exactly_seventeen() {
    for width in [IntWidth::UInt16, IntWidth::UInt64, IntWidth::Int32, IntWidth::Int64] {
        let ps = params(&[("x", PropShape::Int(width))]);
        let law = PropLaw { name: "below17", params: &ps };
        let mut exec = mock(&ps, |v| if int_of(&v[0]) >= 17 { FAIL_ENSURES_0 } else { ExecOutcome::Pass });
        let report = run_law(&mut exec, &law, &PropConfig::default());
        let cx = failed(&report.status);
        assert_eq!(cx.values, vec![("x".to_string(), PropValue::Int(17, width))], "{width:?}: {cx:?}");
        assert_eq!(cx.outcome, FAIL_ENSURES_0);
        assert!(cx.shrink_steps > 0 && cx.shrink_probes <= 1000, "{cx:?}");
    }
}

#[test]
fn planted_record_and_choice_bugs_shrink_to_minimal_fields() {
    let ps = params(&[("a", rights())]);
    let law = PropLaw { name: "noBuiltin", params: &ps };
    let mut exec = mock(&ps, |v| if int_of(field(&v[0], "builtin")) != 0 { FAIL_ENSURES_0 } else { ExecOutcome::Pass });
    let cx = failed(&run_law(&mut exec, &law, &PropConfig::default()).status).clone();
    assert_eq!(format_sal_literal(&cx.values[0].1), "Rights(builtin: 1, custom: 0)");

    let ps = params(&[("p", field_policy()), ("flag", PropShape::Bool)]);
    let law = PropLaw { name: "slotBound", params: &ps };
    let mut exec = mock(&ps, |v| match &v[0] {
        PropValue::Choice(_, variant, _, _) if variant == "Capability" && int_of(field(&v[0], "slot")) >= 63 => FAIL_ENSURES_0,
        _ => ExecOutcome::Pass,
    });
    let cx = failed(&run_law(&mut exec, &law, &PropConfig::default()).status).clone();
    let shown: Vec<String> = cx.values.iter().map(|(n, v)| format!("{n} = {}", format_sal_literal(v))).collect();
    assert_eq!(shown, ["p = Capability(slot: 63)", "flag = false"]);
}

#[test]
fn shrinking_never_slips_into_a_different_failure() {
    let ps = params(&[("x", PropShape::Int(IntWidth::UInt32))]);
    let law = PropLaw { name: "twoBugs", params: &ps };
    let overflow = ExecOutcome::Fail { trap_code: Some(1), site_id: None };
    let mut exec = mock(&ps, |v| match int_of(&v[0]) {
        x if x >= 1000 => FAIL_ENSURES_0,
        x if x >= 10 => overflow,
        _ => ExecOutcome::Pass,
    });
    let cx = failed(&run_law(&mut exec, &law, &PropConfig::default()).status).clone();
    let x = int_of(&cx.values[0].1);
    if cx.outcome == FAIL_ENSURES_0 {
        assert_eq!(x, 1000, "an ensures failure must not shrink into the overflow bug");
    } else {
        assert_eq!((cx.outcome, x), (overflow, 10));
    }
}

#[test]
fn sal_literals_round_trip_through_sal_core() {
    let src_types = "record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\n\
                     choice FieldPolicy\n  Open\n  Sensitive\n  Capability(slot: UInt32)\n  Secret\nend\n\n";
    let cases = [
        ("Rights", PropValue::Record("Rights".into(), vec![("builtin".into(), PropValue::Int(1, IntWidth::UInt16)), ("custom".into(), PropValue::Int(u64::MAX.into(), IntWidth::UInt64))])),
        ("FieldPolicy", PropValue::Choice("FieldPolicy".into(), "Capability".into(), 2, vec![("slot".into(), PropValue::Int(64, IntWidth::UInt32))])),
        ("FieldPolicy", PropValue::Choice("FieldPolicy".into(), "Secret".into(), 3, vec![])),
        ("Option<Bool>", PropValue::Choice("__sal_opt_Bool".into(), "__sal_opt_Bool__Some".into(), 1, vec![("value".into(), PropValue::Bool(true))])),
        ("Option<Bool>", PropValue::Choice("__sal_opt_Bool".into(), "__sal_opt_Bool__None".into(), 0, vec![])),
        ("Int8", PropValue::Int(-128, IntWidth::Int8)),
        ("Bool", PropValue::Bool(false)),
    ];
    let mut src = src_types.to_string();
    for (i, (ty, value)) in cases.iter().enumerate() {
        let _ = write!(src, "function lit{i}() returns {ty}\n  return {}\nend\n\n", format_sal_literal(value));
    }
    let module = sal_core::parse_module(&src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    sal_core::check_module(&module).unwrap_or_else(|e| panic!("check failed: {e:?}\n{src}"));
    assert!(src.contains("return Rights(builtin: 1, custom: 18446744073709551615)"), "{src}");
    assert!(src.contains("return Capability(slot: 64)") && src.contains("return Some(true)") && src.contains("return None"), "{src}");
}

#[test]
fn same_seed_replays_identically_and_seeds_differ() {
    let ps = params(&[("a", rights()), ("p", field_policy()), ("n", PropShape::Int(IntWidth::Int16))]);
    let law = PropLaw { name: "replay", params: &ps };
    let run = |seed: Option<u64>| {
        let mut exec = mock(&ps, |v| if int_of(&v[2]) < -300 && int_of(field(&v[0], "custom")) > 5 { FAIL_ENSURES_0 } else { ExecOutcome::Pass });
        let config = PropConfig { seed, ..PropConfig::default() };
        let report = run_law(&mut exec, &law, &config);
        (report.seed, report.status, exec.seen)
    };
    let first = run(None);
    assert_eq!(run(None), first, "default seeds must replay exactly");
    assert_eq!(run(Some(first.0)), first, "an explicit seed must replay the default run");
    let cx = failed(&first.1);
    assert_eq!(int_of(&cx.values[2].1), -301);
    assert_eq!(int_of(field(&cx.values[0].1, "custom")), 6);
    let other = run(Some(first.0 ^ 1));
    assert_ne!(other.2, first.2, "a different seed must give a different stream");
}

#[test]
fn all_discarded_law_gives_up_and_partial_discards_pass() {
    let ps = params(&[("x", PropShape::Int(IntWidth::UInt32))]);
    let law = PropLaw { name: "vacuous", params: &ps };
    let mut exec = mock(&ps, |_| ExecOutcome::Discard);
    let report = run_law(&mut exec, &law, &PropConfig { cases: 200, ..PropConfig::default() });
    assert_eq!(report.status, LawStatus::GaveUp { cases: 200, discarded: 200 });
    let mut exec = mock(&ps, |v| if int_of(&v[0]) % 2 == 0 { ExecOutcome::Discard } else { ExecOutcome::Pass });
    match run_law(&mut exec, &law, &PropConfig { cases: 200, ..PropConfig::default() }).status {
        LawStatus::Passed { cases: 200, discarded } => assert!(discarded > 0 && discarded < 200),
        other => panic!("{other:?}"),
    }
}

#[test]
fn regressions_persist_and_replay_first() {
    let dir = std::env::temp_dir().join(format!("sal_prop_regress_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let ps = params(&[("x", PropShape::Int(IntWidth::UInt64))]);
    let law = PropLaw { name: "big", params: &ps };
    let config = PropConfig { regressions: Some(RegressionStore::new(&dir)), ..PropConfig::default() };
    let mut exec = mock(&ps, |v| if int_of(&v[0]) >= 5000 { FAIL_ENSURES_0 } else { ExecOutcome::Pass });
    let first = run_law(&mut exec, &law, &config);
    assert!(!failed(&first.status).from_regression);
    let stored = RegressionStore::new(&dir).load(&law);
    assert_eq!(stored, vec![ChoiceTape::from_draws(vec![5000])]);
    let mut exec = mock(&ps, |v| if int_of(&v[0]) >= 5000 { FAIL_ENSURES_0 } else { ExecOutcome::Pass });
    let second = run_law(&mut exec, &law, &config);
    let cx = failed(&second.status);
    assert!(cx.from_regression && cx.shrink_steps == 0, "{cx:?}");
    assert_eq!(exec.seen[0], vec![PropValue::Int(5000, IntWidth::UInt64)], "the stored tape runs first");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn prefilter_finds_and_shrinks_or_reports_clean() {
    let ps = params(&[("x", PropShape::Int(IntWidth::UInt8)), ("y", PropShape::Bool)]);
    let law = PropLaw { name: "pre", params: &ps };
    let mut exec = mock(&ps, |v| if int_of(&v[0]) > 200 { FAIL_ENSURES_0 } else { ExecOutcome::Pass });
    match run_prefilter(&mut exec, &law, 256, Duration::from_millis(250)) {
        PrefilterOutcome::Counterexample(cx) => assert_eq!(int_of(&cx.values[0].1), 201),
        other @ PrefilterOutcome::NoCounterexample { .. } => panic!("{other:?}"),
    }
    let mut exec = mock(&ps, |_| ExecOutcome::Pass);
    match run_prefilter(&mut exec, &law, 1024, Duration::from_secs(5)) {
        PrefilterOutcome::NoCounterexample { cases: 512, exhausted: true, .. } => {}
        other @ (PrefilterOutcome::Counterexample(_) | PrefilterOutcome::NoCounterexample { .. }) => panic!("{other:?}"),
    }
}

#[test]
fn word_layout_and_tapes_round_trip() {
    let wide = [PropShape::Int(IntWidth::UInt128)];
    for n in [1_u128 << 127, (1 << 127) + 1, u128::MAX - 1, u128::MAX] {
        assert!(boundary_values(IntWidth::UInt128).contains(&n.cast_signed()));
        let values = vec![PropValue::Int(n.cast_signed(), IntWidth::UInt128)];
        assert_eq!(decode_tape(&wide, &values_to_tape(&wide, &values)), values);
        assert_eq!(decode_words(&wide, &encode_words(&wide, &values)).as_ref(), Some(&values));
        assert_eq!(format_sal_literal(&values[0]), n.to_string());
    }
    let mut rng = sal_prop::SplitMix64::new(17);
    assert!((0..100).any(|_| {
        let (tape, values) = sal_prop::generate::random_tape(&wide, &mut rng, sal_prop::GenMode::Mixed);
        assert_eq!(decode_tape(&wide, &tape), values);
        matches!(values[0], PropValue::Int(v, _) if v < 0 && !boundary_values(IntWidth::UInt128).contains(&v))
    }));
    let shapes = [option_bool(), rights(), PropShape::Int(IntWidth::Int8), PropShape::Array(Box::new(PropShape::Bool), 2)];
    assert_eq!(shapes.iter().map(PropShape::prop_word_count).collect::<Vec<_>>(), [2, 2, 1, 2]);
    let values = vec![
        PropValue::Choice("__sal_opt_Bool".into(), "__sal_opt_Bool__None".into(), 0, vec![]),
        PropValue::Record("Rights".into(), vec![("builtin".into(), PropValue::Int(3, IntWidth::UInt16)), ("custom".into(), PropValue::Int(u64::MAX.into(), IntWidth::UInt64))]),
        PropValue::Int(-7, IntWidth::Int8),
        PropValue::Array(vec![PropValue::Bool(true), PropValue::Bool(false)]),
    ];
    let words = encode_words(&shapes, &values);
    assert_eq!(words, [0, 0, 3, -1, -7, 1, 0]);
    assert_eq!(decode_words(&shapes, &words).as_ref(), Some(&values));
    assert_eq!(decode_words(&shapes, &[0, 1, 3, -1, -7, 1, 0]), None, "None carries no payload");
    let tape = values_to_tape(&shapes, &values);
    assert_eq!(decode_tape(&shapes, &tape), values);
    assert_eq!(ChoiceTape::parse_text(&tape.to_text()), Some(tape));
    for w in [IntWidth::Int8, IntWidth::UInt8, IntWidth::Int64, IntWidth::UInt64] {
        for v in boundary_values(w) {
            assert!(w.in_range(v));
            assert_eq!(int_from_draw(w, draw_from_int(w, v)), v, "{w:?} {v}");
        }
    }
    assert!(boundary_values(IntWidth::Int8).contains(&-128) && boundary_values(IntWidth::UInt16).contains(&65_535));
}
