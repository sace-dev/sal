//! SSOT wave 1D regressions in `sal-prove`:
//!
//! * the bit-vector `SliceIndexOk` is exact for every index width: an unsigned `UInt64::MAX`
//!   used to compare as `-1 < len` (in bounds of an empty slice) and a 128-bit `2^64` was
//!   truncated to `0`;
//! * a `Slice` counterexample replays on the `FIR` interpreter as a slice (it used to become an
//!   `Array`, so no trap of a `Slice` law could ever be pinned to the law's own site);
//! * a harness error or a case past the per-case budget is never a counterexample.

use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirModule, FirPrim, SiteKind, lower_module_to_fir};
use sal_prop::{CaseExecutor, ExecOutcome, PropShape, PropValue};
use sal_prove::interp::FirVal;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::model::{from_prop_value, to_prop_value};
use sal_prove::smt::sexpr::parse_sx;
use sal_prove::smt::term_eval::{TVal, tv_bits, tv_eval};
use sal_prove::smt::{Dialect, EncoderBugs, Leaf, LeafSort};
use sal_prove::{ObligationVerdict, PrefilterLaw, ProveInput, ProveOptions, prove_module};
use std::collections::BTreeMap;

const WIDTHS: [IntWidth; 8] = [
    IntWidth::Int8,
    IntWidth::Int16,
    IntWidth::Int32,
    IntWidth::Int64,
    IntWidth::UInt8,
    IntWidth::UInt16,
    IntWidth::UInt32,
    IntWidth::UInt64,
];

/// `SliceIndexOk(len, i)` of the bit-vector dialect, evaluated on concrete values.
fn bv_index_ok(len: i128, i: i128, iw: IntWidth) -> bool {
    let leaves = [Leaf { term: "len".into(), sort: LeafSort::Int(IntWidth::Int64) }, Leaf { term: "i".into(), sort: LeafSort::Int(iw) }];
    let term = BvDialect.prim(FirPrim::SliceIndexOk, &leaves, EncoderBugs::default()).expect("encodes");
    let env: BTreeMap<String, TVal> = [("len".to_string(), TVal::Bv(tv_bits(len, 64), 64)), ("i".to_string(), TVal::Bv(tv_bits(i, iw.bit_width()), iw.bit_width()))].into();
    let sx = parse_sx(&term).expect("parses");
    match tv_eval(&sx[0], &env).expect("evaluates") {
        TVal::Bool(b) => b,
        other => panic!("{term} is not a Bool: {other:?}"),
    }
}

#[test]
fn slice_index_ok_rejects_unsigned_max_and_wide_indices() {
    for len in [0, 1, 5] {
        assert!(!bv_index_ok(len, i128::from(u64::MAX), IntWidth::UInt64), "UInt64::MAX is never in bounds (len {len})");
        assert!(!bv_index_ok(len, i128::from(u64::MAX) - 1, IntWidth::UInt64), "UInt64::MAX - 1 (len {len})");
        assert!(!bv_index_ok(len, 1 << 64, IntWidth::Int128), "Int128 2^64 is not 0 (len {len})");
        assert!(!bv_index_ok(len, 1 << 64, IntWidth::UInt128), "UInt128 2^64 is not 0 (len {len})");
        assert!(!bv_index_ok(len, -1, IntWidth::Int128), "Int128 -1 (len {len})");
        assert!(!bv_index_ok(len, -1, IntWidth::UInt128), "UInt128::MAX (len {len})");
        assert!(!bv_index_ok(len, (1 << 64) + len - 1, IntWidth::Int128), "Int128 2^64 + len - 1 (len {len})");
    }
    assert!(bv_index_ok(5, 4, IntWidth::UInt64) && bv_index_ok(5, 4, IntWidth::Int128) && bv_index_ok(5, 4, IntWidth::UInt128));
    assert!(!bv_index_ok(5, 5, IntWidth::UInt128) && !bv_index_ok(5, 5, IntWidth::Int128));
}

#[test]
fn slice_index_ok_matches_exact_integer_bounds_for_every_width() {
    for iw in WIDTHS {
        let vals = [iw.min_val(), iw.min_val() + 1, -2, -1, 0, 1, 2, 3, 4, 5, 6, 127, 128, 255, 256, iw.max_val() - 1, iw.max_val()];
        for len in [0i128, 1, 3, 5, 255, i128::from(i64::MAX)] {
            for i in vals.into_iter().filter(|v| (iw.min_val()..=iw.max_val()).contains(v)) {
                assert_eq!(bv_index_ok(len, i, iw), 0 <= i && i < len, "{iw:?} i = {i}, len = {len}");
            }
        }
    }
}

/// A law whose only failure is a bounds trap at its own site, on the empty slice.
const SLICE_LAW: &str = "law firstIsSelf(s: Slice<Int>)\n  ensures sliceGet(s, 0) == sliceGet(s, 0)\nend\n";

fn slice_fir() -> FirModule {
    let module = sal_core::parse_module(SLICE_LAW).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    lower_module_to_fir(&module, None).expect("fir")
}

/// The law harness stand-in: the empty slice traps `Bounds` (inside the law, site unknown).
struct EmptySliceTraps;

impl CaseExecutor for EmptySliceTraps {
    fn run_law(&mut self, _law: &str, words: &[i64]) -> ExecOutcome {
        if words.first() == Some(&0) { ExecOutcome::Fail { trap_code: Some(sal_mir::fir::FaultKind::Bounds.trap_code()), site_id: None } } else { ExecOutcome::Pass }
    }
}

fn slice_law() -> PrefilterLaw {
    PrefilterLaw { name: "firstIsSelf".into(), params: vec![("s".into(), PropShape::Slice(Box::new(PropShape::Int(IntWidth::Int64)), 4))] }
}

#[test]
fn slice_counterexample_replays_as_a_slice_and_refutes_its_site() {
    let v = PropValue::Slice(vec![PropValue::Int(7, IntWidth::Int64)]);
    assert_eq!(from_prop_value(&v), FirVal::Slice(vec![FirVal::Int(7, IntWidth::Int64)]));
    let fir = slice_fir();
    assert_eq!(to_prop_value(&fir, &from_prop_value(&v)), Ok(v), "the conversion round-trips");
    let laws = [slice_law()];
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &laws }, Some(&mut EmptySliceTraps), &ProveOptions::default());
    let bounds = report.results.iter().filter(|r| r.obligation.owner == "firstIsSelf" && r.obligation.site.kind == SiteKind::SliceBounds);
    let refuted: Vec<_> = bounds.filter(|r| matches!(r.verdict, ObligationVerdict::Refuted { replay_verified: true, .. })).collect();
    assert!(!refuted.is_empty(), "the empty-slice trap must replay on FIR and refute the law's bounds site: {report:?}");
}

/// A harness that never ran a case: its error must never become an (all-zero) counterexample.
struct Broken(ExecOutcome);

impl CaseExecutor for Broken {
    fn run_law(&mut self, _law: &str, _words: &[i64]) -> ExecOutcome {
        self.0.clone()
    }
}

#[test]
fn harness_errors_and_budget_overruns_refute_nothing() {
    let fir = slice_fir();
    let laws = [slice_law()];
    for outcome in [ExecOutcome::HarnessError("no harness".into()), ExecOutcome::BudgetExceeded] {
        let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &laws }, Some(&mut Broken(outcome.clone())), &ProveOptions::default());
        assert!(report.results.iter().all(|r| !r.verdict.is_refuted()), "{outcome:?} refuted something: {report:?}");
        assert!(report.failures.is_empty(), "{outcome:?} reported a law failure: {:?}", report.failures);
    }
}
