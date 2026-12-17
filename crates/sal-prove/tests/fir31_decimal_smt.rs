//! `FIR` 3.1 `Decimal` in the SMT layer: the exact linear-integer encoding of `Decimal`
//! `+ - *`, negation, comparisons and the three overflow checks agrees with the `Decimal128`
//! runtime on concrete values (including the 34-digit / scale-28 edges), the bit-vector dialect
//! fails closed on `Decimal`, a model value beyond `i128` still decodes to the exact `Decimal`,
//! and a negative literal factor keeps a `Decimal` product linear.

mod common;

use sal_core::numeric::Decimal128;
use sal_mir::fir::{FirCmp, FirPrim, dec_fixed_text, dec_from_fixed_text};
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::encode_lia::LiaDialect;
use sal_prove::smt::model::parse_model;
use sal_prove::smt::pool::{SolverKind, detect_solver, process_spawner};
use sal_prove::smt::sexpr::parse_sx;
use sal_prove::smt::term_eval::{TVal, tv_eval};
use sal_prove::smt::vc::encode_owner;
use sal_prove::smt::worker::{SolverAnswer, SolverWorker};
use sal_prove::smt::{DEC_NEEDS_LIA, Dialect, EncoderBugs, Leaf, LeafSort};
use sal_prove::{ProveInput, ProveOptions, SmtConfig, SmtEngine, prove_module};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::time::Duration;

const SAMPLES: [&str; 15] = [
    "0",
    "1",
    "-1",
    "0.5",
    "1.25",
    "-3.75",
    "0.025",
    "100000",
    "0.0000000000000000000000000001",
    "-0.0000000000000000000000000001",
    "123456789.123456789",
    "9999999.999999999999999999999999999",
    "-9999999.999999999999999999999999999",
    "0.00000000000001",
    "0.000000000000001",
];

fn dec(text: &str) -> Decimal128 {
    Decimal128::parse_str(text).unwrap_or_else(|e| panic!("{text}: {e:?}"))
}

/// The SMT literal of `d`'s exact fixed-point value.
fn lit(d: Decimal128) -> Leaf {
    let fixed = dec_fixed_text(d.mantissa(), d.scale()).expect("scale <= 28");
    Leaf { term: LiaDialect.dec_lit(&fixed).expect("literal"), sort: LeafSort::Dec }
}

fn fixed(d: Decimal128) -> i128 {
    dec_fixed_text(d.mantissa(), d.scale()).and_then(|t| t.parse().ok()).expect("samples fit i128 at scale 28")
}

fn eval(op: FirPrim, args: &[Decimal128]) -> TVal {
    let leaves: Vec<Leaf> = args.iter().map(|d| lit(*d)).collect();
    let term = LiaDialect.prim(op, &leaves, EncoderBugs::default()).unwrap_or_else(|e| panic!("{op:?}: {e}"));
    let sx = parse_sx(&term).expect("parses");
    tv_eval(&sx[0], &BTreeMap::new()).unwrap_or_else(|e| panic!("{term}: {e}"))
}

fn as_bool(v: &TVal) -> bool {
    matches!(v, TVal::Bool(true))
}

/// The exact `Decimal` an integer term denotes.
fn as_dec(v: &TVal) -> Decimal128 {
    let TVal::Int(i) = v else { panic!("not an integer: {v:?}") };
    dec_from_fixed_text(&i.to_string()).unwrap_or_else(|| panic!("{i} is no Decimal128"))
}

#[test]
fn lia_decimal_arithmetic_agrees_with_the_runtime() {
    for a in SAMPLES.map(dec) {
        assert_eq!(as_dec(&eval(FirPrim::DecNeg, &[a])), a.neg().normalize(), "-({a})");
        for b in SAMPLES.map(dec) {
            let mut cases = vec![(FirPrim::DecAddOk, FirPrim::DecAdd, a.checked_add(b)), (FirPrim::DecSubOk, FirPrim::DecSub, a.checked_sub(b))];
            // The term evaluator is `i128`: products of fixed-point values are checked when they fit.
            if fixed(a).checked_mul(fixed(b)).is_some() {
                cases.push((FirPrim::DecMulOk, FirPrim::DecMul, a.checked_mul(b)));
            }
            for (ok_op, op, runtime) in cases {
                assert_eq!(as_bool(&eval(ok_op, &[a, b])), runtime.is_ok(), "{ok_op:?} {a} {b} vs {runtime:?}");
                if let Ok(r) = runtime {
                    assert_eq!(as_dec(&eval(op, &[a, b])), r.normalize(), "{op:?} {a} {b}");
                }
            }
            let ord = a.cmp_val(b);
            assert_eq!(as_bool(&eval(FirPrim::DecCmp(FirCmp::Lt), &[a, b])), ord == Ordering::Less, "{a} < {b}");
            assert_eq!(as_bool(&eval(FirPrim::DecCmp(FirCmp::Le), &[a, b])), ord != Ordering::Greater, "{a} <= {b}");
            assert_eq!(as_bool(&eval(FirPrim::DecCmp(FirCmp::Eq), &[a, b])), a.eq_val(b), "{a} == {b}");
        }
    }
}

#[test]
fn overflow_edges_are_exact() {
    let max = dec("9999999.999999999999999999999999999");
    let ulp = dec("0.0000000000000000000000000001");
    assert!(!as_bool(&eval(FirPrim::DecAddOk, &[max, ulp])), "35 significant digits do not fit");
    assert!(max.checked_add(ulp).is_err());
    assert!(as_bool(&eval(FirPrim::DecAddOk, &[max, dec("0.000000000000000000000000001")])), "a carry that normalizes fits");
    assert!(!as_bool(&eval(FirPrim::DecMulOk, &[ulp, ulp])), "scale 56 overflows");
    assert!(ulp.checked_mul(ulp).is_err());
    let (e14, e15) = (dec("0.00000000000001"), dec("0.000000000000001"));
    assert!(as_bool(&eval(FirPrim::DecMulOk, &[e14, e14])) && e14.checked_mul(e14).is_ok(), "1e-28 is the last scale");
    assert!(!as_bool(&eval(FirPrim::DecMulOk, &[e14, e15])) && e14.checked_mul(e15).is_err(), "1e-29 is not");
}

#[test]
fn bit_vector_dialect_fails_closed_on_decimal() {
    assert!(BvDialect.dec_lit("1").is_err(), "no bit-vector `Decimal` literal");
    assert!(BvDialect.dec_domain("x").is_none());
    let leaves = [Leaf { term: "x".into(), sort: LeafSort::Dec }, Leaf { term: "y".into(), sort: LeafSort::Dec }];
    assert!(BvDialect.prim(FirPrim::DecAdd, &leaves, EncoderBugs::default()).is_err());
    assert!(LiaDialect.dec_lit("1.5").is_err(), "a fixed-point literal is an integer");
}

#[test]
fn models_beyond_i128_decode_exactly() {
    let big = "99999999999999999999999999999999990000000000000000000000000000";
    let m = parse_model(&format!("((x {big}) (y (- {big})) (z 25000000000000000000000000))")).expect("model");
    assert_eq!(m.get("x"), Some(&TVal::Big(big.to_string())));
    assert_eq!(m.get("y"), Some(&TVal::Big(format!("-{big}"))));
    assert_eq!(m.get("z"), Some(&TVal::Int(25_000_000_000_000_000_000_000_000)));
    let x = dec_from_fixed_text(big).expect("34 nines at scale 0");
    assert_eq!(x, dec("9999999999999999999999999999999999"));
    assert_eq!(dec_from_fixed_text(&format!("-{big}")), Some(x.neg()));
    assert_eq!(dec_from_fixed_text("25000000000000000000000000"), Some(dec("0.0025")));
    assert_eq!(dec_from_fixed_text(&format!("{big}0")), None, "35 digits are no Decimal128");
    assert!(parse_sx("(+ 1 170141183460469231731687303715884105727)").is_ok_and(|sx| tv_eval(&sx[0], &BTreeMap::new()).is_err()), "i128 overflow is an error, not a panic");
}

/// Track 3 P2: a negative `Decimal` literal factor stays a literal `(- d)` (the encoder does not
/// name it with a `define-fun`), so `x * (-0.05)` is linear whether the rate is inline or
/// let-bound: it encodes in `LIA` and Z3 proves its overflow check and both `ensures`.
const NEG_RATE: &str = "function rebate(units: Int32) returns Decimal\n requires units >= 0 and units <= 1000000\n ensures result <= 0\n ensures result >= -50000\n let rate: Decimal = -0.05\n return (units as Decimal) * rate\nend\n\
function rebateInline(units: Int32) returns Decimal\n requires units >= 0 and units <= 1000000\n ensures result <= 0\n ensures result >= -50000\n return (units as Decimal) * (-0.05)\nend\n";

#[test]
fn negative_literal_factors_stay_linear_and_prove() {
    let fir = common::fir_of(NEG_RATE);
    let z3 = detect_solver(SolverKind::Z3);
    let mut worker = z3.as_ref().map(|info| SolverWorker::new(process_spawner(info), info.kind.preamble(), Duration::from_secs(20)));
    for owner in ["rebate", "rebateInline"] {
        let queries = encode_owner(&fir, owner, &LiaDialect, EncoderBugs::default()).unwrap_or_else(|e| panic!("{owner}: `x * (-0.05)` is linear: {e}"));
        assert_eq!(queries.len(), 3, "{owner}: the overflow check and two `ensures`");
        for q in &queries {
            if let Some(w) = worker.as_mut() {
                assert_eq!(w.check(q), SolverAnswer::Unsat, "{}", q.obligation);
            }
        }
    }
    if z3.is_none() {
        eprintln!("skipping live solver: no z3");
    }
}

/// Track 3 NIT: with Z3 configured, a `Decimal` owner that `LIA` cannot encode either (a product of
/// two variables) reports the `LIA` reason, not the bit-vector dialect's "needs Z3".
#[test]
fn nonlinear_decimal_reports_the_lia_reason() {
    let Some(info) = detect_solver(SolverKind::Z3) else {
        eprintln!("skipping live solver: no z3");
        return;
    };
    let fir = common::fir_of("function area(x: Decimal, y: Decimal) returns Decimal\n return x * y\nend\n");
    let engine = SmtEngine { kind: info.kind, spawner: process_spawner(&info), preamble: info.kind.preamble() };
    let opts = ProveOptions { smt: Some(SmtConfig { engines: vec![engine], jobs: 1, timeout: Duration::from_secs(20), bugs: EncoderBugs::default() }), ..ProveOptions::default() };
    let text = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &opts).render_human();
    assert!(text.contains("not SMT-encodable in LIA: ") && text.contains("is not linear-integer arithmetic"), "{text}");
    assert!(!text.contains(DEC_NEEDS_LIA), "{text}");
}
