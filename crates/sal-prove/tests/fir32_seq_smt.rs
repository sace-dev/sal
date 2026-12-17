//! `FIR` 3.2 sequences in the SMT layer: the linear-integer encoding of `List` / `Bytes` /
//! `String` (length, read, write, push, slice, `==`) agrees with the `FIR` interpreter on
//! concrete sequences, the interpreter carries an in-place update out of a branch and through
//! a loop, the bit-vector dialect fails closed (so sequence owners go to Z3 alone, `Smt1`), and
//! Z3 proves a byte-codec kernel while refuting planted bugs with replayed counterexamples.

mod common;

use sal_core::IntWidth;
use sal_prove::interp::{FirVal, Interp, Stop};
use sal_prove::smt::diffcheck::differential_check;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::encode_lia::LiaDialect;
use sal_prove::smt::pool::{SolverKind, detect_solver, process_spawner};
use sal_prove::smt::vc::encode_owner;
use sal_prove::smt::{EncoderBugs, SEQ_NEEDS_LIA};
use sal_prove::{ObligationVerdict, ProveInput, ProveOptions, SmtConfig, SmtEngine, TrustLevel, prove_module};
use std::time::Duration;

const SRC: &str = r#"
function decodeU16BE(b: Bytes, at: Int) returns Int
 requires at >= 0 and at <= bytesLength(b) - 2
 ensures result >= 0 and result <= 65535
 return (bytesGet(b, at) as Int) * 256 + (bytesGet(b, at + 1) as Int)
end

function header(b: Bytes) returns Bytes effects [alloc]
 requires bytesLength(b) >= 2
 ensures bytesLength(result) == 2
 return bytesSlice(b, 0, 2)
end

function patch(edit xs: List<Int>, i: Int, v: Int) returns Bool effects [alloc]
 requires i >= 0 and i < listLength(xs)
 ensures listGet(xs, i) == v and listLength(xs) == old(listLength(xs))
 return listSet(xs, i, v)
end

function pushIf(edit xs: List<Int>, c: Bool, v: Int) returns Int effects [alloc]
 requires listLength(xs) < 1000000
 ensures (not c) or listLength(xs) == old(listLength(xs)) + 1
 if c
   listPush(xs, v)
 end
 return listLength(xs)
end

function isNull(s: String) returns Bool
 ensures not result or stringLength(s) == 4
 return s == "null"
end

function iota(n: Int) returns List<Int> effects [alloc]
 requires n >= 0 and n <= 1000
 var xs: List<Int> = listNew()
 for i in 0..n
   listPush(xs, i)
 end
 return xs
end
"#;

const BUGS: &str = r"
function lastBad(xs: List<Int>) returns Int
 requires listLength(xs) > 0
 return listGet(xs, listLength(xs))
end

function pushIfBad(edit xs: List<Int>, c: Bool, v: Int) returns Int effects [alloc]
 requires listLength(xs) < 1000000
 ensures listLength(xs) == old(listLength(xs))
 if c
   listPush(xs, v)
 end
 return listLength(xs)
end
";

const OWNERS: [&str; 5] = ["decodeU16BE", "header", "patch", "pushIf", "isNull"];

fn int(v: i128) -> FirVal {
    FirVal::Int(v, IntWidth::Int64)
}

fn bytes(bs: &[u8]) -> FirVal {
    FirVal::Slice(bs.iter().map(|b| FirVal::Int(i128::from(*b), IntWidth::UInt8)).collect())
}

fn ints(vs: &[i128]) -> FirVal {
    FirVal::Slice(vs.iter().map(|v| int(*v)).collect())
}

#[test]
fn bit_vector_dialect_fails_closed_on_sequences() {
    let fir = common::fir_of(SRC);
    for owner in OWNERS {
        let err = encode_owner(&fir, owner, &BvDialect, EncoderBugs::default()).expect_err("bit-vectors hold no sequence");
        assert!(err.contains(SEQ_NEEDS_LIA), "{owner}: {err}");
        assert!(!encode_owner(&fir, owner, &LiaDialect, EncoderBugs::default()).expect("LIA encodes").is_empty(), "{owner}");
    }
}

#[test]
fn lia_encoding_agrees_with_the_interpreter() {
    let fir = common::fir_of(SRC);
    let samples = [vec![], vec![0], vec![1, 2], vec![255, 0, 7], vec![9, 9, 9, 9]];
    let cases: Vec<(&str, Vec<Vec<FirVal>>)> = vec![
        ("decodeU16BE", samples.iter().flat_map(|s| (-1..4).map(|at| vec![bytes(s), int(at)])).collect()),
        ("header", samples.iter().map(|s| vec![bytes(s)]).collect()),
        ("patch", samples.iter().flat_map(|s| (-1..4).map(|i| vec![ints(&s.iter().map(|b| i128::from(*b)).collect::<Vec<_>>()), int(i), int(5)])).collect()),
        ("pushIf", samples.iter().flat_map(|s| [true, false].map(|c| vec![ints(&s.iter().map(|b| i128::from(*b)).collect::<Vec<_>>()), FirVal::Bool(c), int(3)])).collect()),
        ("isNull", [&b"null"[..], b"nul", b"nulls", b"", b"NULL"].iter().map(|s| vec![bytes(s)]).collect()),
    ];
    for (owner, inputs) in cases {
        let (bad, compared) = differential_check(&fir, owner, &LiaDialect, EncoderBugs::default(), &inputs).expect("encodes");
        assert!(bad.is_empty() && compared > 0, "{owner}: {bad:?} ({compared} compared)");
    }
}

#[test]
fn interpreter_carries_updates_through_branches_and_loops() {
    let fir = common::fir_of(SRC);
    let mut it = Interp::new(&fir);
    assert_eq!(it.call("iota", vec![int(3)]), Ok(ints(&[0, 1, 2])), "the loop carries the list");
    let grown = it.call("pushIf", vec![ints(&[4]), FirVal::Bool(true), int(7)]).expect("runs");
    assert_eq!(grown, FirVal::Tuple(vec![int(2), ints(&[4, 7])]), "the branch update joins");
    let kept = it.call("pushIf", vec![ints(&[4]), FirVal::Bool(false), int(7)]).expect("runs");
    assert_eq!(kept, FirVal::Tuple(vec![int(1), ints(&[4])]));
    assert_eq!(it.call("header", vec![bytes(&[1, 2, 3])]), Ok(bytes(&[1, 2])));
    assert!(matches!(it.call("header", vec![bytes(&[1])]), Err(Stop::Trap { .. })), "an invalid slice traps");
    assert_eq!(it.call("isNull", vec![bytes(b"null")]), Ok(FirVal::Bool(true)));
}

fn z3_options() -> Option<ProveOptions> {
    let info = detect_solver(SolverKind::Z3)?;
    let engine = SmtEngine { kind: info.kind, spawner: process_spawner(&info), preamble: info.kind.preamble() };
    let smt = SmtConfig { engines: vec![engine], jobs: 2, timeout: Duration::from_secs(20), bugs: EncoderBugs::default() };
    Some(ProveOptions { smt: Some(smt), ..ProveOptions::default() })
}

#[test]
fn z3_proves_the_kernel_and_refutes_planted_bugs() {
    let Some(opts) = z3_options() else {
        eprintln!("skipping live solver: no z3");
        return;
    };
    let fir = common::fir_of(SRC);
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &opts);
    for r in &report.results {
        let at = r.verdict.proved_at();
        assert!(matches!(at, Some(TrustLevel::Smt1 | TrustLevel::Tier0)), "{} {:?}: {:?}", r.obligation.owner, r.obligation.site, r.verdict);
    }
    assert!(report.results.iter().any(|r| r.verdict.proved_at() == Some(TrustLevel::Smt1)), "Z3 alone proves sequence goals");
    let bugs = common::fir_of(BUGS);
    let report = prove_module(ProveInput { fir: &bugs, skipped: &[], laws: &[] }, None, &opts);
    for owner in ["lastBad", "pushIfBad"] {
        let refuted = report.results.iter().filter(|r| r.obligation.owner == owner);
        let replayed: Vec<_> = refuted.filter(|r| matches!(r.verdict, ObligationVerdict::Refuted { replay_verified: true, .. })).collect();
        assert_eq!(replayed.len(), 1, "{owner}: {:?}", report.results);
    }
}
