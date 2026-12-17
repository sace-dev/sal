//! `FIR` 3.3 recursive ADTs in the prover: the reference interpreter runs structural recursion
//! over erased `Own<T>` trees exactly (the `x = Zero` move dead-store included), while every SMT
//! dialect fails closed on an owner reaching a recursive record / choice or a recursive call
//! cycle (`RECURSION_NEEDS_LEAN`: no stack overflow from an infinite flat layout, and no `smt`
//! proof from assuming a recursive callee's own `ensures`), so `sal prove` reports it unknown.

mod common;

use sal_core::IntWidth;
use sal_prove::interp::{FirVal, Interp};
use sal_prove::smt::diffcheck::differential_check;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::encode_lia::LiaDialect;
use sal_prove::smt::pool::SolverKind;
use sal_prove::smt::worker::Spawner;
use sal_prove::smt::{Dialect, EncoderBugs, RECURSION_NEEDS_LEAN};
use sal_prove::smt::vc::encode_owner;
use sal_prove::{ObligationVerdict, ProveInput, ProveOptions, SmtConfig, SmtEngine, TrustLevel, prove_module};
use std::time::Duration;

const SRC: &str = r"choice PTree
  Leaf
  Node(left: Own<PTree>, right: Own<PTree>, key: Int, val: Int)
end
choice Expr
  Lit(v: Int)
  Neg(e: Own<Expr>)
  Add(a: Own<Expr>, b: Own<Expr>)
end
function size(t: PTree) returns Int
  ensures result >= 0
  return match t
    case Leaf
      0
    case Node(left, right, key, val)
      1 + size(unbox(left)) + size(unbox(right))
  end
end
function insertAt(take l: PTree, take r: PTree, key: Int, val: Int, k: Int, v: Int) returns PTree effects [alloc]
  if k == key
    return Node(left: own(l), right: own(r), key: key, val: v)
  end
  if k < key
    return Node(left: own(insert(take l, k, v)), right: own(r), key: key, val: val)
  end
  return Node(left: own(l), right: own(insert(take r, k, v)), key: key, val: val)
end
function insert(take t: PTree, k: Int, v: Int) returns PTree effects [alloc]
  return match t
    case Leaf
      Node(left: own(Leaf), right: own(Leaf), key: k, val: v)
    case Node(left, right, key, val)
      insertAt(take unbox(take left), take unbox(take right), key, val, k, v)
  end
end
function eval(e: Expr) returns Int
  return match e
    case Lit(v)
      v
    case Neg(x)
      0 - eval(unbox(x))
    case Add(a, b)
      eval(unbox(a)) + eval(unbox(b))
  end
end
function down(n: Int) returns Int
  requires n >= 0
  ensures result == 0
  if n == 0
    return 0
  end
  return down(n - 1)
end
function callsDown(n: Int) returns Int
  requires n >= 0 and n < 100
  return down(n) + 1
end
function inc(x: Int) returns Int
  requires x < 100
  return x + 1
end
";

const RECURSIVE: [&str; 6] = ["size", "insertAt", "insert", "eval", "down", "callsDown"];

fn int(v: i128) -> FirVal {
    FirVal::Int(v, IntWidth::Int64)
}

fn leaf() -> FirVal {
    FirVal::Choice("PTree".to_string(), 0, Vec::new())
}

fn node(l: FirVal, r: FirVal, key: i128, val: i128) -> FirVal {
    FirVal::Choice("PTree".to_string(), 1, vec![l, r, int(key), int(val)])
}

#[test]
fn interpreter_runs_structural_recursion_over_erased_boxes() {
    let fir = common::fir_of(SRC);
    let mut it = Interp::new(&fir);
    let t = it.call("insert", vec![leaf(), int(5), int(50)]).expect("insert into a leaf");
    assert_eq!(t, node(leaf(), leaf(), 5, 50));
    let t = it.call("insert", vec![t, int(2), int(20)]).expect("insert left");
    let t = it.call("insert", vec![t, int(9), int(90)]).expect("insert right");
    assert_eq!(t, node(node(leaf(), leaf(), 2, 20), node(leaf(), leaf(), 9, 90), 5, 50));
    let t = it.call("insert", vec![t, int(9), int(99)]).expect("overwrite");
    assert_eq!(it.call("size", vec![t]), Ok(int(3)));
    let lit = |v: i128| FirVal::Choice("Expr".to_string(), 0, vec![int(v)]);
    let neg = |e: FirVal| FirVal::Choice("Expr".to_string(), 1, vec![e]);
    let add = |a: FirVal, b: FirVal| FirVal::Choice("Expr".to_string(), 2, vec![a, b]);
    assert_eq!(it.call("eval", vec![add(lit(40), neg(add(lit(-3), lit(1))))]), Ok(int(42)));
}

#[test]
fn every_dialect_fails_closed_on_recursion() {
    let fir = common::fir_of(SRC);
    let dialects: [&dyn Dialect; 2] = [&BvDialect, &LiaDialect];
    for owner in RECURSIVE {
        for d in dialects {
            let err = encode_owner(&fir, owner, d, EncoderBugs::default()).expect_err("recursion is not SMT-encodable");
            assert!(err.starts_with(RECURSION_NEEDS_LEAN), "{owner}: {err}");
        }
        let diff = differential_check(&fir, owner, &LiaDialect, EncoderBugs::default(), &[]);
        assert!(diff.is_err_and(|e| e.contains(RECURSION_NEEDS_LEAN)), "{owner}: the differential check fails closed too");
    }
    assert!(encode_owner(&fir, "inc", &BvDialect, EncoderBugs::default()).is_ok_and(|q| !q.is_empty()), "a scalar owner still encodes");
}

#[test]
fn prove_reports_recursive_owners_unknown_never_smt_proved() {
    let fir = common::fir_of(SRC);
    let spawner: Spawner = std::sync::Arc::new(|| Err("no solver in this test".to_string()));
    let engine = SmtEngine { kind: SolverKind::Z3, spawner, preamble: String::new() };
    let smt = SmtConfig { engines: vec![engine], jobs: 1, timeout: Duration::from_secs(5), bugs: EncoderBugs::default() };
    let opts = ProveOptions { smt: Some(smt), ..ProveOptions::default() };
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &opts);
    let mut failed_closed = std::collections::BTreeSet::new();
    for r in report.results.iter().filter(|r| RECURSIVE.contains(&r.obligation.owner.as_str())) {
        match &r.verdict {
            ObligationVerdict::Unknown(why) if why.starts_with("not SMT-encodable: ") && why.contains(RECURSION_NEEDS_LEAN) => {
                failed_closed.insert(r.obligation.owner.as_str());
            }
            ObligationVerdict::Proved(TrustLevel::Tier0) => {}
            other => panic!("{} {:?}: {other:?}", r.obligation.owner, r.obligation.site),
        }
    }
    for owner in ["size", "eval", "down", "callsDown"] {
        assert!(failed_closed.contains(owner), "{owner} has an open obligation that must fail closed: {:?}", report.results);
    }
    assert!(report.soundness_errors.is_empty(), "{:?}", report.soundness_errors);
}
