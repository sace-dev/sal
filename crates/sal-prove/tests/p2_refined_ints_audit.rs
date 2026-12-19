mod common;

use sal_core::ast::{BinOp, ContractClause, Expr, Item, Span};
use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;
use sal_prove::smt::EncoderBugs;
use sal_prove::smt::pool::{SolverChoice, SolverKind, detect_solver, plan_solvers, process_spawner};
use sal_prove::{
    ObligationVerdict, ProveOptions, SmtConfig, SmtEngine, collect_refined_type_aliases,
    extract_refined_interval, lower_refined_module_contracts, prove_module_with_refinements,
    substitute_self,
};
use std::time::Duration;

fn z3_opts() -> ProveOptions {
    let plan = plan_solvers(SolverChoice::Auto, &detect_solver);
    let engines: Vec<SmtEngine> = plan
        .engines
        .iter()
        .map(|i| SmtEngine { kind: i.kind, spawner: process_spawner(i), preamble: i.kind.preamble() })
        .collect();
    let smt = (!engines.is_empty()).then(|| SmtConfig {
        engines,
        jobs: 1,
        timeout: Duration::from_secs(5),
        bugs: EncoderBugs::default(),
    });
    ProveOptions { smt, ..ProveOptions::default() }
}

fn check_parse(src: &str) -> sal_core::ast::Module {
    let m = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = sal_core::check_module(&m) {
        panic!("check failed: {:?}\n{src}", e.diagnostics);
    }
    m
}

#[test]
fn c2_edit_param_gets_both_requires_and_ensures_and_refutes_violation() {
    let m = check_parse(
        "\
type Port = UInt16 where self >= 1 and self <= 65535

function validEdit(edit p: Port) returns Unit do
  p = 443
end

function brokenEdit(edit p: Port) returns Unit do
  p = p - 1
end
",
    );
    let lowered = lower_refined_module_contracts(&m);
    for name in ["validEdit", "brokenEdit"] {
        let f = lowered.items.iter().find_map(|i| match i {
            Item::Fn(f) if f.sig.name == name => Some(f),
            _ => None,
        }).expect("fn");
        let has_req = f.contracts.iter().any(|c| matches!(c, ContractClause::Requires(..)));
        let has_ens = f.contracts.iter().any(|c| matches!(c, ContractClause::Ensures(..)));
        assert!(has_req && has_ens, "`{name}` must have BOTH requires and ensures for `edit p: Port`");
    }

    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else { return };
    let report = prove_module_with_refinements(&m, None, &z3_opts()).expect("prove");
    let valid_obs: Vec<_> = report.results.iter().filter(|r| r.obligation.owner == "validEdit").collect();
    assert!(!valid_obs.is_empty());
    assert!(valid_obs.iter().all(|r| matches!(r.verdict, ObligationVerdict::Proved(_))), "validEdit: {valid_obs:?}");
    assert!(
        report.results.iter().any(|r| r.obligation.owner == "brokenEdit" && r.verdict.is_refuted()),
        "brokenEdit must be refuted by edit post-state ensures"
    );
}

#[test]
fn c3_chained_and_unrefined_aliases_conjoin_ancestor_predicates() {
    let m = check_parse(
        "\
type Port = UInt16 where self >= 1 and self <= 65535
type EvenPort = Port where self % 2 == 0
type MyEvenPort = EvenPort

function badZero(x: UInt16) returns MyEvenPort
  requires x == 0
  return x
end

function goodPort(p: MyEvenPort) returns UInt16
  ensures result >= 1 and result % 2 == 0
  return p
end
",
    );
    let specs = collect_refined_type_aliases(&m);
    assert!(specs.contains_key("MyEvenPort"), "unrefined alias of refined alias must be collected");
    let pred_str = sal_core::parser::format_expr(&specs["MyEvenPort"].predicate);
    assert!(pred_str.contains("self >= 1") && pred_str.contains("self % 2 == 0"), "missing ancestor pred: {pred_str}");

    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else { return };
    let report = prove_module_with_refinements(&m, None, &z3_opts()).expect("prove");
    assert!(
        report.results.iter().any(|r| r.obligation.owner == "badZero" && r.verdict.is_refuted()),
        "badZero (0 % 2 == 0, violates ancestor Port >= 1) MUST be refuted"
    );
    let good_obs: Vec<_> = report.results.iter().filter(|r| r.obligation.owner == "goodPort").collect();
    assert!(!good_obs.is_empty());
    assert!(good_obs.iter().all(|r| matches!(r.verdict, ObligationVerdict::Proved(_))), "goodPort: {good_obs:?}");
}

#[test]
fn h1_nested_option_and_result_refined_types_prove_and_refute() {
    let m = check_parse(
        "\
type Port = UInt16 where self >= 1 and self <= 65535
type UInt24 = UInt32 where self <= 16777215

function validOpt(p: Port) returns Option<Port> do
  return Some(p)
end

function badOpt(raw: UInt16) returns Option<Port> do
  return Some(raw)
end

function validRes(raw: UInt32) returns Result<UInt24, Int> do
  if raw <= 16777215
    return Ok(raw)
  else
    return Err(1)
  end
end

function badRes(raw: UInt32) returns Result<UInt24, Int> do
  return Ok(raw)
end
",
    );
    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else { return };
    let report = prove_module_with_refinements(&m, None, &z3_opts()).expect("prove");
    for ok_fn in ["validOpt", "validRes"] {
        let obs: Vec<_> = report.results.iter().filter(|r| r.obligation.owner == ok_fn).collect();
        assert!(!obs.is_empty(), "expected obligations for {ok_fn}");
        assert!(obs.iter().all(|r| matches!(r.verdict, ObligationVerdict::Proved(_))), "{ok_fn}: {obs:?}");
    }
    for bad_fn in ["badOpt", "badRes"] {
        assert!(
            report.results.iter().any(|r| r.obligation.owner == bad_fn && r.verdict.is_refuted()),
            "{bad_fn} must be refuted"
        );
    }
}

#[test]
fn h2_namespaced_aliases_with_same_bare_name_never_collide() {
    let m = check_parse(
        "\
namespace a
  public type Num = UInt16 where self >= 100 and self <= 200
  public function okA(x: Num) returns UInt16
    ensures result >= 100
    return x
  end
end

namespace b
  public type Num = UInt16 where self <= 10
  public function okB(x: Num) returns UInt16
    ensures result <= 10
    return x
  end
end
",
    );
    let specs = collect_refined_type_aliases(&m);
    assert!(specs.contains_key("a::Num"));
    assert!(specs.contains_key("b::Num"));
    assert!(!specs.contains_key("Num"), "bare colliding key `Num` must NEVER be inserted");

    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else { return };
    let report = prove_module_with_refinements(&m, None, &z3_opts()).expect("prove");
    for ok_fn in ["a::okA", "b::okB"] {
        let obs: Vec<_> = report.results.iter().filter(|r| r.obligation.owner == ok_fn).collect();
        assert!(!obs.is_empty(), "expected obligations for {ok_fn}");
        assert!(obs.iter().all(|r| matches!(r.verdict, ObligationVerdict::Proved(_))), "{ok_fn}: {obs:?}");
    }
}

#[test]
fn m1_and_m2_capture_avoiding_subst_and_u128_wide_interval() {
    // M2: UInt128 `self > i128::MAX` must NOT overflow to None
    let sp = Span::new(0, 0);
    let pred = Expr::Binary {
        op: BinOp::Gt,
        lhs: Box::new(Expr::Var("self".to_string(), sp)),
        rhs: Box::new(Expr::IntLit(i128::MAX, sp)),
        span: sp,
    };
    let iv = extract_refined_interval(&pred, IntWidth::UInt128).expect("non-empty U128 upper half");
    assert_eq!(iv.lo, WideInt::from(i128::MAX) + WideInt::ONE);
    assert_eq!(iv.hi, WideInt::from(u128::MAX));

    // M1: substitute_self avoids capture
    let m = sal_core::parse_module(
        "function f() returns Bool do return if true\n let x: Int = 0\n self > x\n else\n true\n end end\n",
    )
    .expect("parse");
    let Item::Fn(func) = &m.items[0] else { panic!("fn") };
    let sal_core::ast::Stmt::Return { value: Some(expr), .. } = &func.body[0] else { panic!("ret") };
    let out = substitute_self(expr, &Expr::Var("x".to_string(), sp));
    let printed = sal_core::parser::format_expr(&out);
    assert!(!printed.contains("x > x"), "capture bug: {printed}");
}
