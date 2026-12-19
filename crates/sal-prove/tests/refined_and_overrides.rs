//! Unit and solver-backed tests for refined bounded integer helpers ([`sal_prove::refined`])
//! and multi-body `target(...)` override verification ([`sal_prove::target_overrides`]).

mod common;

use sal_core::TargetId;
use sal_core::ast::{BinOp, Expr, Item, Span, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;
use sal_mir::fir::{FirCmp, FirExpr, FirLit, FirPrim, FirVar, SiteId};
use sal_prove::refined::{
    RefinedIntSpec, eval_int_const, extract_refined_interval, refined_ensures_expr, refined_predicate_to_clause,
    refined_predicate_to_fir, refined_predicate_to_smt, refined_requires_expr, refined_smt_assumptions,
    substitute_self_var,
};
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::encode_lia::LiaDialect;
use sal_prove::smt::pool::{SolverChoice, SolverKind, detect_solver, plan_solvers, process_spawner};
use sal_prove::smt::vc::SmtQuery;
use sal_prove::smt::worker::{SolverAnswer, SolverWorker};
use sal_prove::smt::{Dialect, EncoderBugs, SmtLogic};
use sal_prove::target_overrides::{TargetOverrideBody, override_synth_name, prove_module_with_overrides};
use sal_prove::{ProveOptions, SmtConfig, SmtEngine};
use std::collections::BTreeMap;
use std::time::Duration;

fn zero() -> Span {
    Span::new(0, 0)
}

fn parse_fn_body(src: &str) -> Vec<sal_core::ast::Stmt> {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}"));
    for item in module.items {
        if let Item::Fn(f) = item {
            return f.body;
        }
    }
    panic!("expected function in snippet");
}

fn lia_query(obligation: &str, script: String) -> SmtQuery {
    SmtQuery {
        obligation: obligation.to_string(),
        owner: "refined_test".to_string(),
        site: SiteId(0),
        logic: SmtLogic::Lia,
        script,
        params: vec![],
        abstracted: false,
    }
}

#[test]
fn std_refined_intervals_match_exact_bounds() {
    let builtins = RefinedIntSpec::std_builtins();
    assert_eq!(builtins.len(), 4);

    let u24 = extract_refined_interval(&builtins["UInt24"].predicate, IntWidth::UInt32).expect("UInt24 interval");
    assert_eq!((u24.lo, u24.hi), (WideInt::from(0_i128), WideInt::from(0x00FF_FFFF_i128)));

    let i24 = extract_refined_interval(&builtins["Int24"].predicate, IntWidth::Int32).expect("Int24 interval");
    assert_eq!((i24.lo, i24.hi), (WideInt::from(-8_388_608_i128), WideInt::from(8_388_607_i128)));

    let u48 = extract_refined_interval(&builtins["UInt48"].predicate, IntWidth::UInt64).expect("UInt48 interval");
    assert_eq!((u48.lo, u48.hi), (WideInt::from(0_i128), WideInt::from(0xFFFF_FFFF_FFFF_i128)));

    let port = extract_refined_interval(&builtins["Port"].predicate, IntWidth::UInt16).expect("Port interval");
    assert_eq!((port.lo, port.hi), (WideInt::from(1_i128), WideInt::from(65_535_i128)));
}

#[test]
fn custom_and_flipped_intervals_plus_contradiction_detection() {
    let flipped = Expr::Binary {
        op: BinOp::And,
        lhs: Box::new(Expr::Binary {
            op: BinOp::Lt,
            lhs: Box::new(Expr::IntLit(0, zero())),
            rhs: Box::new(Expr::Var("self".into(), zero())),
            span: zero(),
        }),
        rhs: Box::new(Expr::Binary {
            op: BinOp::Gt,
            lhs: Box::new(Expr::IntLit(100, zero())),
            rhs: Box::new(Expr::Var("self".into(), zero())),
            span: zero(),
        }),
        span: zero(),
    };
    let iv = extract_refined_interval(&flipped, IntWidth::Int32).expect("non-empty");
    assert_eq!((iv.lo, iv.hi), (WideInt::from(1_i128), WideInt::from(99_i128)));

    let even_bounded = Expr::Binary {
        op: BinOp::And,
        lhs: Box::new(Expr::Binary {
            op: BinOp::Eq,
            lhs: Box::new(Expr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(Expr::Var("self".into(), zero())),
                rhs: Box::new(Expr::IntLit(1, zero())),
                span: zero(),
            }),
            rhs: Box::new(Expr::IntLit(0, zero())),
            span: zero(),
        }),
        rhs: Box::new(Expr::Binary {
            op: BinOp::Le,
            lhs: Box::new(Expr::Var("self".into(), zero())),
            rhs: Box::new(Expr::IntLit(255, zero())),
            span: zero(),
        }),
        span: zero(),
    };
    let even_iv = extract_refined_interval(&even_bounded, IntWidth::UInt32).expect("non-empty");
    assert_eq!((even_iv.lo, even_iv.hi), (WideInt::from(0_i128), WideInt::from(255_i128)));

    let bad = Expr::Binary {
        op: BinOp::And,
        lhs: Box::new(Expr::Binary {
            op: BinOp::Ge,
            lhs: Box::new(Expr::Var("self".into(), zero())),
            rhs: Box::new(Expr::IntLit(10, zero())),
            span: zero(),
        }),
        rhs: Box::new(Expr::Binary {
            op: BinOp::Le,
            lhs: Box::new(Expr::Var("self".into(), zero())),
            rhs: Box::new(Expr::IntLit(5, zero())),
            span: zero(),
        }),
        span: zero(),
    };
    assert!(extract_refined_interval(&bad, IntWidth::Int32).is_none());

    let neg_expr = Expr::Unary { op: UnaryOp::Neg, expr: Box::new(Expr::IntLit(8_388_608, zero())), span: zero() };
    assert_eq!(eval_int_const(&neg_expr), Some(-8_388_608));
}

#[test]
fn self_substitution_produces_requires_and_ensures_expressions() {
    let spec = RefinedIntSpec::port();
    let req = refined_requires_expr(&spec, "dstPort");
    let ens = refined_ensures_expr(&spec, "result");

    let expected_req = substitute_self_var(&spec.predicate, "dstPort");
    assert_eq!(req, expected_req);

    let dbg_req = format!("{req:?}");
    let dbg_ens = format!("{ens:?}");
    assert!(dbg_req.contains("dstPort") && !dbg_req.contains("\"self\""));
    assert!(dbg_ens.contains("result") && !dbg_ens.contains("\"self\""));
}

#[test]
fn refined_predicates_lower_to_fir_and_clauses() {
    let u24 = RefinedIntSpec::uint24();
    let fir = refined_predicate_to_fir(&u24.predicate, FirVar(7), IntWidth::UInt32).expect("FIR");
    assert_eq!(
        fir,
        FirExpr::Prim {
            op: FirPrim::Cmp(FirCmp::Le, Some(IntWidth::UInt32)),
            args: vec![FirExpr::Var(FirVar(7)), FirExpr::Lit(FirLit::Int(0x00FF_FFFF, IntWidth::UInt32))],
        }
    );

    let i24 = RefinedIntSpec::int24();
    let clause = refined_predicate_to_clause(0, &i24, FirVar(1), "sample", Some(SiteId(3))).expect("clause");
    assert_eq!(clause.index, 0);
    assert_eq!(clause.site, Some(SiteId(3)));
    assert_eq!(clause.params.len(), 1);
    assert_eq!(clause.params[0].hint, "sample");
    assert!(matches!(clause.body, FirExpr::Ite { .. }));
}

#[test]
fn refined_predicates_encode_to_smt_bv_and_lia_and_prove_with_z3() {
    let builtins = RefinedIntSpec::std_builtins();
    let u24 = &builtins["UInt24"];
    let i24 = &builtins["Int24"];
    let u48 = &builtins["UInt48"];
    let port = &builtins["Port"];

    let bv_u24 = refined_predicate_to_smt(&u24.predicate, "x", IntWidth::UInt32, &BvDialect).expect("bv u24");
    assert_eq!(bv_u24, "(bvule x (_ bv16777215 32))");

    let lia_i24 = refined_predicate_to_smt(&i24.predicate, "y", IntWidth::Int32, &LiaDialect).expect("lia i24");
    assert_eq!(lia_i24, "(and (>= y (- 8388608)) (<= y 8388607))");

    let lia_assumptions = refined_smt_assumptions(&[("p".into(), port), ("t".into(), u48)], &LiaDialect).expect("lia");
    assert_eq!(lia_assumptions.len(), 2);
    assert!(lia_assumptions[0].contains("(>= p 1)"));
    assert!(lia_assumptions[1].contains("281474976710655"));

    let Some(info) = common::require_solver_or_skip(SolverKind::Z3) else {
        return;
    };
    let mut worker = SolverWorker::new(process_spawner(&info), info.kind.preamble(), Duration::from_secs(5));
    let dom_x = LiaDialect.domain("x", IntWidth::UInt32).expect("domain");
    let dom_y = LiaDialect.domain("y", IntWidth::UInt32).expect("domain");
    let rx = refined_predicate_to_smt(&u24.predicate, "x", IntWidth::UInt32, &LiaDialect).expect("rx");
    let ry = refined_predicate_to_smt(&u24.predicate, "y", IntWidth::UInt32, &LiaDialect).expect("ry");
    let u24_q = lia_query(
        "u24_add#s0",
        format!(
            "(declare-const x Int)\n(declare-const y Int)\n\
             (assert {dom_x})\n(assert {dom_y})\n(assert {rx})\n(assert {ry})\n\
             (assert (> (+ x y) 4294967295))\n"
        ),
    );
    assert_eq!(worker.check(&u24_q), SolverAnswer::Unsat, "UInt24 + UInt24 must never overflow UInt32");

    let dom_p = LiaDialect.domain("p", IntWidth::UInt16).expect("domain");
    let rp = refined_predicate_to_smt(&port.predicate, "p", IntWidth::UInt16, &LiaDialect).expect("rp");
    let port_q = lia_query(
        "port_nonzero#s0",
        format!("(declare-const p Int)\n(assert {dom_p})\n(assert {rp})\n(assert (= p 0))\n"),
    );
    assert_eq!(worker.check(&port_q), SolverAnswer::Unsat, "Port must be strictly nonzero");
}

fn prove_opts_with_z3() -> ProveOptions {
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

#[test]
fn target_overrides_all_valid_bodies_pass_contract_verification() {
    let base_src = "\
function clampByte(x: UInt32) returns UInt32
  ensures result <= 255
  if x > 255
    return 255
  end
  return x
end
";
    let c11_override_src = "\
function tmp(x: UInt32) returns UInt32
  if x <= 255
    return x
  end
  return 255
end
";
    let rust_override_src = "\
function tmp(x: UInt32) returns UInt32
  let limit: UInt32 = 255
  if x >= limit
    return limit
  end
  return x
end
";
    let module = sal_core::parse_module(base_src).expect("parse");
    sal_core::check_module(&module).expect("check");

    let mut overrides = BTreeMap::new();
    overrides.insert(
        "clampByte".to_string(),
        vec![
            TargetOverrideBody { target: TargetId::C11, body: parse_fn_body(c11_override_src) },
            TargetOverrideBody { target: TargetId::Rust, body: parse_fn_body(rust_override_src) },
        ],
    );

    let (report, summaries) =
        prove_module_with_overrides(&module, &overrides, None, &prove_opts_with_z3()).expect("prove");
    assert_eq!(summaries.len(), 1);
    let s = &summaries[0];
    assert_eq!(s.base_fn, "clampByte");
    assert_eq!(s.variants.len(), 3);
    assert!(!s.any_refuted(), "valid overrides must not be refuted: {report:?}");
    if common::require_solver_or_skip(SolverKind::Z3).is_some() {
        assert!(s.all_proved(), "all valid target overrides should be proved: {s:?}");
    }
}

#[test]
fn target_overrides_fail_if_any_target_violates_shared_contract() {
    let base_src = "\
function clampByte(x: UInt32) returns UInt32
  ensures result <= 255
  if x > 255
    return 255
  end
  return x
end
";
    let c11_ok_src = "\
function tmp(x: UInt32) returns UInt32
  if x <= 255
    return x
  end
  return 255
end
";
    let wgsl_bug_src = "\
function tmp(x: UInt32) returns UInt32
  return x
end
";
    let module = sal_core::parse_module(base_src).expect("parse");
    sal_core::check_module(&module).expect("check");

    let mut overrides = BTreeMap::new();
    overrides.insert(
        "clampByte".to_string(),
        vec![
            TargetOverrideBody { target: TargetId::C11, body: parse_fn_body(c11_ok_src) },
            TargetOverrideBody { target: TargetId::Wgsl, body: parse_fn_body(wgsl_bug_src) },
        ],
    );

    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else {
        return;
    };
    let (report, summaries) =
        prove_module_with_overrides(&module, &overrides, None, &prove_opts_with_z3()).expect("prove");
    assert_eq!(summaries.len(), 1);
    let s = &summaries[0];
    assert!(s.any_refuted(), "buggy WGSL override MUST fail verification");
    assert!(!s.all_proved());
    assert_eq!(s.failing_targets(), vec![Some(TargetId::Wgsl)]);
    assert_eq!(s.variants[0].target, None);
    assert!(s.variants[0].is_fully_proved(), "default body should still pass");
    assert_eq!(s.variants[1].target, Some(TargetId::C11));
    assert!(s.variants[1].is_fully_proved(), "valid C11 override should still pass");
    assert_eq!(s.variants[2].synth_name, override_synth_name("clampByte", TargetId::Wgsl));
    assert!(!report.results.is_empty());
}
