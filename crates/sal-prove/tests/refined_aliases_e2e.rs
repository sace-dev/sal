//! End-to-end `sal-prove` tests over real parsed & type-checked `Item::TypeAlias` refined
//! bounded integers (`UInt24`, `Int24`, `UInt48`, `Port`) AND real parsed `default` /
//! `target(X)` multi-body override functions.

mod common;

use sal_core::TargetId;
use sal_prove::smt::EncoderBugs;
use sal_prove::smt::pool::{SolverChoice, SolverKind, detect_solver, plan_solvers, process_spawner};
use sal_prove::{
    ObligationVerdict, ProveOptions, SmtConfig, SmtEngine, collect_refined_type_aliases, prove_module_all_targets,
    prove_module_with_refinements,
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

#[test]
fn refined_type_aliases_prove_valid_and_refute_violations_end_to_end() {
    let src = "\
type UInt24 = UInt32 where self <= 16777215
type Int24 = Int32 where self >= -8388608 and self <= 8388607
type UInt48 = UInt64 where self <= 281474976710655
type Port = UInt16 where self >= 1 and self <= 65535

function addU24(a: UInt24, b: UInt24) returns UInt32
  ensures result <= 33554430
  return a + b
end

function addI24(a: Int24, b: Int24) returns Int32
  ensures result >= -16777216 and result <= 16777214
  return a + b
end

function addU48(a: UInt48, b: UInt48) returns UInt64
  ensures result <= 562949953421310
  return a + b
end

function validPort(p: Port) returns Port
  requires p < 65535
  return p + 1
end

function brokenPort(p: Port) returns Port
  return p - 1
end

function brokenU24(a: UInt24) returns UInt24
  return a + 1
end
";
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check failed: {:?}", e.diagnostics);
    }
    let specs = collect_refined_type_aliases(&module);
    for name in ["UInt24", "Int24", "UInt48", "Port"] {
        assert!(specs.contains_key(name), "missing alias `{name}`");
    }

    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else {
        return;
    };
    let report = prove_module_with_refinements(&module, None, &z3_opts()).expect("prove");

    for ok_fn in ["addU24", "addI24", "addU48", "validPort"] {
        let obs: Vec<_> = report.results.iter().filter(|r| r.obligation.owner == ok_fn).collect();
        assert!(!obs.is_empty(), "expected obligations for `{ok_fn}`");
        for ob in obs {
            assert!(
                matches!(ob.verdict, ObligationVerdict::Proved(_)),
                "expected `{}` proved, got {:?}",
                ob.obligation.id(),
                ob.verdict
            );
        }
    }
    for bad_fn in ["brokenPort", "brokenU24"] {
        let refuted = report.results.iter().any(|r| r.obligation.owner == bad_fn && r.verdict.is_refuted());
        assert!(refuted, "expected `{bad_fn}` to be refuted by return refinement predicate");
    }
}

#[test]
fn parsed_ast_target_overrides_prove_all_valid_and_refute_any_bad_override() {
    let valid_src = "\
type Port = UInt16 where self >= 1 and self <= 65535

function nextPort(p: Port) returns Port
  requires p < 65535
default
  return p + 1
target(c)
  return 1 + p
target(rust)
  let step: UInt16 = 1
  return p + step
end
";
    let buggy_src = "\
type Port = UInt16 where self >= 1 and self <= 65535

function nextPort(p: Port) returns Port
  requires p < 65535
default
  return p + 1
target(c)
  return 1 + p
target(wgsl)
  return p - 1
end
";
    let valid_mod = sal_core::parse_module(valid_src).unwrap_or_else(|e| panic!("parse valid: {e}"));
    if let Err(e) = sal_core::check_module(&valid_mod) {
        panic!("check valid failed: {:?}", e.diagnostics);
    }
    let buggy_mod = sal_core::parse_module(buggy_src).unwrap_or_else(|e| panic!("parse buggy: {e}"));
    if let Err(e) = sal_core::check_module(&buggy_mod) {
        panic!("check buggy failed: {:?}", e.diagnostics);
    }

    let Some(_) = common::require_solver_or_skip(SolverKind::Z3) else {
        return;
    };

    let (_ok_rep, ok_summaries) = prove_module_all_targets(&valid_mod, None, &z3_opts()).expect("prove valid");
    assert_eq!(ok_summaries.len(), 1);
    assert!(ok_summaries[0].all_proved(), "all valid target overrides must prove: {:?}", ok_summaries[0]);
    assert!(!ok_summaries[0].any_refuted());

    let (_bad_rep, bad_summaries) = prove_module_all_targets(&buggy_mod, None, &z3_opts()).expect("prove buggy");
    assert_eq!(bad_summaries.len(), 1);
    let s = &bad_summaries[0];
    assert!(s.any_refuted(), "buggy WGSL target override MUST fail verification");
    assert!(!s.all_proved());
    assert_eq!(s.failing_targets(), vec![Some(TargetId::Wgsl)]);
    assert!(s.variants[0].is_fully_proved(), "default body should still prove");
    assert!(s.variants[1].is_fully_proved(), "C11 override should still prove");
}
