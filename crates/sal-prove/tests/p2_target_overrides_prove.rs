mod common;

use sal_core::{TargetId, check_module, check_module_native_owned, parse_module};
use sal_mir::fir::lower_spec_to_fir;
use sal_mir::spec::lower_module_to_spec_mir;
use sal_prove::smt::EncoderBugs;
use sal_prove::smt::pool::{SolverChoice, SolverKind, detect_solver, plan_solvers, process_spawner};
use sal_prove::{
    ObligationVerdict, ProveInput, ProveOptions, SmtConfig, SmtEngine, enumerate_obligations,
    prove_module, prove_module_all_targets,
};
use std::time::Duration;

fn prove_opts_auto() -> ProveOptions {
    // Fail closed: the SMT-only assertions below run only when a solver is configured.
    let _ = common::require_any_solver_or_skip(&[SolverKind::Bitwuzla, SolverKind::Z3]);
    let plan = plan_solvers(SolverChoice::Auto, &detect_solver);
    let engines: Vec<SmtEngine> = plan
        .engines
        .iter()
        .map(|i| SmtEngine { kind: i.kind, spawner: process_spawner(i), preamble: i.kind.preamble() })
        .collect();
    let smt = (!engines.is_empty()).then(|| SmtConfig {
        engines,
        jobs: 2,
        timeout: Duration::from_secs(10),
        bugs: EncoderBugs::default(),
    });
    ProveOptions { smt, ..ProveOptions::default() }
}

#[test]
fn prover_verifies_default_and_all_target_override_bodies() {
    let src = "\
function targetTag(x: UInt32) returns UInt32
  effects none
  requires x <= 1000
  ensures result >= x and result <= x + 100
default
  return x + 1
target(native)
  return x + 2
target(wasm)
  return x + 3
target(c)
  return x + 4
end
";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let opts = prove_opts_auto();

    for entries in [None, Some(["targetTag"].as_slice())] {
        let spec = lower_module_to_spec_mir(&module, entries).expect("spec MIR");
        let fir = lower_spec_to_fir(&spec).expect("FIR");
        let obligations = enumerate_obligations(&fir);
        for owner in [
            "targetTag",
            "targetTag#target_native",
            "targetTag#target_wasm",
            "targetTag#target_c",
        ] {
            assert!(
                obligations.iter().any(|o| o.owner == owner),
                "missing proof obligations for `{owner}` (entries={entries:?})"
            );
        }

        let report = prove_module(
            ProveInput { fir: &fir, skipped: &[], laws: &[] },
            None,
            &opts,
        );
        let counts = report.counts();
        assert_eq!(counts.refuted, 0, "unexpected refutation: {:?}", report.results);
        let proved_total: usize = counts.proved.values().sum();
        assert!(proved_total >= 8, "expected proved safety obligations for all 4 bodies, got {proved_total}");
        if opts.smt.is_some() {
            assert_eq!(counts.unknown, 0, "expected SMT to prove all ensures across overrides: {:?}", report.results);
        }
    }
}

#[test]
fn prover_catches_contract_violating_target_override() {
    let src = "\
function bounded(x: UInt32) returns UInt32
  effects none
  requires x <= 100
  ensures result <= 110
default
  return x + 5
target(wasm)
  return x + 500
end
";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let opts = prove_opts_auto();

    let spec = lower_module_to_spec_mir(&module, Some(&["bounded"])).expect("spec MIR");
    let fir = lower_spec_to_fir(&spec).expect("FIR");
    let report = prove_module(
        ProveInput { fir: &fir, skipped: &[], laws: &[] },
        None,
        &opts,
    );

    if opts.smt.is_some() {
        let default_unproved = report
            .results
            .iter()
            .filter(|r| r.obligation.owner == "bounded" && r.verdict.proved_at().is_none())
            .count();
        let wasm_refuted = report
            .results
            .iter()
            .filter(|r| {
                r.obligation.owner == "bounded#target_wasm"
                    && matches!(r.verdict, ObligationVerdict::Refuted { .. })
            })
            .count();
        assert_eq!(default_unproved, 0, "valid default body must prove cleanly: {:?}", report.results);
        assert!(wasm_refuted > 0, "contract-violating target(wasm) body must be refuted: {:?}", report.results);
    } else {
        let wasm_unproved = report
            .results
            .iter()
            .filter(|r| r.obligation.owner == "bounded#target_wasm" && r.verdict.proved_at().is_none())
            .count();
        assert!(wasm_unproved > 0, "contract-violating target(wasm) body must NOT prove");
    }
}

#[test]
fn c2_user_fn_named_foo_target_wasm_cannot_suppress_broken_override() {
    let src = "\
function foo(x: UInt32) returns UInt32
  effects none
  requires x <= 100
  ensures result <= 110
default
  return x + 1
target(wasm)
  return x + 500
end

function foo__target_wasm(x: UInt32) returns UInt32
  effects none
  requires x <= 100
  ensures result <= 110
  return x + 1
end
";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let opts = prove_opts_auto();
    let (report, summaries) = prove_module_all_targets(&module, None, &opts).expect("prove");
    assert!(
        report.results.iter().any(|r| r.obligation.owner == "foo#target_wasm"),
        "expected non-colliding `foo#target_wasm` companion obligations: {:?}",
        report.results
    );
    let summary = summaries.iter().find(|s| s.base_fn == "foo").expect("foo summary");
    assert!(!summary.all_proved(), "broken wasm override MUST NOT prove despite user fn `foo__target_wasm`");
    if opts.smt.is_some() {
        assert!(summary.any_refuted(), "expected broken wasm override refuted: {summary:?}");
        assert_eq!(summary.failing_targets(), vec![Some(TargetId::Wasm)]);
    }
}

#[test]
fn c3_entry_tree_shaking_includes_transitive_callee_target_overrides() {
    let src = "\
function leaf(x: UInt32) returns UInt32
  effects none
  requires x <= 50
  ensures result <= 60
default
  return x + 1
target(wasm)
  return x + 900
end

function entryFn(x: UInt32) returns UInt32
  effects none
  requires x <= 50
  ensures result <= 60
  return leaf(x)
end
";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let opts = prove_opts_auto();

    let spec = lower_module_to_spec_mir(&module, Some(&["entryFn"])).expect("spec MIR");
    assert!(
        spec.mir.function("leaf#target_wasm").is_some(),
        "C3: transitive callee override `leaf#target_wasm` must be kept under --entry entryFn"
    );
    let fir = lower_spec_to_fir(&spec).expect("FIR");
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &opts);
    let wasm_unproved = report
        .results
        .iter()
        .filter(|r| r.obligation.owner == "leaf#target_wasm" && r.verdict.proved_at().is_none())
        .count();
    assert!(wasm_unproved > 0, "C3: broken transitive callee override must be checked and fail");
    if opts.smt.is_some() {
        assert!(
            report.results.iter().any(|r| {
                r.obligation.owner == "leaf#target_wasm" && matches!(r.verdict, ObligationVerdict::Refuted { .. })
            }),
            "C3: broken transitive callee override must be refuted: {:?}",
            report.results
        );
    }
}

#[test]
fn c4_namespaced_resolved_override_avoids_double_qualify_and_skipped_is_not_fully_proved() {
    let src = "\
namespace math
public function clamp10(x: UInt32) returns UInt32
  effects none
  requires x <= 10
  ensures result <= 20
default
  return x + 5
target(wasm)
  return x + 500
end
end
";
    let raw = parse_module(src).expect("parse");
    let resolved = check_module_native_owned(raw).expect("check resolved");
    let opts = prove_opts_auto();

    // Verify both pre-resolved and unresolved modules produce `math::clamp10#target_wasm` (never `math::math::clamp10`).
    let (report, summaries) = prove_module_all_targets(&resolved, Some(&["math::clamp10"]), &opts).expect("prove");
    assert!(
        report.results.iter().any(|r| r.obligation.owner == "math::clamp10#target_wasm"),
        "expected `math::clamp10#target_wasm`, got: {:?}",
        report.results.iter().map(|r| &r.obligation.owner).collect::<Vec<_>>()
    );
    assert!(
        report.results.iter().all(|r| !r.obligation.owner.contains("math::math::")),
        "double-qualified owner detected!"
    );
    let s = summaries.iter().find(|s| s.base_fn == "math::clamp10").expect("math::clamp10 summary");
    assert!(!s.all_proved());
    if opts.smt.is_some() {
        assert!(s.any_refuted(), "expected math::clamp10#target_wasm refuted: {s:?}");
    }

    // Skipped (e.g. effectful) override MUST set `skipped = true` and `is_fully_proved() == false`.
    let eff_src = "\
function logVal(x: UInt32) returns UInt32
  effects [log]
  ensures result == x
default
  return x
target(wasm)
  return x
end
";
    let eff_mod = parse_module(eff_src).expect("parse effectful");
    check_module(&eff_mod).expect("check effectful");
    let (_, eff_summaries) = prove_module_all_targets(&eff_mod, None, &opts).expect("prove effectful");
    let es = eff_summaries.iter().find(|s| s.base_fn == "logVal").expect("logVal summary");
    assert!(es.variants.iter().all(|v| v.skipped), "expected all effectful variants marked skipped: {es:?}");
    assert!(!es.all_proved(), "skipped variants MUST NOT report all_proved() == true");
}

#[test]
fn c1_smt_never_inlines_target_overridden_callee_without_contract() {
    // Exploit: `divisor` returns 2 in `default` and 0 in `target(wasm)` with NO `ensures`.
    // Inlining `default` would falsely prove `100 / divisor()` cannot divide by zero!
    let exploit_src = "\
function divisor() returns Int
  effects none
default
  return 2
target(wasm)
  return 0
end

function caller(n: Int) returns Int
  effects none
  requires n >= 0 and n <= 100
  return n / divisor()
end
";
    let m = parse_module(exploit_src).expect("parse exploit");
    check_module(&m).expect("check exploit");
    let opts = prove_opts_auto();
    let spec = lower_module_to_spec_mir(&m, None).expect("spec MIR");
    let fir = lower_spec_to_fir(&spec).expect("FIR");
    assert!(fir.fn_has_target_overrides("divisor"), "divisor must be flagged as target-overridden");
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &opts);
    let caller_unproved = report
        .results
        .iter()
        .filter(|r| r.obligation.owner == "caller" && r.verdict.proved_at().is_none())
        .count();
    assert!(
        caller_unproved > 0,
        "C1 exploit: caller dividing by contract-free overridden `divisor()` MUST NOT prove! results: {:?}",
        report.results
    );

    // With explicit `ensures result != 0`, `divisor#target_wasm` is refuted while modular `caller` proves.
    let contracted_src = "\
function divisor() returns Int
  effects none
  ensures result != 0
default
  return 2
target(wasm)
  return 0
end

function caller(n: Int) returns Int
  effects none
  requires n >= 0 and n <= 100
  return n / divisor()
end
";
    let cm = parse_module(contracted_src).expect("parse contracted");
    check_module(&cm).expect("check contracted");
    let (creport, csummaries) = prove_module_all_targets(&cm, None, &opts).expect("prove contracted");
    let ds = csummaries.iter().find(|s| s.base_fn == "divisor").expect("divisor summary");
    assert!(!ds.all_proved(), "broken wasm override violating `result != 0` must not prove");
    if opts.smt.is_some() {
        assert!(ds.any_refuted(), "expected divisor#target_wasm refuted: {ds:?}");
        let caller_proved_all = creport
            .results
            .iter()
            .filter(|r| r.obligation.owner == "caller")
            .all(|r| r.verdict.proved_at().is_some());
        assert!(caller_proved_all, "caller should prove modularly from divisor ensures: {:?}", creport.results);
    }
}
