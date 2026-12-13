//! Per-call-site `requires` elision (`sal_native::llvm::elide_body::link_proved`): a callee
//! that keeps its `requires` check (one call site is unproved) gets an internal
//! `requires`-free clone, called exactly from the call sites whose `requires` facts are
//! `Certified`. Unproved, SMT-only and stale call sites, a clause whose own well-definedness
//! is unproved, and builds without `--entry` keep calling the checked function, which still
//! aborts on a bad argument.

mod common;

use common::range_cases::{RangeCase, RangeOutcome, range_c_harness, range_fn_ir, range_run_native};
use common::{TempDir, check_sal};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{SiteKind, lower_module_to_fir};
use sal_native::aot::link_c_harness_with_libs;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::{LlvmBuildOptions, compile_module_llvm_object};

/// `need` keeps `requires x >= 0`: `bad`'s call is never proved, `good`'s is.
const SRC: &str = "function need(x: Int) returns Int\n  requires x >= 0\n  return x - 1\nend\n\
function good(n: Int) returns Int\n  if n < 0\n    return 0\n  end\n  return need(n)\nend\n\
function bad(n: Int) returns Int\n  return need(n)\nend\n";

const ENTRIES: &[&str] = &["good", "bad"];
const CONTRACT_TRAP: &str = "call void @.sal.trap(i32 4)";
const CLONE_CALL: &str = "@\"need$proved\"(";
const CHECKED_CALL: &str = "@\"need\"(";

/// Facts certifying every site except `bad`'s call (absent) and the sites `weaken` picks
/// (`SmtChecked` only).
fn facts(module: &Module, weaken: &dyn Fn(&str, SiteKind) -> bool) -> ProvedFacts {
    let fir = lower_module_to_fir(module, None).expect("fir");
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let trust = |k: SiteKind| if weaken(&f.name, k) { FactTrust::SmtChecked } else { FactTrust::Certified };
        let sites = f.sites.iter().filter(|s| !(f.name == "bad" && s.kind == SiteKind::Requires));
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites.map(|s| (s.id, trust(s.kind))).collect() });
    }
    out
}

fn options(facts: ProvedFacts, entries: Option<&[&str]>) -> LlvmBuildOptions {
    let entries = entries.map(|e| e.iter().map(|s| (*s).to_string()).collect());
    LlvmBuildOptions { entries, proved_facts: Some(facts), ..LlvmBuildOptions::default() }
}

fn ir(module: &Module, facts: ProvedFacts, entries: Option<&[&str]>) -> (String, Vec<String>) {
    emit_module_llvm_ir_with(module, &options(facts, entries)).unwrap_or_else(|e| panic!("LLVM IR: {e}"))
}

/// `true` when `good` calls the clone (and `bad` always the checked `need`).
fn good_calls_clone(ir: &str) -> bool {
    let (good, bad) = (range_fn_ir(ir, "good"), range_fn_ir(ir, "bad"));
    let checked = if ir.contains("@\".sal.body.need\"(") { "@\".sal.body.need\"(" } else { CHECKED_CALL };
    assert!(bad.contains(checked) && !bad.contains(CLONE_CALL), "an unproved call site keeps the check:\n{bad}");
    assert!(good.contains(CLONE_CALL) != good.contains(checked), "{good}");
    good.contains(CLONE_CALL)
}

#[test]
fn certified_call_sites_call_the_requires_free_clone_and_unproved_ones_keep_the_check() {
    let module = check_sal(SRC);
    let all = facts(&module, &|_, _| false);
    let (text, report) = ir(&module, all.clone(), Some(ENTRIES));
    assert!(good_calls_clone(&text), "{text}");
    let (clone, need) = (range_fn_ir(&text, "need$proved"), range_fn_ir(&text, "need"));
    assert!(clone.starts_with("define internal") && !clone.contains(CONTRACT_TRAP) && !clone.contains("llvm.ssub.with.overflow"), "{clone}");
    assert!(need.contains(CONTRACT_TRAP), "the checked `need` still guards `bad`:\n{need}");
    assert!(report.iter().any(|l| l == "good: 0 body check(s), 1 call(s) skip proved `requires`"), "{report:?}");
    // An exported callee keeps its own check for outside callers; `good` still uses the clone.
    let (text, _) = ir(&module, all.clone(), Some(&["good", "bad", "need"]));
    assert!(good_calls_clone(&text) && range_fn_ir(&text, "need").contains(CONTRACT_TRAP), "{text}");
    if find_clang().is_none() {
        eprintln!("skipping native runs: no clang found");
        return;
    }
    let art = compile_module_llvm_object(&module, &options(all, Some(ENTRIES))).unwrap_or_else(|e| panic!("LLVM: {e}"));
    let cases: &[RangeCase] = &[("good", &[5], RangeOutcome::V(4)), ("good", &[0], RangeOutcome::V(-1)), ("good", &[-3], RangeOutcome::V(0)), ("bad", &[5], RangeOutcome::V(4)), ("bad", &[-1], RangeOutcome::Trap)];
    let dir = TempDir::new("proved_calls");
    let (obj, exe) = (dir.path().join("m.o"), dir.path().join("m"));
    std::fs::write(&obj, &art.object_bytes).expect("write object");
    link_c_harness_with_libs(&obj, &[], &[], &range_c_harness(cases), &exe).unwrap_or_else(|e| panic!("link: {e}"));
    for (idx, (name, args, expected)) in cases.iter().enumerate() {
        assert_eq!(range_run_native(&exe, idx), *expected, "{name}{args:?}");
    }
}

#[test]
fn smt_only_stale_unwelldefined_and_unexported_builds_never_call_a_clone() {
    let module = check_sal(SRC);
    // `good`'s call fact is SMT-only.
    let smt = facts(&module, &|f, k| f == "good" && k == SiteKind::Requires);
    assert!(!good_calls_clone(&ir(&module, smt, Some(ENTRIES)).0));
    // `good` changed since it was proved: its facts are stale.
    let edited = check_sal(&SRC.replace("  if n < 0\n", "  if n <= -1\n"));
    let (text, _) = ir(&edited, facts(&module, &|_, _| false), Some(ENTRIES));
    assert!(!good_calls_clone(&text), "{text}");
    // The clause's own well-definedness (`x * 2` cannot overflow) is only SMT-checked.
    let wd = check_sal(&SRC.replace("requires x >= 0", "requires x * 2 >= 0"));
    let (text, _) = ir(&wd, facts(&wd, &|f, k| f == "need" && k == SiteKind::MulOverflow), Some(ENTRIES));
    assert!(!good_calls_clone(&text) && !text.contains("need$proved"), "{text}");
    // Without `--entry` every function is exported: no clone.
    let (text, _) = ir(&module, facts(&module, &|_, _| false), None);
    assert!(!good_calls_clone(&text) && !text.contains("need$proved"), "{text}");
}

#[test]
fn inline_budget_counts_only_contracts_that_survive_elision() {
    let clauses = "  ensures result == x\n".repeat(64);
    let module = check_sal(&format!("function echo(x: UInt128) returns UInt128
{clauses}  return x
end
function wrapper(x: UInt128) returns UInt128
  return echo(x)
end
"));
    for certified in [false, true] {
        let (text, _) = ir(&module, facts(&module, &|_, _| !certified), Some(&["wrapper"]));
        let helper = range_fn_ir(&text, "echo");
        assert_eq!(helper.contains(CONTRACT_TRAP), !certified, "{helper}");
        assert_eq!(helper.contains("alwaysinline"), certified, "{helper}");
    }
}
