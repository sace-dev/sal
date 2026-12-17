//! Wave 1B LLVM total-function thinning (`sal build --release --proofs`): a pure function whose
//! every fault site is certified, with no `requires` and only proved-total callees, is defined
//! with `nounwind willreturn speculatable memory(none)`; a module made only of such functions
//! drops the `@.sal.trap` stub and its `abort` import. An unproved sibling, forged or stale
//! facts, a `requires`, or an effectful function fail closed (keeping the trap, `abort`, and
//! plain `#0` attributes), and every build computes exactly what the plain build computes.

mod common;

use common::range_cases::{RangeCase, RangeOutcome, range_c_harness, range_fn_ir, range_run_native};
use common::{TempDir, check_sal};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_spec_to_fir_partial;
use sal_mir::spec::lower_module_to_spec_mir;
use sal_native::aot::link_c_harness_with_libs;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};

/// Every site is safe on every input (`x % 7` has the sign of `x`, so `x - x % 7` moves toward
/// zero), but LLVM cannot prove the correlated `ssub` alone: a plain build keeps a trap.
const TOTAL: &str = "function lo(x: Int) returns Int\n  effects none\ndo\n  return x - x % 7\nend\n\
function mix(a: Int, b: Int) returns Int\n  effects none\ndo\n  return lo(a) / 7 + lo(b) % 5\nend\n";

/// A sibling whose overflow site is never proved.
const SIBLING: &str = "function bump(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";

/// Safe and certified, but not `effects none`.
const EFFECTFUL: &str = "function noisy(x: Int) returns Int effects [io]\ndo\n  return (x & 7) + 1\nend\n";

/// Certified, but its body proof holds only under its `requires`.
const NEEDS: &str = "function halve(x: Int) returns Int\n  effects none\n  requires x >= 0\ndo\n  return (x & 1023) + 1\nend\n";

const TOTAL_ATTRS: &str = "attributes #1 = { nounwind willreturn speculatable memory(none)";

/// Certified facts for every site of every function `FIR` lowers, except those `skip` names
/// (`FIR` v1 skips effectful functions: they never have facts).
fn facts(module: &Module, skip: &[&str]) -> ProvedFacts {
    let (fir, _) = lower_spec_to_fir_partial(&lower_module_to_spec_mir(module, None).expect("spec"));
    let mut out = ProvedFacts::default();
    for f in fir.functions.iter().filter(|f| !skip.contains(&f.name.as_str())) {
        let sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    out
}

fn options(facts: Option<ProvedFacts>, opt: LlvmOptLevel) -> LlvmBuildOptions {
    LlvmBuildOptions { opt, proved_facts: facts, ..LlvmBuildOptions::default() }
}

fn ir(module: &Module, facts: ProvedFacts) -> String {
    emit_module_llvm_ir_with(module, &options(Some(facts), LlvmOptLevel::O3)).unwrap_or_else(|e| panic!("LLVM IR: {e}")).0
}

/// `true` when the definition of `name` is in the proved-total attribute group.
fn is_total(ir: &str, name: &str) -> bool {
    let define = range_fn_ir(ir, name).lines().next().unwrap_or_default();
    assert!(define.starts_with("define"), "{name}: {define}");
    define.ends_with("#1 {")
}

/// `true` when the IR keeps the trap stub and its `abort` declaration.
fn keeps_trap(ir: &str) -> bool {
    let (stub, abort) = (ir.contains("define internal void @.sal.trap("), ir.contains("declare void @abort()"));
    assert_eq!(stub, abort, "the trap stub and `abort` go together:\n{ir}");
    stub
}

#[test]
fn a_fully_total_module_gets_total_attrs_and_drops_the_trap_stub() {
    let module = check_sal(TOTAL);
    let text = ir(&module, facts(&module, &[]));
    assert!(is_total(&text, "lo") && is_total(&text, "mix"), "{text}");
    assert!(text.contains(TOTAL_ATTRS) && !keeps_trap(&text) && !text.contains("@.sal.trap"), "{text}");
    // Without facts (or with none admitted) nothing changes.
    let plain = emit_module_llvm_ir_with(&module, &options(None, LlvmOptLevel::O3)).unwrap_or_else(|e| panic!("{e}")).0;
    assert!(!is_total(&plain, "lo") && !plain.contains(TOTAL_ATTRS) && keeps_trap(&plain), "{plain}");
    let oz = emit_module_llvm_ir_with(&module, &options(Some(facts(&module, &[])), LlvmOptLevel::Oz)).unwrap_or_else(|e| panic!("{e}")).0;
    assert!(oz.contains("attributes #1 = { nounwind willreturn speculatable memory(none) optsize minsize }"), "{oz}");
}

#[test]
fn unproved_forged_stale_effectful_and_requires_functions_fail_closed() {
    // An unproved sibling keeps its trap (so the module keeps `abort`); proved ones stay total.
    let module = check_sal(&format!("{TOTAL}{SIBLING}"));
    let text = ir(&module, facts(&module, &["bump"]));
    assert!(is_total(&text, "lo") && is_total(&text, "mix") && !is_total(&text, "bump") && keeps_trap(&text), "{text}");
    // Forged facts (one flipped hash bit) make `lo` and, transitively, `mix` non-total.
    let module = check_sal(TOTAL);
    let mut forged = facts(&module, &[]);
    if let Some(f) = forged.functions.get_mut("lo") {
        f.fir_hash[0] ^= 1;
    }
    let text = ir(&module, forged);
    assert!(!is_total(&text, "lo") && !is_total(&text, "mix") && !text.contains(TOTAL_ATTRS) && keeps_trap(&text), "{text}");
    // Stale facts: `lo` changed since it was proved.
    let edited = check_sal(&TOTAL.replace("x - x % 7", "x - x % 7 * 1"));
    let text = ir(&edited, facts(&module, &[]));
    assert!(!is_total(&text, "lo") && !is_total(&text, "mix") && keeps_trap(&text), "{text}");
    // An effectful function and a function with a `requires` are never total.
    for (src, name) in [(EFFECTFUL, "noisy"), (NEEDS, "halve")] {
        let module = check_sal(&format!("{TOTAL}{src}"));
        let text = ir(&module, facts(&module, &[]));
        assert!(is_total(&text, "lo") && !is_total(&text, name) && keeps_trap(&text), "{name}:\n{text}");
    }
}

#[test]
fn const_array_callee_downgrades_callers_transitively() {
    let src = "\
function lut(x: Int) returns Int
  effects none
do
  let t: Array<Int, 4> = [10, 20, 30, 40]
  return arrayGet(t, x & 3)
end
function mid(x: Int) returns Int
  effects none
do
  return lut(x)
end
function top(x: Int) returns Int
  effects none
do
  return mid(x)
end
";
    let module = check_sal(src);
    let text = ir(&module, facts(&module, &[]));
    // `lut` hoists `t` to `@.sal.const.*`, so `ll_keep_total` downgrades `lut` and must
    // transitively downgrade `mid` and `top` so no `#1` (`memory(none)`) caller invokes `#0`.
    assert!(!is_total(&text, "lut"), "lut reads @.sal.const.*:\n{text}");
    assert!(!is_total(&text, "mid"), "mid calls downgraded lut:\n{text}");
    assert!(!is_total(&text, "top"), "top transitively calls downgraded lut:\n{text}");
    assert!(!text.contains(TOTAL_ATTRS), "no function remains #1:\n{text}");
}

/// Whether the object still references `abort` (`_abort` on Mach-O, `abort` on ELF).
fn imports_abort(object: &[u8]) -> bool {
    object.windows(5).any(|w| w == b"abort")
}

/// Run every case on a plain and a `--proofs` build of `src` at `opt`; returns both outcomes.
fn run_both(label: &str, src: &str, skip: &[&str], cases: &[RangeCase], opt: LlvmOptLevel) -> (Vec<RangeOutcome>, Vec<RangeOutcome>, bool) {
    let module = check_sal(src);
    let dir = TempDir::new(label);
    let mut outs = Vec::new();
    let mut proved_abort = true;
    for (tag, facts) in [("plain", None), ("proofs", Some(facts(&module, skip)))] {
        let proofs = facts.is_some();
        let art = compile_module_llvm_object(&module, &options(facts, opt)).unwrap_or_else(|e| panic!("{label}/{tag}: LLVM: {e}"));
        if proofs {
            proved_abort = imports_abort(&art.object_bytes);
        } else {
            assert!(imports_abort(&art.object_bytes), "{label}: a plain build always imports `abort`");
        }
        let (obj, exe) = (dir.path().join(format!("{tag}.o")), dir.path().join(tag));
        std::fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &[], &[], &range_c_harness(cases), &exe).unwrap_or_else(|e| panic!("link: {e}"));
        outs.push((0..cases.len()).map(|idx| range_run_native(&exe, idx)).collect::<Vec<_>>());
    }
    let proofs = outs.pop().unwrap_or_default();
    (outs.pop().unwrap_or_default(), proofs, proved_abort)
}

#[test]
fn plain_and_proofs_builds_agree_and_only_a_total_object_drops_abort() {
    if find_clang().is_none() {
        eprintln!("skipping native runs: no clang found");
        return;
    }
    let cases: &[RangeCase] = &[
        ("lo", &[20], RangeOutcome::V(14)),
        ("lo", &[-20], RangeOutcome::V(-14)),
        ("lo", &[i64::MAX], RangeOutcome::V(i64::MAX)),
        ("lo", &[i64::MIN], RangeOutcome::V(i64::MIN + 1)),
        ("mix", &[20, 20], RangeOutcome::V(6)),
        ("mix", &[i64::MIN, -20], RangeOutcome::V(-1_317_624_576_693_539_405)),
        ("mix", &[i64::MAX, i64::MAX], RangeOutcome::V(1_317_624_576_693_539_403)),
    ];
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let (plain, proofs, abort) = run_both("total_thin", TOTAL, &[], cases, opt);
        assert_eq!(plain, cases.iter().map(|c| c.2).collect::<Vec<_>>(), "{opt:?}");
        assert_eq!(plain, proofs, "{opt:?}: differential parity");
        assert!(!abort, "{opt:?}: a fully total object must not import `abort`");
    }
    // The unproved sibling still traps identically and keeps `abort` in the object.
    let mut with_sibling: Vec<RangeCase> = cases.to_vec();
    let extra: [RangeCase; 2] = [("bump", &[4], RangeOutcome::V(5)), ("bump", &[i64::MAX], RangeOutcome::Trap)];
    with_sibling.extend(extra);
    let src = format!("{TOTAL}{SIBLING}");
    let (plain, proofs, abort) = run_both("total_sibling", &src, &["bump"], &with_sibling, LlvmOptLevel::O3);
    assert_eq!(plain, with_sibling.iter().map(|c| c.2).collect::<Vec<_>>());
    assert_eq!(plain, proofs, "differential parity with an unproved sibling");
    assert!(abort, "an unproved trap keeps `abort`");
}
