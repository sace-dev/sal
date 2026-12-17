//! Certified contract elision in the LLVM backend: with valid proved facts the `ensures`
//! `TRAP_CONTRACT` branch disappears from the IR; stale facts (any `FIR` change to the
//! function or a callee), exported `requires`, unproved call sites and SMT-only facts without
//! `--elide=smt` keep every check. The elided build still computes the same results.
//!
//! Certified *body* sites (arithmetic, cast, division, bounds) lose their trap too, matched to
//! executable `SAL-MIR` site by site; stale, forged-hash, SMT-only and unproved sibling sites
//! keep theirs and still abort. Range-proved non-negative signed `/` / `%` is unsigned.

mod common;

use common::range_cases::{RangeCase, RangeOutcome, range_c_harness, range_check_cases, range_fn_ir, range_run_native};
use common::{TempDir, check_sal};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{FirModule, SiteKind, SitePart, lower_module_to_fir};
use sal_native::aot::link_c_harness_with_libs;
use sal_native::llvm::elide::elide_proved_contracts;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::{LlvmBuildOptions, compile_module_llvm_object, compile_module_native, emit_module_llvm_ir};

const SRC: &str = "function clampSmall(x: Int) returns Int\n  ensures result <= 999 and result >= -999\n  if x > 999\n    return 999\n  end\n  if x < -999\n    return -999\n  end\n  return x\nend\n\
function half(x: Int) returns Int\n  requires x >= 0\n  return x / 2\nend\n\
function callHalf(x: Int) returns Int\n  if x < 0\n    return 0\n  end\n  return half(clampSmall(x))\nend\n";

/// The `ensures` / `requires` trap branches in emitted LLVM IR.
const CONTRACT_TRAP: &str = "call void @.sal.trap(i32 4)";

fn fir_of(module: &Module) -> FirModule {
    lower_module_to_fir(module, None).expect("fir")
}

/// Facts claiming every site of every function proved at `trust` (except `drop`).
fn facts(module: &Module, trust: FactTrust, drop: &dyn Fn(&str, SiteKind) -> bool) -> ProvedFacts {
    let fir = fir_of(module);
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let elide_sites = f.sites.iter().filter(|s| !drop(&f.name, s.kind)).map(|s| (s.id, trust)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    out
}

fn none(_: &str, _: SiteKind) -> bool {
    false
}

/// `CONTRACT_TRAP` count in the IR of `module` built with `facts` for `entries`.
fn traps(module: &Module, facts: Option<ProvedFacts>, entries: Option<&[&str]>, elide_smt: bool) -> usize {
    let options = LlvmBuildOptions { entries: entries.map(|e| e.iter().map(|s| (*s).to_string()).collect()), proved_facts: facts, elide_smt, ..LlvmBuildOptions::default() };
    let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("LLVM: {e}"));
    art.ir.matches(CONTRACT_TRAP).count()
}

#[test]
fn certified_ensures_branch_is_dropped() {
    let module = check_sal(SRC);
    let (_, report) = elide_proved_contracts(&module, &facts(&module, FactTrust::Certified, &none), None, false);
    assert_eq!(report.elided, vec!["clampSmall ensures 0"], "exported `requires` stay: {report:?}");
    if find_clang().is_none() {
        eprintln!("skipping LLVM IR checks: no clang found");
        return;
    }
    let before = traps(&module, None, None, false);
    let after = traps(&module, Some(facts(&module, FactTrust::Certified, &none)), None, false);
    println!("contract trap branches: {before} before, {after} after certified elision");
    assert!(before >= 2 && after == before - 1, "ensures branch dropped ({before} -> {after})");
}

#[test]
fn stale_facts_fail_closed() {
    let module = check_sal(SRC);
    let old = facts(&module, FactTrust::Certified, &none);
    let edited = check_sal(&SRC.replace("    return 999\n", "    return 1000\n"));
    let (_, report) = elide_proved_contracts(&edited, &old, None, false);
    assert!(report.elided.is_empty(), "{report:?}");
    assert!(report.notes.iter().any(|n| n.contains("clampSmall") && n.contains("hash mismatch")), "{report:?}");
    assert!(report.notes.iter().any(|n| n.contains("callHalf")), "a callee edit makes its callers' facts stale too: {report:?}");
    let mut forged = old.clone();
    if let Some(f) = forged.functions.get_mut("clampSmall") {
        f.fir_hash[0] ^= 1;
    }
    assert!(elide_proved_contracts(&module, &forged, None, false).1.elided.is_empty(), "a flipped hash bit elides nothing");
    if find_clang().is_some() {
        assert_eq!(traps(&edited, Some(old), None, false), traps(&edited, None, None, false));
    }
}

#[test]
fn requires_elided_only_for_internal_functions_with_proved_callers() {
    let module = check_sal(SRC);
    let all = facts(&module, FactTrust::Certified, &none);
    let entry: &[&str] = &["callHalf"];
    let (_, exported) = elide_proved_contracts(&module, &all, None, false);
    assert!(!exported.elided.iter().any(|e| e.contains("requires")), "exported: {exported:?}");
    let (_, internal) = elide_proved_contracts(&module, &all, Some(entry), false);
    assert!(internal.elided.contains(&"half requires 0".to_string()), "{internal:?}");
    let unproved_call = facts(&module, FactTrust::Certified, &|f, k| f == "callHalf" && k == SiteKind::Requires);
    let (_, kept) = elide_proved_contracts(&module, &unproved_call, Some(entry), false);
    assert!(!kept.elided.iter().any(|e| e.contains("requires")), "an unproved call site keeps the check: {kept:?}");
    if find_clang().is_some() {
        assert!(traps(&module, Some(all), Some(entry), false) < traps(&module, Some(unproved_call), Some(entry), false));
    }
}

#[test]
fn smt_facts_need_explicit_opt_in() {
    let module = check_sal(SRC);
    let smt = facts(&module, FactTrust::SmtChecked, &none);
    assert!(elide_proved_contracts(&module, &smt, None, false).1.elided.is_empty());
    assert_eq!(elide_proved_contracts(&module, &smt, None, true).1.elided, vec!["clampSmall ensures 0"]);
}

#[test]
fn elided_module_computes_the_same_results() {
    let module = check_sal(SRC);
    let (elided, _) = elide_proved_contracts(&module, &facts(&module, FactTrust::Certified, &none), Some(&["callHalf"]), false);
    let (a, b) = (compile_module_native(&module).expect("jit"), compile_module_native(&elided).expect("jit"));
    for x in [-5000, -1, 0, 7, 998, 999, 1000, 123_456] {
        assert_eq!(a.call_i64("callHalf", &[x]).expect("run"), b.call_i64("callHalf", &[x]).expect("run"), "x = {x}");
    }
}

#[test]
fn facts_text_round_trips_and_rejects_garbage() {
    let module = check_sal(SRC);
    let f = facts(&module, FactTrust::SmtChecked, &|name, _| name == "half");
    assert_eq!(ProvedFacts::parse(&f.to_text()), Ok(f.clone()));
    assert!(ProvedFacts::parse("sal-proved-facts/0\n").is_err());
    assert!(ProvedFacts::parse(&f.to_text().replace("site 0 smt", "site 0 maybe")).is_err());
    assert!(ProvedFacts::parse("sal-proved-facts/1\nsite 1 certified\n").is_err(), "a site outside a function");
}

/// Red-team #3 P0: a top-level `sal_ns_withdraw` (native symbol `sal_ns_15sal_ns_withdraw`) and
/// a namespaced `bank::withdraw` (`sal_ns_4bank8withdraw`), both exported `requires` checks.
const ENTRY_SRC: &str = "function sal_ns_withdraw(balance: Int, amount: Int) returns Int\n  requires amount >= 0 and amount <= balance\n  return balance - amount\nend\n\
namespace bank\n  public function withdraw(balance: Int, amount: Int) returns Int\n    requires amount >= 0 and amount <= balance\n    ensures result >= 0\n    return balance - amount\n  end\nend\n";

#[test]
fn every_entry_spelling_keeps_the_exported_requires() {
    let module = check_sal(ENTRY_SRC);
    let all = facts(&module, FactTrust::Certified, &none);
    let cases = [("sal_ns_withdraw", "sal_ns_withdraw"), ("sal_ns_15sal_ns_withdraw", "sal_ns_withdraw"), ("bank::withdraw", "bank::withdraw"), ("sal_ns_4bank8withdraw", "bank::withdraw")];
    for (entry, func) in cases {
        let (elided, report) = elide_proved_contracts(&module, &all, Some(&[entry]), false);
        assert!(!report.elided.contains(&format!("{func} requires 0")), "`--entry {entry}` exports `{func}`: {report:?}");
        let jit = compile_module_native(&elided).expect("jit");
        assert!(jit.call_i64(func, &[5, 1_000_000]).is_err(), "`--entry {entry}`: withdraw(5, 1000000) must trap, not return -999995");
        if find_clang().is_some() {
            assert!(traps(&module, Some(all.clone()), Some(&[entry]), false) >= 1, "`--entry {entry}`: the requires trap stays in the IR");
        }
    }
    let (_, unknown) = elide_proved_contracts(&module, &all, Some(&["sal_ns_9nowhere"]), false);
    assert!(unknown.elided.is_empty(), "an entry naming no function elides nothing: {unknown:?}");
}

// ── Certified body-check elision (`sal_mir::elide`) ────────────────────────────────────────

/// One body site kind per function, with no `requires`: operand ranges prove nothing, so
/// every check stays unless the facts certify it.
const BODY_SRC: &str = "function subAt(a: Int, b: Int) returns Int\n  return a - b\nend\n\
function addAt(a: Int, b: Int) returns Int\n  return a + b\nend\n\
function castAt(a: Int) returns Int\n  let n = a as Int32\n  return n as Int\nend\n\
function divAt(a: Int, b: Int) returns Int\n  return a / b\nend\n\
function getAt(i: Int) returns Int\n  let xs = [10, 20, 30, 40]\n  return arrayGet(xs, i)\nend\n\
function sumTimes(a: Int, b: Int) returns Int\n  let s = a + b\n  return s * b\nend\n";

/// Two exported `requires`, two `ensures`, an `assert`, an `if` and three arithmetic sites
/// (`*`, `+`, `-`), then a loop: the facts certify every site but `+` and `-`.
const MIX_SRC: &str = "function mix(a: Int, b: Int) returns Int\n  requires a >= -1000000\n  requires b <= 1000000\n\
  ensures result != 7 or a == 3\n  ensures result != 8 or a == 3\n  assert(a != 5)\n  var t = a * 3\n  if t > 100\n    t = t + b\n  end\n\
  var k = 0\n  for i in 0..2\n    k = k + i\n  end\n  return t - b + k - 1\nend\n";

const TRAP: &str = "call void @.sal.trap(";

/// IR and body-elision report of `module` built with `facts`.
fn ir_with(module: &Module, facts: Option<ProvedFacts>, elide_smt: bool) -> (String, Vec<String>) {
    let options = LlvmBuildOptions { proved_facts: facts, elide_smt, ..LlvmBuildOptions::default() };
    emit_module_llvm_ir_with(module, &options).unwrap_or_else(|e| panic!("LLVM IR: {e}"))
}

/// Runs `cases` on a native `-O3` build of `module` with `facts` (`false`: no clang).
fn run_with(label: &str, module: &Module, facts: ProvedFacts, cases: &[RangeCase]) -> bool {
    if find_clang().is_none() {
        eprintln!("skipping `{label}` native runs: no clang found");
        return false;
    }
    let options = LlvmBuildOptions { proved_facts: Some(facts), ..LlvmBuildOptions::default() };
    let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("{label}: LLVM: {e}"));
    let dir = TempDir::new(label);
    let (obj, exe) = (dir.path().join("m.o"), dir.path().join("m"));
    std::fs::write(&obj, &art.object_bytes).expect("write object");
    link_c_harness_with_libs(&obj, &[], &[], &range_c_harness(cases), &exe).unwrap_or_else(|e| panic!("link {label}: {e}"));
    for (idx, (name, args, expected)) in cases.iter().enumerate() {
        assert_eq!(range_run_native(&exe, idx), *expected, "{label}: {name}{args:?}");
    }
    true
}

#[test]
fn certified_body_sites_lose_their_traps_and_compute_the_same_results() {
    let module = check_sal(BODY_SRC);
    let (before, _) = ir_with(&module, None, false);
    let (after, report) = ir_with(&module, Some(facts(&module, FactTrust::Certified, &none)), false);
    for name in ["subAt", "addAt", "castAt", "divAt", "getAt", "sumTimes"] {
        assert!(range_fn_ir(&before, name).contains(TRAP), "{name} is checked without facts");
        assert!(!range_fn_ir(&after, name).contains(TRAP), "{name}: every certified site is elided:\n{}", range_fn_ir(&after, name));
        assert!(report.iter().any(|l| l.starts_with(&format!("{name}: ")) && l.ends_with("body check(s)")), "{report:?}");
    }
    assert!(range_fn_ir(&after, "divAt").contains("sdiv i64"), "a signed operand of unknown sign stays `sdiv`");
    let cases: &[RangeCase] = &[
        ("subAt", &[10, 3], RangeOutcome::V(7)),
        ("addAt", &[2, 3], RangeOutcome::V(5)),
        ("castAt", &[70_000], RangeOutcome::V(70_000)),
        ("castAt", &[-70_000], RangeOutcome::V(-70_000)),
        ("divAt", &[-7, 2], RangeOutcome::V(-3)),
        ("getAt", &[2], RangeOutcome::V(30)),
        ("sumTimes", &[2, 3], RangeOutcome::V(15)),
    ];
    run_with("body_certified", &module, facts(&module, FactTrust::Certified, &none), cases);
}

#[test]
fn stale_smt_only_and_unproved_sibling_sites_keep_their_traps() {
    let module = check_sal(BODY_SRC);
    let old = facts(&module, FactTrust::Certified, &none);
    let edited = check_sal(&BODY_SRC.replace("  return a - b\n", "  return a - b - 0\n"));
    let (stale, report) = ir_with(&edited, Some(old.clone()), false);
    assert!(range_fn_ir(&stale, "subAt").contains("llvm.ssub.with.overflow"), "stale facts elide nothing in `subAt`");
    assert!(!report.iter().any(|l| l.starts_with("subAt")) && !range_fn_ir(&stale, "addAt").contains(TRAP), "{report:?}");
    let mut forged = old;
    if let Some(f) = forged.functions.get_mut("addAt") {
        f.fir_hash[31] ^= 1;
    }
    assert!(range_fn_ir(&ir_with(&module, Some(forged), false).0, "addAt").contains(TRAP), "a flipped hash bit elides nothing");
    let (smt, report) = ir_with(&module, Some(facts(&module, FactTrust::SmtChecked, &none)), true);
    assert!(report.is_empty(), "SMT-only facts never elide a body check, even with `--elide=smt`: {report:?}");
    for name in ["subAt", "addAt", "castAt", "divAt", "getAt"] {
        assert!(range_fn_ir(&smt, name).contains(TRAP), "{name}");
    }
    // `sumTimes`: only `a + b` is certified; `s * b` keeps its trap and aborts on overflow.
    let partial = facts(&module, FactTrust::Certified, &|f, k| f == "sumTimes" && k == SiteKind::MulOverflow);
    let f = range_fn_ir(&ir_with(&module, Some(partial.clone()), false).0, "sumTimes").to_string();
    assert!(!f.contains("llvm.sadd.with.overflow") && f.contains("llvm.smul.with.overflow"), "{f}");
    run_with("body_sibling", &module, partial, &[("sumTimes", &[1, 2], RangeOutcome::V(6)), ("sumTimes", &[1, i64::MAX / 2], RangeOutcome::Trap)]);
}

#[test]
fn executable_sites_align_with_the_spec_body_and_only_the_certified_one_goes() {
    let module = check_sal(MIX_SRC);
    let fir = fir_of(&module);
    let f = fir.functions.iter().find(|f| f.name == "mix").expect("mix");
    let all = facts(&module, FactTrust::Certified, &none);
    let (elided, report) = elide_proved_contracts(&module, &all, None, false);
    assert_eq!(report.elided, ["mix ensures 0", "mix ensures 1"], "exported `requires` stay");
    // Executable sites = each kept `requires` clause's sites then its `Contract` trap, then
    // exactly the spec body sites (callee `requires` sites aside), kind for kind.
    let mir = sal_mir::mir::lower_module_to_mir(&elided, None).expect("mir");
    let exec: Vec<SiteKind> = sal_mir::mir::obligation_sites(mir.function("mix").expect("mix")).into_iter().map(|s| s.kind).collect();
    let part = |p: SitePart| f.sites.iter().filter(move |s| s.part == p && s.kind != SiteKind::Requires).map(|s| s.kind);
    let mut expected: Vec<SiteKind> = Vec::new();
    for i in 0..2 {
        expected.extend(part(SitePart::Requires(i)));
        expected.push(SiteKind::Contract);
    }
    expected.extend(part(SitePart::Body));
    assert_eq!(exec, expected, "executable vs spec sites");
    assert!(expected.contains(&SiteKind::Assert) && expected.iter().filter(|k| **k == SiteKind::AddOverflow).count() >= 2);
    let keep = |name: &str, k: SiteKind| name == "mix" && matches!(k, SiteKind::AddOverflow | SiteKind::SubOverflow);
    let one = facts(&module, FactTrust::Certified, &keep);
    let (ir, report) = ir_with(&module, Some(one.clone()), false);
    let mix = range_fn_ir(&ir, "mix");
    assert!(!mix.contains("llvm.smul.with.overflow") && mix.contains("llvm.sadd.with.overflow") && mix.contains("llvm.ssub.with.overflow"), "{mix}");
    assert!(report.iter().any(|l| l == "mix: 1 body check(s)"), "{report:?}");
    let cases: &[RangeCase] = &[
        ("mix", &[10, 1], RangeOutcome::V(29)),
        ("mix", &[50, 1], RangeOutcome::V(150)),
        ("mix", &[3_074_457_345_618_258_602, 1_000_000], RangeOutcome::Trap),
        ("mix", &[0, i64::MIN], RangeOutcome::Trap),
        ("mix", &[5, 0], RangeOutcome::Trap),
        ("mix", &[-2_000_000, 0], RangeOutcome::Trap),
    ];
    run_with("body_mix", &module, one, cases);
}

// ── Range-proved non-negative signed `/` and `%`: unsigned `udiv` / `urem` ─────────────────

const DIVREM_SRC: &str = "function remLoop(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + (i % 7) + (i / 3)\n  end\n  return acc\nend\n\
function remPos(x: Int) returns Int\n  if x < 0\n    return 0\n  end\n  return (x % 8) + (x / 5)\nend\n\
function remAny(x: Int) returns Int\n  return x % 7\nend\n\
function divAny(x: Int, y: Int) returns Int\n  return x / y\nend\n\
function remBy(x: Int, y: Int) returns Int\n  return x % y\nend\n";

#[test]
fn non_negative_signed_division_is_unsigned_and_every_other_division_stays_signed_and_checked() {
    let ir = emit_module_llvm_ir(&check_sal(DIVREM_SRC), None).expect("emit DIVREM_SRC");
    for name in ["remLoop", "remPos"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("urem i64") && f.contains("udiv i64") && !f.contains("srem") && !f.contains("sdiv"), "{name}:\n{f}");
        assert!(!f.contains("i32 2)"), "{name}: a positive constant divisor needs no zero guard:\n{f}");
    }
    assert!(range_fn_ir(&ir, "remAny").contains("srem i64"), "`x % 7` of unknown sign stays `srem`");
    for name in ["divAny", "remBy"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("sdiv i64") || f.contains("srem i64"), "{name}:\n{f}");
        assert!(f.contains("i32 2)") && f.contains("i32 1)"), "{name} keeps the zero and `MIN / -1` traps:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("remLoop", &[10], RangeOutcome::V(36)),
        ("remPos", &[83], RangeOutcome::V(19)),
        ("remPos", &[-83], RangeOutcome::V(0)),
        ("remAny", &[-1], RangeOutcome::V(-1)),
        ("remAny", &[-7], RangeOutcome::V(0)),
        ("divAny", &[-7, 3], RangeOutcome::V(-2)),
        ("remBy", &[-7, 3], RangeOutcome::V(-1)),
        ("divAny", &[7, -3], RangeOutcome::V(-2)),
        ("remBy", &[7, -3], RangeOutcome::V(1)),
        ("divAny", &[i64::MIN, -1], RangeOutcome::Trap),
        ("remBy", &[i64::MIN, -1], RangeOutcome::Trap),
        ("divAny", &[5, 0], RangeOutcome::Trap),
        ("remBy", &[5, 0], RangeOutcome::Trap),
    ];
    range_check_cases("divrem_unsigned", DIVREM_SRC, cases);
}

// @sace-calls check_sal
// @sace-calls facts
// @sace-calls ir_with
// @sace-calls run_with
#[test]
fn difference_comparisons_only_reassociate_certified_subtractions() {
    let module = check_sal("function distance(a: Int, b: Int, c: Int) returns Bool
  requires a >= b and b >= 0
  return a - b == c
end
");
    let (plain, _) = ir_with(&module, None, false);
    assert!(plain.contains("ssub.with.overflow"), "{plain}");
    let cert = facts(&module, FactTrust::Certified, &none);
    let (proved, _) = ir_with(&module, Some(cert.clone()), false);
    assert!(proved.contains("add i64") && !proved.contains("ssub.with.overflow"), "{proved}");
    // The original subtraction fits but the auxiliary sum need not.
    run_with("distance", &module, cert, &[
        ("distance", &[7, 3, 4], RangeOutcome::V(1)),
        ("distance", &[7, 3, i64::MAX], RangeOutcome::V(0)),
        ("distance", &[1, 2, -1], RangeOutcome::Trap),
    ]);
}

#[test]
fn m1_target_native_override_matches_proved_facts_and_elides_ensures() {
    let ov_src = "\
function bumpNative(x: Int) returns Int
  effects none
  requires x >= 0 and x <= 100
  ensures result >= x
default
  return x + 1
target(native)
  return x + 2
end
";
    let module = check_sal(ov_src);
    let proved = facts(&module, FactTrust::Certified, &none);
    assert!(
        proved.functions.contains_key("bumpNative#target_native"),
        "expected bumpNative#target_native in proved facts"
    );
    let resolved = sal_core::resolve_module_for_target(&module, sal_core::TargetId::Native);
    let (_, report) = elide_proved_contracts(&resolved, &proved, None, false);
    assert!(
        report.elided.contains(&"bumpNative ensures 0".to_string()),
        "M1: expected bumpNative ensures 0 elided via target(native) fact! report={report:?}"
    );
    assert!(
        report.notes.iter().all(|n| !n.contains("FIR hash mismatch")),
        "M1: unexpected stale hash note: {:?}",
        report.notes
    );
}
