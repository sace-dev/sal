//! `sal emit swift --proofs` (`emit_module_with_proofs` for `EmitTarget::Swift`, Wave 1E-Swift):
//! - certified sites print unchecked Swift (`&+` / `&-` / `&*`, `0 &-`, `ReportingOverflow`
//!   division, `&<<`, `salRotBits`, `truncatingIfNeeded`, direct subscripts) instead of the
//!   trapping helpers, a fully proved `ensures` loses its `salTrap`, and the program computes
//!   exactly what the checked one does;
//! - with `--entry`, an internal callee loses a `requires` every call site proves, and a call
//!   site that proves it calls the `requires`-free `f$proved` clone while the others do not;
//! - `target(swift)` override bodies verify against their own `TargetId::Swift` `FIR` hash;
//! - unproved sibling sites, stale hashes, SMT-only and forged facts fail closed (the checked
//!   output, byte for byte, or the sibling still trapping).

#![forbid(unsafe_code)]

mod common;

use common::{TempDir, check_sal, find_swiftc};
use sal_core::TargetId;
use sal_core::ast::Module;
use sal_emit::emit::{EmitProofs, emit_module_with_proofs};
use sal_emit::{EmitTarget, emit_module};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_spec_to_fir_partial;
use sal_mir::mir::{SiteId, SiteKind};
use sal_mir::spec::lower_module_to_spec_mir;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Every elidable check kind once (array store / load, `* - + / %`, negation, shift, rotate,
/// two narrowing casts).
const KERN: &str = "function kern(a: Int32, b: Int32, s: Int32, u: UInt32, i: Int32) returns Int32
  effects none
do
  var xs: Array<Int32, 4> = [1, 2, 3, 4]
  arraySet(edit xs, i, a)
  let q = (a * b - b) / (b + 1)
  let r = a % (b + 1)
  let m = (-a) << s
  let n = rotateLeft(u, 3 as UInt32) as Int32
  let t = ((a + 100) as Int8) as Int32
  return q + r + m + n + t + arrayGet(xs, i)
end
";

/// A fully proved `ensures` next to a kept (exported) `requires`.
const BUMP: &str = "function bump(x: Int32) returns Int32
  requires x >= 0 and x <= 100
  ensures result >= 1
do
  return x + 1
end
";

/// Two additions: only the first is certified in the sibling test.
const TWO: &str = "function two(a: Int32, b: Int32) returns Int32
  effects none
do
  let x = a + b
  return x + b
end
";

/// `half` is internal under `--entry run`; both calls prove its `requires` unless the second
/// call's `Requires` site (site 2 of `run`: call, add, call, add) is left unproved.
const CALLS: &str = "function half(x: Int32) returns Int32
  requires x >= 0
do
  return x / 2
end
function run(a: Int32) returns Int32
  requires a >= 0 and a <= 1000
do
  return half(a) + half(a + 1)
end
";

const PICK: &str = "function pick(x: Int32) returns Int32
  requires x >= 0 and x <= 100
default
  return x + 1
target(swift)
  return x + 50
end
";

/// Facts for `module` resolved for `target`: every site `pick(site)` selects at `trust`, keyed
/// under the function name (or its `target(...)` spec name when `override_key`).
fn facts_for(module: &Module, target: TargetId, trust: FactTrust, pick: &dyn Fn(&str, SiteKind, usize) -> bool, override_key: bool) -> ProvedFacts {
    let resolved = sal_core::resolve_module_for_target_cow(module, target);
    let spec = lower_module_to_spec_mir(&resolved, None).expect("spec lowering");
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "FIR skipped {skipped:?}");
    let mut facts = ProvedFacts::default();
    for f in &fir.functions {
        let mut keyed = f.clone();
        if override_key {
            keyed.name = sal_core::target_override_spec_name(&f.name, target);
        }
        let sites = f.sites.iter().enumerate().filter(|(k, s)| pick(&f.name, s.kind, *k)).map(|(_, s)| (s.id, trust)).collect();
        facts.functions.insert(keyed.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, &keyed), elide_sites: sites });
    }
    facts
}

fn all(_: &str, _: SiteKind, _: usize) -> bool {
    true
}

fn swift(module: &Module, facts: Option<&ProvedFacts>, allow_smt: bool) -> String {
    swift_for(module, facts, None, allow_smt)
}

fn swift_for(module: &Module, facts: Option<&ProvedFacts>, entries: Option<&[&str]>, allow_smt: bool) -> String {
    match facts {
        Some(facts) => emit_module_with_proofs(module, EmitTarget::Swift, &EmitProofs { facts, entries, allow_smt }).expect("emit swift --proofs"),
        None => emit_module(module, EmitTarget::Swift).expect("emit swift"),
    }
}

/// The text of `public func` or `private func name(..) { .. }` (the prelude defines checked helpers).
fn body<'a>(swift: &'a str, name: &str) -> &'a str {
    let start = swift
        .find(&format!("public func {name}("))
        .or_else(|| swift.find(&format!("private func {name}(")))
        .unwrap_or_else(|| panic!("no `{name}` in:\n{swift}"));
    let rest = &swift[start..];
    &rest[..rest.find("\n}\n").map_or(rest.len(), |e| e + 3)]
}

fn compile(tag: &str, swift_src: &str, driver: &str) -> (TempDir, PathBuf) {
    let swiftc = find_swiftc().expect("swiftc must be installed to execute Swift tests");
    let dir = TempDir::new(&format!("swift_proofs_{tag}"));
    let (src, bin) = (dir.path().join("main.swift"), dir.path().join("main_bin"));
    let full = format!("{swift_src}\n// --- Driver ---\n{driver}\n");
    fs::write(&src, &full).expect("write swift");
    let out = Command::new(&swiftc).arg("-O").arg(&src).arg("-o").arg(&bin).output().expect("spawn swiftc");
    assert!(out.status.success(), "{tag}: swiftc failed:\n{full}\n--- STDERR ---\n{}", String::from_utf8_lossy(&out.stderr));
    (dir, bin)
}

/// `Ok(stdout)` or `Err(())` when the program traps.
fn run(bin: &Path, arg: &str) -> Result<String, ()> {
    let out = Command::new(bin).arg(arg).output().expect("run swift");
    if out.status.success() { Ok(String::from_utf8_lossy(&out.stdout).trim().to_string()) } else { Err(()) }
}

#[test]
fn certified_sites_print_unchecked_swift_with_identical_results() {
    let module = check_sal(KERN);
    let plain = swift(&module, None, false);
    let proved = swift(&module, Some(&facts_for(&module, TargetId::Swift, FactTrust::Certified, &all, false)), false);
    let (pb, kb) = (body(&plain, "kern"), body(&proved, "kern"));
    for checked in ["addingReportingOverflow", "subtractingReportingOverflow", "multipliedReportingOverflow", "salDiv(", "salRem(", "salShl(", "salRot(", "salIdx("] {
        assert!(pb.contains(checked), "unproved `kern` lacks `{checked}`:\n{pb}");
        assert!(!kb.contains(checked), "certified `kern` keeps `{checked}`:\n{kb}");
    }
    for raw in ["&+", "&-", "&*", "(0 &- ", "dividedReportingOverflow(by:", "remainderReportingOverflow(dividingBy:", "&<<", "salRotBits(", "truncatingIfNeeded: ("] {
        assert!(kb.contains(raw), "certified `kern` lacks `{raw}`:\n{kb}");
    }
    // Both narrowing casts truncate; the widening `Int8 -> Int32` (no site) stays `exactly:`.
    assert_eq!((pb.matches("(exactly:").count(), kb.matches("(exactly:").count()), (3, 1), "{kb}");
    let driver = "let r = kern(Int32(CommandLine.arguments[1])!, 3, 2, 2, 1)\nprint(r)\n";
    let (_d1, plain_bin) = compile("kern_plain", &plain, driver);
    let (_d2, proved_bin) = compile("kern_proved", &proved, driver);
    for a in ["7", "-9", "20"] {
        let (p, q) = (run(&plain_bin, a), run(&proved_bin, a));
        assert!(p.is_ok(), "unproved kern({a}) trapped");
        assert_eq!(p, q, "kern({a}) differs between unproved and certified Swift");
    }
}

#[test]
fn proved_ensures_drops_its_contract_trap_and_requires_still_traps() {
    let module = check_sal(BUMP);
    let plain = swift(&module, None, false);
    let proved = swift(&module, Some(&facts_for(&module, TargetId::Swift, FactTrust::Certified, &all, false)), false);
    let (pb, kb) = (body(&plain, "bump"), body(&proved, "bump"));
    assert_eq!(pb.matches("salTrap(4)").count(), 2, "unproved `bump` checks requires + ensures:\n{pb}");
    assert_eq!(kb.matches("salTrap(4)").count(), 1, "certified `bump` keeps only its exported `requires`:\n{kb}");
    assert!(kb.contains("&+") && !kb.contains("addingReportingOverflow"), "{kb}");
    let driver = "print(bump(Int32(CommandLine.arguments[1])!))\n";
    let (_d, bin) = compile("bump", &proved, driver);
    assert_eq!(run(&bin, "41"), Ok("42".to_string()));
    assert_eq!(run(&bin, "101"), Err(()), "kept `requires` must still trap");
}

#[test]
fn unproved_sibling_site_keeps_its_trap() {
    let module = check_sal(TWO);
    let first_add = |_: &str, kind: SiteKind, k: usize| kind == SiteKind::AddOverflow && k == 0;
    let proved = swift(&module, Some(&facts_for(&module, TargetId::Swift, FactTrust::Certified, &first_add, false)), false);
    let kb = body(&proved, "two");
    assert_eq!(kb.matches("&+").count(), 1, "only the certified add wraps:\n{kb}");
    assert_eq!(kb.matches("addingReportingOverflow").count(), 1, "the unproved sibling stays checked:\n{kb}");
    let driver = "print(two(Int32(CommandLine.arguments[1])!, 3))\n";
    let (_d, bin) = compile("two", &proved, driver);
    assert_eq!(run(&bin, "10"), Ok("16".to_string()));
    // `a + b` fits (its certificate holds), `x + b` overflows: the sibling check traps.
    assert_eq!(run(&bin, &(i32::MAX - 4).to_string()), Err(()));
}

#[test]
fn target_swift_override_verifies_its_own_fir_hash() {
    let module = check_sal(PICK);
    let plain = swift(&module, None, false);
    assert!(body(&plain, "pick").contains("Int32(50)"), "Swift must emit its own override body:\n{plain}");
    let own = facts_for(&module, TargetId::Swift, FactTrust::Certified, &all, true);
    let proved = swift(&module, Some(&own), false);
    let kb = body(&proved, "pick");
    assert!(kb.contains("&+") && !kb.contains("addingReportingOverflow"), "own target(swift) facts elide:\n{kb}");
    assert_eq!(kb.matches("salTrap(4)").count(), 1, "exported `requires` stays:\n{kb}");
    // Facts of the default body, or of another target's override, never verify for Swift.
    for (target, override_key) in [(TargetId::Native, false), (TargetId::Native, true), (TargetId::Wasm, true), (TargetId::C11, false)] {
        let foreign = facts_for(&module, target, FactTrust::Certified, &all, override_key);
        assert_eq!(swift(&module, Some(&foreign), true), plain, "{target:?} facts (override key {override_key}) must elide nothing");
    }
    let (_d, bin) = compile("pick", &proved, "print(pick(Int32(CommandLine.arguments[1])!))\n");
    assert_eq!(run(&bin, "10"), Ok("60".to_string()));
    assert_eq!(run(&bin, "101"), Err(()));
}

#[test]
fn stale_smt_only_and_forged_facts_fail_closed() {
    for src in [KERN, BUMP, TWO] {
        let module = check_sal(src);
        let plain = swift(&module, None, false);
        let good = facts_for(&module, TargetId::Swift, FactTrust::Certified, &all, false);
        assert_ne!(swift(&module, Some(&good), false), plain, "sanity: certified facts elide something");
        // Stale: one hash byte flipped, or facts of an edited source.
        let mut flipped = good.clone();
        flipped.functions.values_mut().for_each(|f| f.fir_hash[0] ^= 0xff);
        let edited = check_sal(&src.replacen("+ 1", "+ 2", 1).replacen("+ b\n", "+ a\n", 1));
        let stale = facts_for(&edited, TargetId::Swift, FactTrust::Certified, &all, false);
        // Forged: unknown site ids, facts under another function's name, SMT-only trust.
        let mut unknown = good.clone();
        unknown.functions.values_mut().for_each(|f| f.elide_sites = f.elide_sites.keys().map(|id| (SiteId(id.0 + 1000), FactTrust::Certified)).collect());
        let mut renamed = ProvedFacts::default();
        renamed.functions.extend(good.functions.values().map(|f| ("forged".to_string(), f.clone())));
        let smt = facts_for(&module, TargetId::Swift, FactTrust::SmtChecked, &all, false);
        for (what, facts) in [("flipped hash", &flipped), ("stale source", &stale), ("unknown sites", &unknown), ("renamed", &renamed), ("smt-only", &smt)] {
            assert_eq!(swift(&module, Some(facts), false), plain, "{what} facts must elide nothing:\n{src}");
        }
        // `--elide=smt` admits SMT-only facts for contract clauses, never for body checks.
        let smt_out = swift(&module, Some(&smt), true);
        for checked in ["addingReportingOverflow", "salIdx("] {
            assert_eq!(smt_out.matches(checked).count(), plain.matches(checked).count(), "smt-only `{checked}`:\n{smt_out}");
        }
    }
}

#[test]
fn internal_requires_drop_and_proved_call_sites_use_the_clone() {
    let module = check_sal(CALLS);
    let entries: &[&str] = &["run"];
    let plain = swift(&module, None, false);
    assert_eq!(plain.matches("salTrap(4)").count(), 2, "unproved: both `requires` checked:\n{plain}");
    // Every call site proves `half`'s `requires`: it is dropped (only with `--entry`).
    let every = facts_for(&module, TargetId::Swift, FactTrust::Certified, &all, false);
    assert_eq!(swift_for(&module, Some(&every), None, false).matches("salTrap(4)").count(), 2, "no `--entry`: every function is exported");
    let proved = swift_for(&module, Some(&every), Some(entries), false);
    assert_eq!(body(&proved, "half").matches("salTrap(4)").count(), 0, "{proved}");
    assert_eq!(body(&proved, "run").matches("salTrap(4)").count(), 1, "exported `run` keeps its `requires`:\n{proved}");
    // The second call leaves it unproved: `half` keeps it, the first call skips it via the clone.
    let second = |f: &str, kind: SiteKind, k: usize| !(f == "run" && kind == SiteKind::Requires && k == 2);
    let partial = swift_for(&module, Some(&facts_for(&module, TargetId::Swift, FactTrust::Certified, &second, false)), Some(entries), false);
    let run_body = body(&partial, "run");
    assert_eq!((run_body.matches("half$proved(").count(), run_body.matches("half(").count()), (1, 1), "{run_body}");
    assert_eq!(body(&partial, "half").matches("salTrap(4)").count(), 1, "{partial}");
    assert_eq!(body(&partial, "half$proved").matches("salTrap(4)").count(), 0, "{partial}");
    let driver = "print(run(Int32(CommandLine.arguments[1])!))\n";
    for (tag, src) in [("calls_all", &proved), ("calls_clone", &partial)] {
        let (_d, bin) = compile(tag, src, driver);
        assert_eq!(run(&bin, "10"), Ok("10".to_string()), "{tag}");
        assert_eq!(run(&bin, "-1"), Err(()), "{tag}: `run`'s `requires` must still trap");
    }
}
