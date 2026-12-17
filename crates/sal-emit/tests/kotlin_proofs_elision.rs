//! Wave 1E-Kotlin: `sal emit kotlin --proofs` certified check elision through the shared
//! `sal_mir::elide` seam.
//!
//! * Certified sites print direct Kotlin `+` `-` `*` `/` `%`, unchecked negation, raw
//!   `shl` / `shr` / `ushr`, `salRotRaw`, plain `toX()` casts and raw indexing, and a fully
//!   certified `ensures` clause drops its `Contract` trap.
//! * `target(kotlin)` override bodies verify against their `TargetId::Kotlin` FIR hash.
//! * Unproved sibling sites, stale or tampered hashes, SMT-only body facts, renamed facts and
//!   facts for another target's override all fail closed (every check stays).
//!
//! Facts are built the way `sal prove --emit-facts` names them (target overrides expanded to
//! `<fn>#target_<kw>` companions); their MAC is the CLI loader's job, not this crate's.

mod common;

use common::check_sal;
use sal_core::ast::Module;
use sal_emit::emit::{EmitProofs, emit_kotlin_with_proofs, emit_module_with_proofs};
use sal_emit::{EmitTarget, emit_module};
use sal_mir::elide::ElisionReport;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{ObligationSite, SiteKind, lower_spec_to_fir_partial};
use std::fs;
use std::process::Command;

const MIX: &str = "function mix(a: Int32, b: Int32, s: Int32) returns Int32
  let sum = a + b
  let diff = sum - a
  let prod = diff * 2
  let quot = prod / b
  let rem = prod % b
  let shifted = (quot << s) >> s
  let neg = -shifted
  let narrowed = (a + 1) as Int16
  let widened = narrowed as Int32
  let table: Array<Int32, 4> = [10, 20, 30, 40]
  let elem = arrayGet(table, a & 3)
  return elem + widened + rem - neg
end
function bits(u: UInt32, c: UInt32, i: Int32) returns UInt32
  var xs: Array<UInt32, 4> = [1, 2, 3, 4]
  arraySet(edit xs, i, rotateLeft(u, c))
  return arrayGet(xs, i) + (u >> c)
end
function sibling(a: Int32, b: Int32) returns Int32
  return a + b
end
";

const CLAMP: &str = "function clamp(x: Int32) returns Int32
  requires x >= 0 and x <= 100
  ensures result >= 1
do
  return x + 1
end
";

/// Facts for every function of `module` as the prover names them, certifying the sites `keep`
/// selects at `trust`.
fn prover_facts(module: &Module, trust: FactTrust, keep: &dyn Fn(&str, &ObligationSite) -> bool) -> ProvedFacts {
    let expanded = sal_core::expand_module_target_overrides_for_spec(module);
    let spec = sal_mir::spec::lower_module_to_spec_mir(&expanded, None).expect("spec MIR");
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "FIR skipped {skipped:?}");
    let mut facts = ProvedFacts::default();
    for f in &fir.functions {
        let elide_sites = f.sites.iter().filter(|s| keep(&f.name, s)).map(|s| (s.id, trust)).collect();
        facts.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    facts
}

fn all_sites(module: &Module) -> ProvedFacts {
    prover_facts(module, FactTrust::Certified, &|_, _| true)
}

/// What `sal emit kotlin --proofs` printed and elided.
#[derive(Debug)]
struct ProvedEmit {
    source: String,
    report: ElisionReport,
    lines: Vec<String>,
}

fn emit_proved_smt(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> ProvedEmit {
    let (source, report, lines) = emit_kotlin_with_proofs(module, facts, allow_smt).expect("emit kotlin --proofs");
    ProvedEmit { source, report, lines }
}

fn emit_proved(module: &Module, facts: &ProvedFacts) -> ProvedEmit {
    emit_proved_smt(module, facts, false)
}

/// The printed body of Kotlin function `name`.
fn body<'s>(src: &'s str, name: &str) -> &'s str {
    let start = src.find(&format!("\nfun {name}(")).unwrap_or_else(|| panic!("no `fun {name}`:\n{src}"));
    let rest = &src[start + 1..];
    &rest[..rest.find("\n}\n").unwrap_or(rest.len())]
}

const MIX_CHECKS: [&str; 10] =
    ["salAddI32(", "salSubI32(", "salMulI32(", "salDivI32(", "salRemI32(", "salShl(", "salShr(", "salNegI32(", "salCheckSigned(", "salIdx("];

#[test]
fn kotlin_proofs_drop_certified_checks_and_keep_unproved_siblings() {
    let module = check_sal(MIX);
    let plain = emit_module(&module, EmitTarget::Kotlin).expect("emit kotlin");
    for check in MIX_CHECKS {
        assert!(body(&plain, "mix").contains(check), "plain `mix` must call `{check}`:\n{plain}");
    }
    let facts = prover_facts(&module, FactTrust::Certified, &|f, _| f != "sibling");
    let out = emit_proved(&module, &facts);
    let mix = body(&out.source, "mix");
    for check in MIX_CHECKS {
        assert!(!mix.contains(check), "certified `mix` still calls `{check}`:\n{mix}");
    }
    for direct in [") + (", ") - (", ") * (", ") / (", ") % (", " shl ", " shr ", "(-(", ".toShort()"] {
        assert!(mix.contains(direct), "certified `mix` lacks direct `{direct}`:\n{mix}");
    }
    let bits = body(&out.source, "bits");
    for check in ["salIdx(", "salRot(", "salShr(", "salAddU32("] {
        assert!(!bits.contains(check), "certified `bits` still calls `{check}`:\n{bits}");
    }
    assert!(bits.contains("salRotRaw(") && bits.contains(" ushr "), "{bits}");
    // `sibling` has facts with no certified site: it keeps its check.
    assert!(body(&out.source, "sibling").contains("salAddI32("), "{}", out.source);
    assert!(out.lines.iter().any(|l| l.starts_with("mix: ")), "{:?}", out.lines);
    // The shared `emit_module_with_proofs` seam routes Kotlin through the same elision.
    let proofs = EmitProofs { facts: &facts, entries: None, allow_smt: false };
    assert_eq!(emit_module_with_proofs(&module, EmitTarget::Kotlin, &proofs).expect("seam"), out.source);
}

#[test]
fn kotlin_proofs_certify_exact_sites_only() {
    // `(a + b) + b`: the inner add is site 0, the outer add site 1. Certify only the outer one.
    let module = check_sal("function twice(a: Int32, b: Int32) returns Int32\n  return (a + b) + b\nend\n");
    let facts = prover_facts(&module, FactTrust::Certified, &|_, s| s.id.0 == 1);
    let twice = emit_proved(&module, &facts).source;
    assert_eq!(body(&twice, "twice").matches("salAddI32(").count(), 1, "{twice}");
    // A signed `/` needs both `DivZero` and `DivOverflow`: `DivZero` alone keeps the helper.
    let module = check_sal("function quot(a: Int32, b: Int32) returns Int32\n  return a / b\nend\n");
    let facts = prover_facts(&module, FactTrust::Certified, &|_, s| s.kind == SiteKind::DivZero);
    assert!(body(&emit_proved(&module, &facts).source, "quot").contains("salDivI32("));
    let facts = all_sites(&module);
    assert!(!body(&emit_proved(&module, &facts).source, "quot").contains("salDivI32("));
}

#[test]
fn kotlin_proofs_drop_certified_ensures_and_keep_public_requires() {
    let module = check_sal(CLAMP);
    let plain = emit_module(&module, EmitTarget::Kotlin).expect("emit kotlin");
    let out = emit_proved(&module, &all_sites(&module));
    let traps = |s: &str| body(s, "clamp").matches("throw IllegalStateException(").count();
    assert_eq!((traps(&plain), traps(&out.source)), (2, 1), "plain:\n{plain}\nproved:\n{}", out.source);
    assert_eq!(out.report.elided, ["clamp ensures 0"], "every Kotlin `fun` is public: `requires` stays");
    assert!(!body(&out.source, "clamp").contains("salAddI32("), "{}", out.source);
}

const PICK: &str = "function pick(x: Int32) returns Int32
  requires x >= 0 and x <= 100
default
  return x + 1
target(wasm)
  return x + 2
target(kotlin)
  return x + 50
end
";

#[test]
fn kotlin_proofs_verify_target_kotlin_override_hash() {
    let module = check_sal(PICK);
    let out = emit_proved(&module, &all_sites(&module));
    let pick = body(&out.source, "pick");
    assert!(pick.contains("50") && !pick.contains("salAddI32("), "target(kotlin) body must elide:\n{pick}");
    assert_eq!(out.lines, ["pick: 1 body check(s)"]);
    // Facts for the default body and the `target(wasm)` companion only: the Kotlin body is unproved.
    let kotlin = sal_core::target_override_spec_name("pick", sal_core::TargetId::Kotlin);
    let mut facts = all_sites(&module);
    assert!(facts.functions.remove(&kotlin).is_some(), "prover names the companion `{kotlin}`");
    let out = emit_proved(&module, &facts);
    assert!(body(&out.source, "pick").contains("salAddI32("), "{}", out.source);
    assert!(out.report.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{:?}", out.report.notes);
}

#[test]
fn kotlin_proofs_stale_and_forged_facts_fail_closed() {
    let module = check_sal(CLAMP);
    let plain = emit_module(&module, EmitTarget::Kotlin).expect("emit kotlin");
    assert_eq!(emit_proved(&module, &ProvedFacts::default()).source, plain, "no facts: byte-identical output");
    let facts = all_sites(&module);
    let kept = |out: &ProvedEmit| body(&out.source, "clamp").contains("salAddI32(") && out.report.elided.is_empty();
    // Stale: the function changed after `sal prove`.
    let edited = check_sal(&CLAMP.replace("x + 1", "x + 2"));
    let stale = emit_proved(&edited, &facts);
    assert!(kept(&stale) && stale.report.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{stale:?}");
    // Tampered hash byte.
    let mut tampered = facts.clone();
    if let Some(f) = tampered.functions.get_mut("clamp") {
        f.fir_hash[0] ^= 0xff;
    }
    assert!(kept(&emit_proved(&module, &tampered)));
    // Facts moved to another function name, or naming site ids that do not exist.
    let mut renamed = ProvedFacts::default();
    renamed.functions.extend(facts.functions.values().map(|f| ("other".to_string(), f.clone())));
    assert!(kept(&emit_proved(&module, &renamed)));
    let mut bogus = facts.clone();
    if let Some(f) = bogus.functions.get_mut("clamp") {
        f.elide_sites = [(sal_mir::fir::SiteId(99), FactTrust::Certified)].into_iter().collect();
    }
    assert!(kept(&emit_proved(&module, &bogus)));
    // SMT-only facts never elide a body check, even with `--elide=smt`.
    let smt = prover_facts(&module, FactTrust::SmtChecked, &|_, _| true);
    let out = emit_proved_smt(&module, &smt, true);
    assert!(body(&out.source, "clamp").contains("salAddI32("), "{}", out.source);
    assert!(out.lines.is_empty(), "{:?}", out.lines);
}

#[test]
fn kotlin_proofs_executes_with_parity_and_unproved_traps() {
    let Some(kotlinc) = common::find_kotlinc() else {
        eprintln!("kotlinc not found: skipping Kotlin --proofs execution");
        return;
    };
    let module = check_sal(MIX);
    let facts = prover_facts(&module, FactTrust::Certified, &|f, _| f != "sibling");
    let driver = "fun main(args: Array<String>) {\n    when (args[0]) {\n        \"ok\" -> println(\"${mix(7, 3, 2)},${mix(9, 4, 1)},${bits(2147483649u, 1u, 2)}\")\n        else -> println(sibling(Int.MAX_VALUE, 1))\n    }\n}\n";
    let src = format!("{}\n{driver}", emit_proved(&module, &facts).source);
    let dir = common::TempDir::new("kotlin_proofs");
    let (kt, jar) = (dir.path().join("Main.kt"), dir.path().join("main.jar"));
    fs::write(&kt, &src).expect("write Main.kt");
    let comp = Command::new(&kotlinc).arg(&kt).args(["-include-runtime", "-d"]).arg(&jar).output().expect("spawn kotlinc");
    assert!(comp.status.success(), "kotlinc failed:\n{}\n--- KT ---\n{src}", String::from_utf8_lossy(&comp.stderr));
    let run = |arg: &str| Command::new("java").arg("-jar").arg(&jar).arg(arg).output().expect("run java");
    let ok = run("ok");
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "50,32,1073741827");
    assert!(!run("sibling").status.success(), "unproved `sibling` overflow must still throw");
}
