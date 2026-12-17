//! Wave 1E-JIT: Cranelift JIT / AOT `--proofs` check elision (`sal_native::jit::proofs`).
//!
//! Facts are built here exactly as `sal prove --emit-facts` records them (the module's own
//! `FIR` hashes, sites marked `Certified`), so the tests pin the backend, not the prover:
//! - differential parity between plain and `--proofs` JIT and AOT builds across arithmetic,
//!   `/` `%`, shifts, rotates, casts, and array / slice indexing;
//! - certified sites drop their trap blocks from the Cranelift IR;
//! - exported `requires`, an unproved sibling, a stale `FIR` hash and SMT-only facts (without
//!   `--elide=smt` for contracts, always for body checks) all keep their runtime checks.

mod common;

use common::{TempDir, check_sal, lock_and_reset, run_aot_case};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_native::aot::{compile_module_object_for_entries, compile_module_object_with_proofs, link_c_harness};
use sal_native::jit::proofs::proved_clif_text;
use sal_native::jit::{ClifProofs, CompiledModule, compile_module_native_entries, compile_module_native_with_proofs};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

const SAL: &str = "\
function arith(a: Int32, b: Int32) returns Int32\n  requires a >= 0 and a <= 1000\n  requires b >= 1 and b <= 1000\ndo\n\
  let sum = a + b\n  let diff = sum - a\n  let prod = diff * 3\n  let quot = prod / b\n  let rem = prod % b\n\
  let neg = -quot\n  let sh = (rem << 2) >> 1\n  return sum + diff + prod + quot + rem + neg + sh\nend\n\
function wide(a: Int, b: Int) returns Int\n  requires a >= -1000000 and a <= 1000000\n  requires b >= 1 and b <= 1000\ndo\n\
  return (a * b + a - b) / b + (a % b) - (-a)\nend\n\
function narrow(a: Int32) returns Int32\n  requires a >= 0 and a <= 1000\ndo\n\
  let small = (a + 1) as Int16\n  let byte = (a & 255) as UInt8\n  return (small as Int32) + (byte as Int32)\nend\n\
function arrays(a: Int32) returns Int32\n  requires a >= 0 and a <= 1000\ndo\n\
  var buf: Array<Int32, 4> = [10, 20, 30, 40]\n  let idx = a & 3\n  arraySet(edit buf, idx, a)\n\
  let view = asSlice(buf)\n  let part = subSlice(view, 1, 3)\n\
  return arrayGet(buf, idx) + sliceGet(view, idx) + sliceGet(part, a & 1) + (sliceLength(part) as Int32)\nend\n\
function rot(x: UInt32, c: UInt32) returns UInt32\n  requires c < 32\ndo\n  return rotateLeft(x, c) ^ (x >> c)\nend\n\
function helperStep(a: Int32, b: Int32) returns Int32\n  requires a >= 0 and a <= 1000\n  requires b >= 1 and b <= 1000\ndo\n\
  return (a + b) / b\nend\n\
function runEntry(x: Int32) returns Int32\n  requires x >= 0 and x <= 500\ndo\n\
  return helperStep(x, x + 1) + helperStep(x + 10, x + 2)\nend\n\
function unprovedAdd(a: Int32, b: Int32) returns Int32\ndo\n  return a + b\nend\n";

/// Every exported root: `helperStep` stays internal, so its proved `requires` may drop.
const ENTRIES: &[&str] = &["arith", "wide", "narrow", "arrays", "rot", "runEntry", "unprovedAdd"];

/// Functions whose body sites are all certified (`unprovedAdd` gets current, empty facts).
const PROVED: &[&str] = &["arith", "wide", "narrow", "arrays", "rot", "helperStep", "runEntry"];

/// Body trap codes of Cranelift AOT CLIF (contract checks trap `user4`).
const BODY_TRAPS: &[&str] = &["int_ovf", "int_divz", "heap_oob", "bad_toint"];

/// Facts as `sal prove --emit-facts` writes them: every site of `PROVED` functions at `trust`.
fn facts(module: &Module, trust: FactTrust) -> ProvedFacts {
    let spec = sal_mir::spec::lower_module_to_spec_mir(module, Some(ENTRIES)).expect("spec MIR");
    let (fir, skipped) = sal_mir::fir::lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "every function must lower to FIR: {skipped:?}");
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let sites = if PROVED.contains(&f.name.as_str()) { f.sites.iter().map(|s| (s.id, trust)).collect() } else { BTreeMap::new() };
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    out
}

fn traps(clif: &str) -> usize {
    clif.lines().filter(|l| BODY_TRAPS.iter().any(|c| l.trim_start().starts_with(&format!("trap {c}")))).count()
}

fn clif(module: &Module, proofs: Option<ClifProofs<'_>>) -> BTreeMap<String, String> {
    proved_clif_text(module, Some(ENTRIES), proofs).expect("CLIF")
}

/// One line per probe of every entry (traps reported as `trap`), for differential parity.
fn jit_outputs(c: &CompiledModule) -> Vec<String> {
    let show = |r: Result<String, sal_native::JitError>| r.unwrap_or_else(|_| "trap".to_string());
    let mut out = Vec::new();
    for a in (0..=1000).step_by(37) {
        for b in (1..=1000).step_by(111) {
            out.push(show(c.call_i32("arith", &[a, b]).map(|v| v.to_string())));
            out.push(show(c.call_i64("wide", &[i64::from(a) * 997 - 500_000, i64::from(b)]).map(|v| v.to_string())));
        }
        out.push(show(c.call_i32("narrow", &[a]).map(|v| v.to_string())));
        out.push(show(c.call_i32("arrays", &[a]).map(|v| v.to_string())));
        let x = u32::try_from(a).expect("small").wrapping_mul(2_654_435_761);
        out.push(show(c.call_u32("rot", &[x, u32::try_from(a & 31).expect("small")]).map(|v| v.to_string())));
        if a <= 500 {
            out.push(show(c.call_i32("runEntry", &[a]).map(|v| v.to_string())));
        }
    }
    out
}

#[test]
fn jit_proofs_keep_parity_and_fail_closed() {
    let _guard = lock_and_reset();
    let module = check_sal(SAL);
    let facts = facts(&module, FactTrust::Certified);
    let plain = compile_module_native_entries(&module, ENTRIES).expect("plain JIT");
    let proofs = ClifProofs { facts: &facts, allow_smt: false };
    let (proved, report) = compile_module_native_with_proofs(&module, Some(ENTRIES), Some(proofs)).expect("proved JIT");
    eprintln!("contracts elided: {:?}\nbody: {:?}\ncertified nodes: {}", report.contracts.elided, report.body, report.certified_nodes);
    assert!(report.contracts.elided.iter().any(|c| c == "helperStep requires 0"), "{:?}", report.contracts);
    assert!(!report.contracts.elided.iter().any(|c| c.starts_with("arith requires") || c.starts_with("runEntry requires")));
    assert!(report.certified_nodes >= 20, "{report:?}");
    for f in ["arith:", "wide:", "narrow:", "arrays:", "rot:"] {
        assert!(report.body.iter().any(|l| l.starts_with(f)), "{f} {:?}", report.body);
    }
    assert_eq!(jit_outputs(&plain), jit_outputs(&proved), "plain vs --proofs JIT parity");
    // Exported `requires` and the unproved sibling still trap; internal functions are not callable.
    for c in [&plain, &proved] {
        assert!(c.call_i32("runEntry", &[501]).is_err(), "exported requires must trap");
        assert!(c.call_i32("arith", &[-1, 1]).is_err(), "exported requires must trap");
        assert!(c.call_i32("unprovedAdd", &[i32::MAX, 1]).is_err(), "unproved overflow must trap");
        assert_eq!(c.call_i32("unprovedAdd", &[1, 2]).expect("add"), 3);
    }
    assert!(proved.call_i32("helperStep", &[1, 1]).is_err(), "an internal function lost its requires check: not callable");
    // `None` is exactly the plain build.
    let (none, empty) = compile_module_native_with_proofs(&module, Some(ENTRIES), None).expect("no proofs");
    assert_eq!(empty.certified_nodes, 0);
    assert_eq!(jit_outputs(&none), jit_outputs(&plain));
}

#[test]
fn certified_sites_drop_their_clif_trap_blocks() {
    let module = check_sal(SAL);
    let facts = facts(&module, FactTrust::Certified);
    let plain = clif(&module, None);
    let proved = clif(&module, Some(ClifProofs { facts: &facts, allow_smt: false }));
    for name in ["arith", "wide", "narrow", "rot", "arrays", "unprovedAdd"] {
        let (p, q) = (&plain[name], &proved[name]);
        eprintln!("{name}: body traps plain={} proved={}, CLIF lines plain={} proved={}", traps(p), traps(q), p.lines().count(), q.lines().count());
    }
    for name in ["arith", "wide", "narrow", "rot"] {
        assert!(traps(&plain[name]) > 0, "{name} plain:\n{}", plain[name]);
        assert_eq!(traps(&proved[name]), 0, "{name}: every certified body trap must go:\n{}", proved[name]);
        assert!(proved[name].contains("trap user4"), "{name}: the exported requires stays:\n{}", proved[name]);
    }
    // Certified `+` / `*` / `/` are the raw instructions.
    assert!(proved["arith"].contains("sdiv") && proved["arith"].contains("srem") && proved["arith"].contains("imul"));
    // Views keep their negative-length / list-backing guards; the index compares go.
    assert!(traps(&proved["arrays"]) < traps(&plain["arrays"]), "{}", proved["arrays"]);
    assert!(!proved["arrays"].contains("icmp_imm uge"), "{}", proved["arrays"]);
    // `helperStep`'s requires were dropped; the unproved sibling is untouched.
    assert!(!proved["helperStep"].contains("trap user4"), "{}", proved["helperStep"]);
    assert_eq!(plain["unprovedAdd"], proved["unprovedAdd"]);
    assert!(traps(&proved["unprovedAdd"]) > 0);
}

#[test]
fn stale_hashes_and_smt_only_facts_fail_closed() {
    let module = check_sal(SAL);
    let plain = clif(&module, None);
    let mut stale = facts(&module, FactTrust::Certified);
    if let Some(f) = stale.functions.get_mut("arith") {
        f.fir_hash[0] ^= 0xff;
    }
    let proofs = ClifProofs { facts: &stale, allow_smt: true };
    let report = sal_native::jit::proved_report_native(&module, Some(ENTRIES), proofs).expect("report");
    assert!(report.contracts.notes.iter().any(|n| n.contains("arith") && n.contains("FIR hash mismatch")), "{:?}", report.contracts.notes);
    assert!(!report.body.iter().any(|l| l.starts_with("arith:")), "{:?}", report.body);
    assert_eq!(clif(&module, Some(proofs))["arith"], plain["arith"], "a stale FIR hash elides nothing");

    let smt = facts(&module, FactTrust::SmtChecked);
    assert_eq!(clif(&module, Some(ClifProofs { facts: &smt, allow_smt: false })), plain, "SMT-only facts need `--elide=smt`");
    // `--elide=smt` admits SMT facts for contract clauses only: body checks need `Certified`.
    let opted = clif(&module, Some(ClifProofs { facts: &smt, allow_smt: true }));
    assert!(!opted["helperStep"].contains("trap user4"), "{}", opted["helperStep"]);
    assert_eq!(traps(&opted["arith"]), traps(&plain["arith"]), "{}", opted["arith"]);
}

const C_MAIN: &str = r#"
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static void on_trap(int sig) { _Exit(128 + sig); }
extern int32_t arith(int32_t, int32_t), narrow(int32_t), arrays(int32_t), runEntry(int32_t), unprovedAdd(int32_t, int32_t);
extern int64_t wide(int64_t, int64_t);
extern uint32_t rot(uint32_t, uint32_t);
int main(int argc, char **argv) {
    signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGFPE, on_trap);
#ifdef SIGTRAP
    signal(SIGTRAP, on_trap);
#endif
    int mode = argc > 1 ? atoi(argv[1]) : 0;
    if (mode == 1) return (int)runEntry(501);
    if (mode == 2) return (int)unprovedAdd(INT32_MAX, 1);
    if (mode == 3) return (int)arith(-1, 1);
    for (int32_t a = 0; a <= 1000; a += 37) {
        for (int32_t b = 1; b <= 1000; b += 111)
            printf("%d %lld\n", arith(a, b), (long long)wide((int64_t)a * 997 - 500000, b));
        printf("%d %d %u %d\n", narrow(a), arrays(a), rot((uint32_t)a * 2654435761u, (uint32_t)(a & 31)), a <= 500 ? runEntry(a) : 0);
    }
    printf("%d\n", unprovedAdd(1, 2));
    return 0;
}
"#;

fn link(dir: &TempDir, name: &str, object: &[u8]) -> PathBuf {
    let (obj, exe) = (dir.path().join(format!("{name}.o")), dir.path().join(name));
    fs::write(&obj, object).expect("write object");
    link_c_harness(&obj, C_MAIN, &exe).unwrap_or_else(|e| panic!("link {name}: {e}"));
    exe
}

#[test]
fn aot_proofs_objects_keep_parity_and_traps() {
    let module = check_sal(SAL);
    let facts = facts(&module, FactTrust::Certified);
    let plain = compile_module_object_for_entries(&module, Some(ENTRIES)).expect("plain AOT");
    let (proved, report) = compile_module_object_with_proofs(&module, Some(ENTRIES), Some(ClifProofs { facts: &facts, allow_smt: false })).expect("proved AOT");
    eprintln!("AOT object sizes: plain={} B, proved={} B; certified nodes: {}", plain.object_bytes.len(), proved.object_bytes.len(), report.certified_nodes);
    assert!(proved.object_bytes.len() < plain.object_bytes.len(), "certified checks must shrink the object");
    assert_eq!(plain.exports, proved.exports, "same C-ABI exports");
    let dir = TempDir::new("jit_proofs_aot");
    let (p, q) = (link(&dir, "plain", &plain.object_bytes), link(&dir, "proved", &proved.object_bytes));
    let (a, b) = (run_aot_case(&p, "0"), run_aot_case(&q, "0"));
    assert!(a.status.success() && b.status.success(), "{a:?} {b:?}");
    assert!(!a.stdout.is_empty());
    assert_eq!(a.stdout, b.stdout, "plain vs --proofs AOT parity");
    for mode in ["1", "2", "3"] {
        for exe in [&p, &q] {
            let out = run_aot_case(exe, mode);
            assert!(!out.status.success(), "mode {mode} must trap in {}: {out:?}", exe.display());
        }
    }
}
