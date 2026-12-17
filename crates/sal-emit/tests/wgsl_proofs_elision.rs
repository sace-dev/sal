//! Wave 1D-WGSL: `sal emit wgsl --proofs` check elision. Certified overflow, division, shift,
//! cast, bounds, and contract sites print as straight-line WGSL ALU ops with no `sal_fault`
//! write or branch; a `target(wgsl)` override verifies against its `TargetId::Wgsl` FIR hash;
//! unproved sibling sites keep their checked helpers; and stale, forged, mis-targeted, or
//! SMT-only facts elide nothing (the output is byte-identical to the unproved emitter's).

mod common;

use common::{check_sal, naga_validate_if_available};
use sal_core::TargetId;
use sal_core::ast::Module;
use sal_emit::{EmitTarget, WgslProvedEmit, emit_module, emit_wgsl_with_proofs};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{ObligationSite, SitePart, lower_spec_to_fir_partial};
use sal_mir::spec::lower_module_to_spec_mir;

/// Selects the trusted sites of one function: `(function, body position, site)`; the body
/// position is `None` for `requires` / `ensures` sites.
type Pick<'a> = &'a dyn Fn(&str, Option<usize>, &ObligationSite) -> bool;

/// Facts at `trust` for every function of `module` resolved for `target`, stored (and hashed)
/// under `key(name)`, trusting the sites `pick` selects.
fn facts_for(module: &Module, target: TargetId, key: &dyn Fn(&str) -> String, pick: Pick<'_>, trust: FactTrust) -> ProvedFacts {
    let resolved = sal_core::resolve_module_for_target_cow(module, target);
    let spec = lower_module_to_spec_mir(&resolved, None).unwrap_or_else(|e| panic!("spec MIR: {e}"));
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "FIR skipped {skipped:?}");
    let mut facts = ProvedFacts::default();
    for f in &fir.functions {
        let mut named = f.clone();
        named.name = key(&f.name);
        let mut body = 0usize;
        let mut elide_sites = std::collections::BTreeMap::new();
        for s in &f.sites {
            let at = (s.part == SitePart::Body).then(|| {
                body += 1;
                body - 1
            });
            if pick(&f.name, at, s) {
                elide_sites.insert(s.id, trust);
            }
        }
        facts.functions.insert(named.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, &named), elide_sites });
    }
    facts
}

/// Every site of every function, certified, keyed by plain function name.
fn certify_all(module: &Module) -> ProvedFacts {
    facts_for(module, TargetId::Wgsl, &str::to_string, &|_, _, _| true, FactTrust::Certified)
}

fn proved(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> WgslProvedEmit {
    emit_wgsl_with_proofs(module, facts, allow_smt).unwrap_or_else(|e| panic!("emit wgsl --proofs: {e}"))
}

fn unproved(module: &Module) -> String {
    emit_module(module, EmitTarget::Wgsl).unwrap_or_else(|e| panic!("emit wgsl: {e}"))
}

const ALU: &str = "\
function mix(a: Int32, b: Int32, c: Int32, k: UInt32) returns Int32\n  effects none\ndo\n\
  let s: Int32 = a + b\n\
  let d: Int32 = s - c\n\
  let p: Int32 = d * b\n\
  let q: Int32 = p / c\n\
  let r: Int32 = q % c\n\
  let n: Int32 = -r\n\
  let u: UInt32 = n as UInt32\n\
  let w: UInt32 = u << k\n\
  return w as Int32\n\
end\n";

#[test]
fn certified_sites_emit_straight_line_alu_without_sal_fault() {
    let module = check_sal(ALU);
    let base = unproved(&module);
    for helper in ["sal_add_i32(a, b)", "sal_mul_i32(", "sal_div_i32(", "sal_rem_i32(", "sal_neg_i32(", "sal_i32_to_u32(", "sal_count_u32(", "sal_u32_to_i32("] {
        assert!(base.contains(helper), "unproved WGSL must call `{helper}`:\n{base}");
    }
    let out = proved(&module, &certify_all(&module), false);
    let wgsl = &out.code;
    for plain in ["(a + b)", "(s - c)", "(d * b)", "(p / c)", "(q % c)", "-(r)", "u32(n)", "(u << k)", "i32(w)"] {
        assert!(wgsl.contains(plain), "certified WGSL must contain `{plain}`:\n{wgsl}");
    }
    assert!(!wgsl.contains("sal_fault"), "no fault flag, branch, or poll may remain:\n{wgsl}");
    assert!(!wgsl.contains("fn sal_"), "unused checked helpers must be omitted:\n{wgsl}");
    assert!(out.all_total, "every function is proved total: {:?}", out.body);
    assert!(out.body.iter().any(|l| l.starts_with("mix: ") && l.contains("body check(s)")), "{:?}", out.body);
    naga_validate_if_available(wgsl);
}

#[test]
fn certified_bounds_and_rotate_counts_skip_index_and_count_helpers() {
    let src = "\
function pick(xs: Array<Int32, 4>, i: Int32, j: UInt32) returns Int32\n  effects none\ndo\n\
  var ys: Array<Int32, 4> = xs\n\
  arraySet(edit ys, j, arrayGet(xs, i))\n\
  let v: UInt32 = rotateLeft(j, j)\n\
  return arrayGet(ys, i) + (v as Int32)\n\
end\n";
    let module = check_sal(src);
    let base = unproved(&module);
    assert!(base.contains("sal_index_i32(") && base.contains("sal_index_u32(") && base.contains("sal_count_u32("), "{base}");
    let out = proved(&module, &certify_all(&module), false);
    let wgsl = &out.code;
    assert!(wgsl.contains("[u32(i)]"), "certified i32 index is a plain u32 slot:\n{wgsl}");
    assert!(!wgsl.contains("sal_index_") && !wgsl.contains("sal_count_"), "{wgsl}");
    assert!(wgsl.contains("sal_rotl_u32(j, j)"), "the non-faulting rotate stays, count unchecked:\n{wgsl}");
    assert!(!wgsl.contains("sal_fault"), "rotates never fault, so no flag is declared:\n{wgsl}");
    assert!(!out.all_total, "an array parameter is never total");
    naga_validate_if_available(wgsl);
}

#[test]
fn unproved_sibling_site_keeps_its_checked_helper() {
    let src = "\
function twice(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n\
  let s: Int32 = a + b\n\
  let t: Int32 = s + a\n\
  return t\n\
end\n";
    let module = check_sal(src);
    let first_only = facts_for(&module, TargetId::Wgsl, &str::to_string, &|_, at, _| at == Some(0), FactTrust::Certified);
    let out = proved(&module, &first_only, false);
    let wgsl = &out.code;
    assert!(wgsl.contains("let s: i32 = (a + b);"), "{wgsl}");
    assert!(wgsl.contains("sal_add_i32(s, a)"), "the unproved sibling keeps its check:\n{wgsl}");
    assert!(wgsl.contains("var<private> sal_fault: u32 = 0u;") && wgsl.contains("fn sal_add_i32("), "{wgsl}");
    assert!(!out.all_total);
    naga_validate_if_available(wgsl);
}

#[test]
fn certified_ensures_contract_is_dropped() {
    let src = "\
function addOne(x: Int32) returns Int32\n  effects none\n  ensures result >= 1\ndo\n\
  return x + 1\n\
end\n";
    let module = check_sal(src);
    assert!(unproved(&module).contains("sal_fault = 1u;"), "unproved `ensures` sets the fault flag");
    let out = proved(&module, &certify_all(&module), false);
    assert_eq!(out.elided, ["addOne ensures 0"], "{:?}", out.notes);
    assert!(!out.code.contains("sal_fault"), "{}", out.code);
    assert!(out.code.contains("(x + 1"), "{}", out.code);
    naga_validate_if_available(&out.code);
}

#[test]
fn stale_forged_misnamed_and_smt_only_facts_fail_closed() {
    let module = check_sal(ALU);
    let base = unproved(&module);
    let mut forged = certify_all(&module);
    for f in forged.functions.values_mut() {
        f.fir_hash[0] ^= 0xff;
    }
    let out = proved(&module, &forged, true);
    assert_eq!(out.code, base, "a forged hash must elide nothing");
    assert!(out.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{:?}", out.notes);
    // Facts proved for a one-byte-different body are stale.
    let edited = check_sal(&ALU.replace("a + b", "a + a"));
    let stale = proved(&module, &certify_all(&edited), true);
    assert_eq!(stale.code, base, "stale facts must elide nothing");
    assert!(stale.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{:?}", stale.notes);
    // Correct hashes under another function's name, or SMT-only trust, elide no body check.
    let misnamed = facts_for(&module, TargetId::Wgsl, &|n| format!("{n}X"), &|_, _, _| true, FactTrust::Certified);
    assert_eq!(proved(&module, &misnamed, true).code, base);
    let smt = facts_for(&module, TargetId::Wgsl, &str::to_string, &|_, _, _| true, FactTrust::SmtChecked);
    let smt_out = proved(&module, &smt, true);
    assert_eq!(smt_out.code, base, "body checks need Certified facts");
    assert!(!smt_out.all_total);
}

const OVERRIDE: &str = "\
function bump(x: UInt32, y: UInt32) returns UInt32\n  effects none\n\
default\n\
  let wide: Int64 = x as Int64\n\
  return ((wide + 1) as UInt32) + y\n\
target(wgsl)\n\
  return x + y\n\
end\n";

#[test]
fn target_wgsl_override_verifies_against_wgsl_fir_hash() {
    let module = check_sal(OVERRIDE);
    let base = unproved(&module);
    assert!(base.contains("sal_add_u32(x, y)"), "{base}");
    let spec_name = |t: TargetId| move |n: &str| sal_core::target_override_spec_name(n, t);
    // Facts proved for the native `default` body never certify the WGSL override body.
    let native = facts_for(&module, TargetId::Native, &str::to_string, &|_, _, _| true, FactTrust::Certified);
    let out = proved(&module, &native, false);
    assert_eq!(out.code, base);
    assert!(out.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{:?}", out.notes);
    // The override's own facts, under its `TargetId::Wgsl` spec name, do.
    let wgsl_facts = facts_for(&module, TargetId::Wgsl, &spec_name(TargetId::Wgsl), &|_, _, _| true, FactTrust::Certified);
    let out = proved(&module, &wgsl_facts, false);
    assert!(out.code.contains("return (x + y);") && !out.code.contains("sal_fault"), "{}", out.code);
    assert!(out.all_total, "{:?}", out.body);
    naga_validate_if_available(&out.code);
    // The same hashes filed under another target's override name are ignored.
    let wasm_named = facts_for(&module, TargetId::Wgsl, &spec_name(TargetId::Wasm), &|_, _, _| true, FactTrust::Certified);
    assert_eq!(proved(&module, &wasm_named, false).code, base);
}

#[test]
fn no_facts_is_byte_identical_and_glsl_is_untouched() {
    let module = check_sal(ALU);
    let none = proved(&module, &ProvedFacts::default(), false);
    assert_eq!(none.code, unproved(&module));
    assert!(none.elided.is_empty() && none.body.is_empty() && none.total.is_empty() && !none.all_total);
    // Facts never reach the GLSL dialect: it keeps every checked helper.
    let glsl = sal_emit::emit::emit_glsl_from_module(&module).unwrap_or_else(|e| panic!("emit glsl: {e}"));
    assert!(glsl.contains("sal_add_i32("), "{glsl}");
    let total = proved(&module, &certify_all(&module), false).total;
    assert_eq!(total.into_iter().collect::<Vec<_>>(), ["mix"]);
}
