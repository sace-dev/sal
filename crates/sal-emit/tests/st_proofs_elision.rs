//! Wave 1D-ST: `sal emit st --proofs` drops the `SAL_FAULT` / `SAL_FAULT_CODE` checks of
//! certified sites only. Facts must match the exact `FIR` hash of the module resolved for
//! `TargetId::St` (a `target(st)` override under its own spec name); unproved sibling sites,
//! stale, forged, foreign-target or SMT-only facts keep every runtime check.

mod common;

use common::{check_sal, output_text, require_matiec};
use sal_core::ast::Module;
use sal_core::{TargetId, expand_module_target_overrides_for_spec, target_override_spec_name};
use sal_emit::emit::{EmitProofs, emit_module_with_proofs};
use sal_emit::{EmitTarget, emit_module};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{FirModule, ObligationSite, SiteKind, lower_spec_to_fir_partial};
use sal_mir::spec::lower_module_to_spec_mir;

/// Every elidable body site kind `FIR` proves (no floats) in one function.
const KERNEL: &str = "function kernel(a: Int32, b: Int32, i: Int32, n: UInt32) returns Int32
  var xs: Array<Int32, 4> = [1, 2, 3, 4]
  arraySet(edit xs, i, a)
  let s = a + b
  let d = a - b
  let m = a * b
  let q = a / b
  let r = a % b
  let g = -a
  let h = a << 3
  let k = rotateLeft(n, n)
  let t = (s as Int8) as Int32
  return arrayGet(xs, i) + s + d + m + q + r + g + h + (k as Int32) + t
end
";

/// The checked helpers `KERNEL` needs without proofs (each raises `SAL_FAULT`).
const KERNEL_HELPERS: [&str; 10] = [
    "SAL_IDX_DINT(", "SAL_ADD_DINT(", "SAL_SUB_DINT(", "SAL_MUL_DINT(", "SAL_DIV_DINT(", "SAL_MOD_DINT(",
    "SAL_NEG_DINT(", "SAL_SHL_DINT_", "SAL_ROL_UDINT_UDINT(", "SAL_CAST_DINT_TO_SINT(",
];

const GUARD: &str = "IF SAL_FAULT THEN RETURN; END_IF;";

fn fir(module: &Module) -> FirModule {
    let spec = lower_module_to_spec_mir(module, None).unwrap_or_else(|e| panic!("spec: {e}"));
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "FIR skipped {skipped:?}");
    fir
}

/// Facts recording, at `trust`, every site `pick` selects of every function of `fir`.
fn facts(fir: &FirModule, trust: FactTrust, pick: &dyn Fn(&ObligationSite) -> bool) -> ProvedFacts {
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let sites = f.sites.iter().filter(|s| pick(s)).map(|s| (s.id, trust)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(fir, f), elide_sites: sites });
    }
    out
}

fn emit_proved(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> String {
    let proofs = EmitProofs { facts, entries: None, allow_smt };
    emit_module_with_proofs(module, EmitTarget::St, &proofs).unwrap_or_else(|e| panic!("emit ST --proofs: {e}"))
}

fn plain(module: &Module) -> String {
    emit_module(module, EmitTarget::St).unwrap_or_else(|e| panic!("emit ST: {e}"))
}

/// The `FUNCTION name` POU of `st`.
fn pou<'s>(st: &'s str, name: &str) -> &'s str {
    let start = st.find(&format!("FUNCTION {name} :")).unwrap_or_else(|| panic!("no FUNCTION {name}:\n{st}"));
    let rest = &st[start..];
    &rest[..rest.find("END_FUNCTION").unwrap_or(rest.len())]
}

/// `iec2c` accepts `st` (a missing MatIEC fails closed unless `SAL_ALLOW_MISSING_TOOLS` allows it).
fn matiec_accepts(st: &str, label: &str) {
    if let Some(tool) = require_matiec() {
        let out = tool.run_iec2c(st, label);
        assert!(out.status.success(), "iec2c rejected `{label}`:\n{}\n{st}", output_text(&out));
    }
}

#[test]
fn certified_sites_drop_every_sal_fault_guard() {
    let module = check_sal(KERNEL);
    let base = plain(&module);
    let body = pou(&base, "kernel");
    for helper in KERNEL_HELPERS {
        assert!(body.contains(helper), "unproved ST must call `{helper}`:\n{base}");
    }
    let st = emit_proved(&module, &facts(&fir(&module), FactTrust::Certified, &|_| true), false);
    let body = pou(&st, "kernel");
    for helper in KERNEL_HELPERS {
        assert!(!body.contains(helper), "certified site still calls `{helper}`:\n{st}");
    }
    assert_eq!(body.matches(GUARD).count(), 1, "only the entry guard may remain:\n{st}");
    assert!(!st.contains("SAL_FAULT := TRUE"), "no fault can be raised any more:\n{st}");
    for direct in ["(a + b)", "(a - b)", "(a * b)", "(a / b)", "(a MOD b)", "-(a)", "DINT_TO_SINT(", ":= i;\n", "xs[SAL_TEMP_", "SHL(DINT_TO_DWORD(a), 3)"] {
        assert!(body.contains(direct), "expected direct ST `{direct}`:\n{st}");
    }
    assert!(st.contains("FUNCTION SAL_ROL_UDINT_UDINT_NC : UDINT"), "{st}");
    assert!(st.len() < base.len() && st.lines().count() < base.lines().count(), "--proofs ST must be smaller");
    matiec_accepts(&st, "st_proofs_kernel");

    // Regression: certified arraySet captures non-literal index once into a DINT temp before
    // field-by-field aggregate init_into, so mutating field `a` cannot change the slot for `b`.
    let rec_src = "record Pair\n  a: Int32\n  b: Int32\nend\n\nfunction writePair(edit xs: Array<Pair, 4>, i: Int32) returns Int32\n  arraySet(edit xs, i, Pair(a: 99, b: 2))\n  return arrayGet(xs, 0).b\nend\n";
    let rec_mod = check_sal(rec_src);
    let rec_st = emit_proved(&rec_mod, &facts(&fir(&rec_mod), FactTrust::Certified, &|_| true), false);
    let wbody = pou(&rec_st, "writePair");
    assert!(wbody.contains("SAL_TEMP_0 := i;"), "index must be captured into temp:\n{rec_st}");
    assert!(wbody.contains("xs[SAL_TEMP_0].a := 99;"), "field a must use captured temp:\n{rec_st}");
    assert!(wbody.contains("xs[SAL_TEMP_0].b := 2;"), "field b must use captured temp:\n{rec_st}");
    matiec_accepts(&rec_st, "st_proofs_array_set_capture");
}

#[test]
fn an_unproved_sibling_site_keeps_its_check() {
    let module = check_sal(KERNEL);
    let unproved = |s: &ObligationSite| matches!(s.kind, SiteKind::MulOverflow | SiteKind::ArrayBounds);
    let st = emit_proved(&module, &facts(&fir(&module), FactTrust::Certified, &|s| !unproved(s)), false);
    let body = pou(&st, "kernel");
    assert!(body.contains("SAL_MUL_DINT(a, b, SAL_FAULT, SAL_FAULT_CODE)"), "{st}");
    assert!(body.contains("SAL_IDX_DINT(i, 4, SAL_FAULT, SAL_FAULT_CODE)"), "{st}");
    assert!(st.contains("SAL_FAULT_CODE := 1;") && st.contains("SAL_FAULT_CODE := 5;"), "{st}");
    // Every checked call is still followed by its guard; the certified siblings are plain ST.
    assert_eq!(body.matches(GUARD).count(), 1 + body.matches("SAL_FAULT, SAL_FAULT_CODE)").count(), "{st}");
    for gone in ["SAL_ADD_DINT(", "SAL_SUB_DINT(", "SAL_DIV_DINT(", "SAL_NEG_DINT("] {
        assert!(!body.contains(gone), "{st}");
    }
}

#[test]
fn stale_forged_and_smt_only_facts_keep_every_check() {
    let module = check_sal(KERNEL);
    let base = plain(&module);
    let fir = fir(&module);
    let none = ProvedFacts::default();
    // Forged MAC-valid facts naming a wrong hash, and facts recorded for a one-byte edit.
    let mut forged = facts(&fir, FactTrust::Certified, &|_| true);
    for f in forged.functions.values_mut() {
        f.fir_hash[0] ^= 0x01;
    }
    let edited = check_sal(&KERNEL.replace("a << 3", "a << 4"));
    let stale = facts(&self::fir(&edited), FactTrust::Certified, &|_| true);
    let smt = facts(&fir, FactTrust::SmtChecked, &|_| true);
    for (label, facts, allow_smt) in [("none", &none, false), ("forged", &forged, false), ("stale", &stale, false), ("smt", &smt, true)] {
        assert_eq!(emit_proved(&module, facts, allow_smt), base, "`{label}` facts must elide nothing");
    }
}

/// `AND`'s right operand runs only where its left operand lets it, so a check certified there
/// must not be evaluated eagerly in the ST expression.
#[test]
fn an_elided_right_operand_stays_short_circuited() {
    let module = check_sal(
        "function gate(a: Int32, b: Int32) returns Bool
  return a < 100 and a + b > 3
end
",
    );
    let st = emit_proved(&module, &facts(&fir(&module), FactTrust::Certified, &|_| true), false);
    let body = pou(&st, "gate");
    assert!(!body.contains("SAL_ADD_DINT("), "{st}");
    let (_, cond) = body.split_once("IF SAL_TEMP_0 THEN").unwrap_or_else(|| panic!("conditional right operand:\n{st}"));
    assert!(cond.contains("(a + b)"), "{st}");
}

const OVERRIDE: &str = "function bump(x: Int32) returns Int32
  requires x >= 0 and x <= 100
default
  return x + 1
target(st)
  return x * 2
target(c)
  return x * 2
end
";

#[test]
fn target_st_override_verifies_against_its_own_st_fir_hash() {
    let module = check_sal(OVERRIDE);
    let base = plain(&module);
    assert!(pou(&base, "bump").contains("SAL_MUL_DINT(x, 2, SAL_FAULT, SAL_FAULT_CODE)"), "{base}");
    let expanded = fir(&expand_module_target_overrides_for_spec(&module));
    let all = facts(&expanded, FactTrust::Certified, &|_| true);
    let only = |name: &str| {
        let mut out = ProvedFacts::default();
        out.functions.extend(all.functions.iter().filter(|(n, _)| *n == name).map(|(n, f)| (n.clone(), f.clone())));
        assert_eq!(out.functions.len(), 1, "no FIR function `{name}`");
        out
    };
    let st = emit_proved(&module, &only(&target_override_spec_name("bump", TargetId::St)), false);
    let body = pou(&st, "bump");
    assert!(!body.contains("SAL_MUL_DINT(") && body.contains("(x * 2)"), "{st}");
    // The exported `requires` is still checked at runtime.
    assert!(body.contains("SAL_FAULT_CODE := 4;") || st.contains("SAL_FAULT_CODE := 4;"), "{st}");
    matiec_accepts(&st, "st_proofs_override");
    // The default body's facts and the identical `target(c)` body's facts are not ST's.
    for foreign in ["bump".to_string(), target_override_spec_name("bump", TargetId::C11)] {
        assert_eq!(emit_proved(&module, &only(&foreign), false), base, "`{foreign}` facts must not elide ST checks");
    }
}
