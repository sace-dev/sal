//! `FIR` lowering, contract side-table, obligation sites, and the canonical printer, over the
//! real `worth-authz` kernel (`fir_lower_kernel`) and a small contract module.

mod fir_lower_kernel;

use fir_lower_kernel::kernel_source;
use sal_core::ast::{Item, Module};
use sal_mir::fir::{FaultKind, FirError, FirExpr, FirModule, SiteKind, SitePart, fn_obligation_sites, lower_fir_fn, lower_module_to_fir, lower_spec_to_fir, print_fir_fn};
use sal_mir::mir::{obligation_sites, retain_reachable_items};
use sal_mir::spec::{SPEC_ENSURES_PREFIX, is_spec_predicate, lower_module_to_spec_mir};
use sal_mir::lower_module_to_mir;
use std::collections::BTreeSet;

const CONTRACTS_SAL: &str = r"
record Rights
  builtin: UInt16
  custom: UInt64
end

function holdsBuiltin(rights: Rights, bit: UInt16) returns Bool
  return bit < 16 and ((rights.builtin >> bit) & 1) == 1
end

function positive(x: UInt64) returns Bool
  return x > 0
end

function bump(edit total: UInt64, by: UInt64) returns Unit
  requires positive(by)
  ensures total == old(total) + by
do
  total = total + by
end

function bumpTwice(start: UInt64) returns UInt64
  var t = start
  bump(edit t, 1)
  bump(edit t, 2)
  return t
end

function safeRatio(a: Int, b: Int) returns Bool
  return b == 0 or a / b > 1
end

function unrelated(x: Int) returns Int
  return x * 2
end

choice Grant
  Allow(level: UInt16)
  Deny
end

function grantLevel(g: Grant) returns UInt16
  return match g
    case Allow(level)
      level
    else
      0
  end
end
";

const UNSUPPORTED_SAL: &str = r"
function countdown(n: Int) returns Int
  var i = n
  while i > 0
    i = i - 1
  end
  return i
end

function half(x: Float) returns Float
  return x / 2.0
end

function fine(x: Int) returns Int
  return x + 1
end
";

const TREE_SHAKE_SAL: &str = r"
function isSmall(x: Int) returns Bool
  return x < 100
end

function clamp(x: Int) returns Int
  ensures isSmall(result)
  if x < 100
    return x
  else
    return 99
  end
end

function noise(x: Int) returns Int
  return x
end
";

fn check_sal(src: &str) -> Module {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    sal_core::check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}"));
    module
}

fn fir(src: &str) -> FirModule {
    lower_module_to_fir(&check_sal(src), None).unwrap_or_else(|e| panic!("FIR: {e}"))
}

fn print_named(src: &str, name: &str) -> String {
    let m = fir(src);
    let f = m.function(name).unwrap_or_else(|| panic!("no FIR fn `{name}`"));
    print_fir_fn(&m, f)
}

/// Every `Check` in `e` as `(site, fault)`, in tree order (duplicated continuations repeat).
fn checks(e: &FirExpr, out: &mut Vec<(u32, FaultKind)>) {
    match e {
        FirExpr::Check { site, cond, fault, then } => {
            out.push((site.0, *fault));
            checks(cond, out);
            checks(then, out);
        }
        FirExpr::Let { value, body, .. } => {
            checks(value, out);
            checks(body, out);
        }
        FirExpr::Ite { cond, then_e, else_e } => [cond, then_e, else_e].into_iter().for_each(|x| checks(x, out)),
        FirExpr::Match { scrutinee, arms } => {
            checks(scrutinee, out);
            arms.iter().for_each(|a| checks(&a.body, out));
        }
        FirExpr::Forall { lo, hi, body, .. } | FirExpr::Exists { lo, hi, body, .. } => [lo, hi, body].into_iter().for_each(|x| checks(x, out)),
        FirExpr::While { cond, invariants, decreases, body, init, .. } => {
            checks(cond, out);
            for x in init.iter().chain(invariants).chain(decreases.as_deref()) { checks(x, out); }
            checks(body, out);
        }
        FirExpr::ForRange { start, end, init, body, invariants, .. } => {
            invariants.iter().for_each(|x| checks(x, out));
            [start, end, body].into_iter().for_each(|x| checks(x, out));
            init.iter().for_each(|x| checks(x, out));
        }
        FirExpr::Field { base, .. } | FirExpr::Ret(base) => checks(base, out),
        FirExpr::With { base, value, .. } => [base, value].into_iter().for_each(|x| checks(x, out)),
        FirExpr::Ctor { fields, .. } => fields.iter().for_each(|(_, v)| checks(v, out)),
        FirExpr::Call { args, .. } | FirExpr::Requires { args, .. } | FirExpr::Tuple(args) | FirExpr::Array(args) | FirExpr::Prim { args, .. } => {
            args.iter().for_each(|x| checks(x, out));
        }
        FirExpr::Lit(_) | FirExpr::Var(_) | FirExpr::Default(_) => {}
    }
}

fn all_checks(e: &FirExpr) -> Vec<(u32, FaultKind)> {
    let mut out = Vec::new();
    checks(e, &mut out);
    out
}

/// The first `Ite` reached through `Let` values / bodies.
fn first_ite(e: &FirExpr) -> Option<(&FirExpr, &FirExpr, &FirExpr)> {
    match e {
        FirExpr::Ite { cond, then_e, else_e } => Some((cond, then_e, else_e)),
        FirExpr::Let { value, body, .. } => first_ite(value).or_else(|| first_ite(body)),
        FirExpr::Ret(v) => first_ite(v),
        _ => None,
    }
}

#[test]
fn whole_worth_authz_kernel_lowers_to_deterministic_fir() {
    let src = kernel_source();
    let module = check_sal(&src);
    let spec = lower_module_to_spec_mir(&module, None).expect("spec MIR");
    let a = lower_spec_to_fir(&spec).expect("kernel FIR");
    let fn_count = module.items.iter().filter(|i| matches!(i, Item::Fn(_))).count();
    assert_eq!(a.functions.len(), fn_count, "every kernel function lowers");
    assert_eq!(fn_count, 30);
    let b = lower_module_to_fir(&check_sal(&src), None).expect("kernel FIR again");
    for (fa, fb) in a.functions.iter().zip(&b.functions) {
        assert_eq!(print_fir_fn(&a, fa), print_fir_fn(&b, fb), "`{}` prints byte-identically across runs", fa.name);
    }
    for f in &a.functions {
        assert_eq!(fn_obligation_sites(&spec, &f.name).expect("sites"), f.sites, "{}", f.name);
        let mut found: BTreeSet<u32> = all_checks(&f.body).into_iter().map(|(s, _)| s).collect();
        for c in f.requires.iter().chain(&f.ensures) {
            found.extend(all_checks(&c.body).into_iter().map(|(s, _)| s));
            found.extend(c.site.map(|s| s.0));
        }
        let expected: BTreeSet<u32> = f.sites.iter().map(|s| s.id.0).collect();
        assert_eq!(found, expected, "`{}`: every trapping op has exactly its explicit check", f.name);
        for (site, fault) in all_checks(&f.body) {
            assert_eq!(fault, FaultKind::of_site(f.sites[site as usize].kind), "`{}` s{site}", f.name);
        }
        let body_kinds: Vec<SiteKind> = f.sites.iter().filter(|s| s.part == SitePart::Body && s.kind != SiteKind::Requires).map(|s| s.kind).collect();
        let mir = spec.mir.function(&f.name).expect("spec MIR fn");
        let plain: Vec<SiteKind> = obligation_sites(mir).into_iter().map(|s| s.kind).collect();
        assert_eq!(body_kinds, plain, "`{}`: contract-free numbering agrees with obligation_sites", f.name);
    }
}

#[test]
fn short_circuit_guards_rhs_checks() {
    let kernel = lower_module_to_fir(&check_sal(&kernel_source()), None).expect("kernel FIR");
    for name in ["holdsBuiltin", "holdsCustom"] {
        let f = kernel.function(name).expect(name);
        assert_eq!(f.sites.iter().map(|s| s.kind).collect::<Vec<_>>(), [SiteKind::ShiftCount], "{name}");
        let (cond, then_e, else_e) = first_ite(&f.body).unwrap_or_else(|| panic!("{name}: `and` must lower to Ite"));
        assert!(all_checks(cond).is_empty(), "{name}: the guard itself cannot trap");
        assert_eq!(all_checks(then_e).len(), 1, "{name}: the shift check runs only when the guard holds");
        assert!(matches!(else_e, FirExpr::Lit(sal_mir::fir::FirLit::Bool(false))), "{name}: `a and b` is Ite(a, b, false)");
    }
    let m = fir(CONTRACTS_SAL);
    let ratio = m.function("safeRatio").expect("safeRatio");
    let (cond, then_e, else_e) = first_ite(&ratio.body).expect("`or` must lower to Ite");
    assert!(all_checks(cond).is_empty() && all_checks(then_e).is_empty());
    assert!(matches!(then_e, FirExpr::Lit(sal_mir::fir::FirLit::Bool(true))), "`a or b` is Ite(a, true, b)");
    let faults: Vec<FaultKind> = all_checks(else_e).into_iter().map(|(_, f)| f).collect();
    assert_eq!(faults, [FaultKind::DivZero, FaultKind::Overflow], "`a / b` checks b != 0, then MIN / -1 (overflow)");
}

#[test]
fn contracts_keep_requires_ensures_and_old_apart() {
    let kernel = lower_module_to_fir(&check_sal(&kernel_source()), None).expect("kernel FIR");
    let charge = kernel.function("charge").expect("charge");
    assert_eq!((charge.requires.len(), charge.ensures.len()), (1, 0));
    assert_eq!(charge.requires[0].site, None, "own requires clauses are assumptions");
    let kinds: Vec<SiteKind> = charge.sites.iter().map(|s| s.kind).collect();
    assert_eq!(kinds, [SiteKind::SubOverflow, SiteKind::AddOverflow]);
    let field_bits = kernel.function("fieldBits").expect("fieldBits");
    assert_eq!(field_bits.ensures.len(), 2);
    for (i, c) in field_bits.ensures.iter().enumerate() {
        let site = c.site.expect("ensures clause site");
        assert_eq!(field_bits.sites[site.0 as usize].kind, SiteKind::Ensures);
        assert_eq!(field_bits.sites[site.0 as usize].part, SitePart::Ensures(u32::try_from(i).expect("i")));
        assert_eq!(c.params.len(), 3, "policy, rights, result");
    }
    let oracle = kernel.function("oracleCharge").expect("oracleCharge");
    let req: Vec<_> = oracle.sites.iter().filter(|s| s.kind == SiteKind::Requires).map(|s| s.callee.clone()).collect();
    assert_eq!(req, [Some(("charge".to_string(), 0))], "callers check the callee's requires");

    let module = check_sal(CONTRACTS_SAL);
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    let bump = spec.contract("bump").expect("bump contract");
    assert_eq!(bump.old_params, ["total"]);
    assert!(!bump.has_result);
    assert_eq!(bump.ensures_params(&["total".to_string(), "by".to_string()]), ["total", "by", "__old_total"]);
    let m = lower_spec_to_fir(&spec).expect("FIR");
    let f = m.function("bump").expect("bump");
    assert!(f.params[0].edit && !f.params[1].edit);
    assert_eq!(f.ensures[0].params.len(), 3);
    let ens_sites: Vec<(SiteKind, SitePart)> = f.sites.iter().filter(|s| matches!(s.part, SitePart::Ensures(_))).map(|s| (s.kind, s.part)).collect();
    assert_eq!(ens_sites, [(SiteKind::AddOverflow, SitePart::Ensures(0)), (SiteKind::Ensures, SitePart::Ensures(0))], "old(total) + by is checked inside the clause");
    let text = print_fir_fn(&m, f);
    assert!(text.contains("(ret (tuple unit"), "an edit function returns its updated parameters:\n{text}");
    let twice = m.function("bumpTwice").expect("bumpTwice");
    let req: Vec<u32> = twice.sites.iter().filter(|s| s.kind == SiteKind::Requires).map(|s| s.id.0).collect();
    assert_eq!(req.len(), 2, "one requires check per call");
    let twice_text = print_fir_fn(&m, twice);
    assert!(twice_text.matches("(requires bump#0").count() == 2, "{twice_text}");
    // Executable MIR is untouched: its contract traps stay indistinguishable `Contract` sites.
    let exec = lower_module_to_mir(&module, None).expect("executable MIR");
    let exec_kinds: Vec<SiteKind> = obligation_sites(exec.function("bump").expect("bump")).into_iter().map(|s| s.kind).collect();
    assert_eq!(exec_kinds.iter().filter(|k| **k == SiteKind::Contract).count(), 2, "{exec_kinds:?}");
}

#[test]
fn canonical_printer_is_alpha_normal_and_change_sensitive() {
    let kernel = kernel_source();
    let base = |name: &str| print_named(&kernel, name);
    let strictest = base("strictest");
    assert_eq!(strictest, base("strictest"), "repeat runs are byte-identical");
    assert!(!strictest.contains("fold") && !strictest.contains("policies"), "local names never leak:\n{strictest}");
    let renamed = kernel
        .replace("var fold: PolicyFold", "var acc: PolicyFold")
        .replace("    fold = stricter(fold, sliceGet(policies, i))", "    acc = stricter(acc, sliceGet(ps, k))")
        .replace("  for i in 0..sliceLength(policies)\n    acc", "  for k in 0..sliceLength(ps)\n    acc")
        .replace("  return fold\nend\n\nfunction feed", "  return acc\nend\n\nfunction feed")
        .replace("function strictest(policies: Slice<FieldPolicy>)", "function strictest(ps: Slice<FieldPolicy>)");
    assert_ne!(renamed, kernel, "the rename must apply");
    assert_eq!(print_named(&renamed, "strictest"), strictest, "alpha-equivalent bodies print identically");

    let charge = base("charge");
    let body = kernel.replace("return Some(charged + cost)", "return Some(cost + charged)");
    assert_ne!(print_named(&body, "charge"), charge, "a body change changes the print");
    let contract = kernel.replace("requires charged <= budget", "requires charged < budget");
    assert_ne!(print_named(&contract, "charge"), charge, "a contract change changes the print");
    let holds = print_named(CONTRACTS_SAL, "holdsBuiltin");
    for edit in ["  custom: UInt32\nend", "  extra: UInt64\nend", "  customBits: UInt64\nend"] {
        let field = CONTRACTS_SAL.replacen("  custom: UInt64\nend", edit, 1);
        assert_ne!(print_named(&field, "holdsBuiltin"), holds, "reachable record field change `{edit}` changes the print");
    }
    let level = print_named(CONTRACTS_SAL, "grantLevel");
    for edit in ["  Allow(level: UInt16)\n  Revoked\n  Deny\n", "  Deny\n  Allow(level: UInt16)\n", "  Allow(level: UInt16)\n  Deny(code: Bool)\n"] {
        let choice = CONTRACTS_SAL.replacen("  Allow(level: UInt16)\n  Deny\n", edit, 1);
        assert_ne!(print_named(&choice, "grantLevel"), level, "reachable choice change `{edit}` changes the print");
    }
    let holds = base("holdsBuiltin");
    let unrelated = kernel.replace("function readBit() returns UInt16\n  return 0", "function readBit() returns UInt16\n  return 7");
    assert_ne!(unrelated, kernel);
    assert_eq!(print_named(&unrelated, "holdsBuiltin"), holds, "an unreachable change leaves the print alone");
}

#[test]
fn unsupported_features_fail_explicitly() {
    let module = check_sal(UNSUPPORTED_SAL);
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    let err = lower_fir_fn(&spec, "countdown").expect_err("while is unsupported");
    assert!(matches!(&err, FirError::Unsupported { feature, fn_name } if feature.contains("while") && fn_name == "countdown"), "{err}");
    let err = lower_fir_fn(&spec, "half").expect_err("floats are unsupported");
    assert!(matches!(&err, FirError::Unsupported { feature, .. } if feature.contains("floating")), "{err}");
    assert!(lower_fir_fn(&spec, "fine").is_ok());
    assert!(matches!(lower_fir_fn(&spec, "missing"), Err(FirError::UnknownFunction(_))));
    assert!(lower_module_to_fir(&module, None).is_err(), "module lowering is strict");
}

#[test]
fn entry_tree_shaking_keeps_contract_helpers() {
    let module = check_sal(TREE_SHAKE_SAL);
    let kept = retain_reachable_items(&module, &["clamp"]).expect("retain");
    let names: BTreeSet<&str> = kept.items.iter().map(Item::name).collect();
    assert!(names.contains("isSmall") && !names.contains("noise"), "{names:?}");
    let exec = lower_module_to_mir(&module, Some(&["clamp"])).expect("exec MIR");
    assert!(exec.function("isSmall").is_some() && exec.function("noise").is_none());
    let spec = lower_module_to_spec_mir(&module, Some(&["clamp"])).expect("spec");
    let fns: BTreeSet<&str> = spec.mir.functions.iter().map(|f| f.name.as_str()).collect();
    let pred = format!("{SPEC_ENSURES_PREFIX}clamp#0");
    assert_eq!(fns, BTreeSet::from(["clamp", "isSmall", pred.as_str()]));
    let m = lower_spec_to_fir(&spec).expect("FIR");
    let clamp = m.function("clamp").expect("clamp");
    assert_eq!(clamp.ensures.len(), 1);
    assert!(print_fir_fn(&m, clamp).contains("(call isSmall"), "the ensures clause calls its spec helper");
}

/// Red-team #3 P1-1: contracts of functions inside a `namespace`.
const NS_CONTRACT_SAL: &str = "namespace bank\n  public function withdraw(balance: Int, amount: Int) returns Int\n    requires amount >= 0 and amount <= balance\n    ensures result >= 0\n    return balance - amount\n  end\n  public function fee(x: Int32) returns Int32\n    ensures result > 100\n    return 0\n  end\nend\n";

#[test]
fn namespaced_functions_keep_their_contracts() {
    let module = check_sal(NS_CONTRACT_SAL);
    for entries in [None, Some(&["bank::withdraw", "bank::fee"][..]), Some(&["sal_ns_4bank3fee"][..])] {
        let spec = lower_module_to_spec_mir(&module, entries).expect("spec");
        let preds: Vec<&String> = spec.contracts.values().flat_map(|c| c.requires.iter().chain(&c.ensures)).collect();
        assert!(preds.iter().all(|p| is_spec_predicate(p) && spec.mir.function(p).is_some()), "{entries:?}: {:?}", spec.contracts);
        let fir = lower_spec_to_fir(&spec).expect("FIR");
        assert!(fir.functions.iter().all(|f| !is_spec_predicate(&f.name) && !f.name.contains('#')), "{entries:?}: no stray predicate functions");
        let fee = fir.function("bank::fee").expect("fee");
        assert!(fee.ensures.len() == 1 && fee.sites.iter().any(|s| s.part == SitePart::Ensures(0)), "{entries:?}: fee keeps its ensures");
        if entries.is_none_or(|e| e.len() == 2) {
            let w = fir.function("bank::withdraw").expect("withdraw");
            assert_eq!((w.requires.len(), w.ensures.len(), spec.requires_count("bank::withdraw")), (1, 1, 1), "{entries:?}");
        }
    }
}

#[test]
fn quantified_contracts_and_loop_specs_are_alpha_normal() {
    let src = r"
function bounded(n: Int) returns Int
  requires forall outer in 0..n => exists inner in outer..n => inner == outer
  var idx = 0
  while idx < n
    invariant idx <= n
    invariant forall t in 0..idx => t < n
    decreases n - idx
    idx = idx + 1
  end
  for j in 0..n
    invariant j >= 0
    idx = idx + 0
  end
  return idx
end
";
    let printed = print_named(src, "bounded");
    for form in ["(forall ", "(exists ", "(while ", "(decreases ", "(for "] {
        assert!(printed.contains(form), "{form} missing: {printed}");
    }
    assert_eq!(printed.matches("(invariant ").count(), 3);
    let renamed = src.replace("outer", "a").replace("inner", "b").replace("idx", "cursor");
    assert_eq!(printed, print_named(&renamed, "bounded"));
    assert_ne!(printed, print_named(&src.replace("n - idx", "n"), "bounded"));
}
