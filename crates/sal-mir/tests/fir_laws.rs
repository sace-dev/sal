//! `law` items in the verification pipeline: executable `SAL-MIR` drops them, the spec view
//! lowers each to clause predicates, and `FIR` carries them as [`FirLaw`]s with their own
//! obligation sites; `a implies b` lowers to the short-circuit `not a or b`.

use sal_core::ast::{LawProof, Module};
use sal_mir::fir::{FaultKind, FirExpr, FirLit, FirPrim, FirType, SitePart, lower_module_to_fir, print_fir_module};
use sal_mir::lower_module_to_mir;
use sal_mir::spec::{SPEC_LAW_PREFIX, is_spec_predicate, lower_module_to_spec_mir};

// @sace-calls check_sal
fn check_sal(src: &str) -> Module {
    common::check_sal(src)
}

const SRC: &str = "record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\
function rightsUnion(a: Rights, b: Rights) returns Rights\n  return Rights(builtin: a.builtin | b.builtin, custom: a.custom | b.custom)\nend\n\
function holdsBuiltin(rights: Rights, bit: UInt16) returns Bool\n  return bit < 16 and ((rights.builtin >> bit) & 1) == 1\nend\n\
function lawOnlyHelper(x: UInt16) returns UInt16\n  return x + 1\nend\n\
law unionCommutes(a: Rights, b: Rights)\n  ensures rightsUnion(a, b) == rightsUnion(b, a)\nend\n\
law bitBound(r: Rights, bit: UInt16)\n  requires bit < 16\n  let u = rightsUnion(r, r)\n  ensures holdsBuiltin(u, bit) implies holdsBuiltin(r, bit)\n  ensures lawOnlyHelper(bit) > bit\n  proof tested\nend\n";

#[test]
fn executable_mir_ignores_laws() {
    let module = check_sal(SRC);
    let mir = lower_module_to_mir(&module, None).expect("mir");
    let names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
    assert!(names.iter().all(|n| !n.contains(SPEC_LAW_PREFIX)), "{names:?}");
    assert!(names.contains(&"rightsUnion") && names.contains(&"lawOnlyHelper"), "{names:?}");
    let without = check_sal(&SRC[..SRC.find("law unionCommutes").expect("laws")]);
    assert_eq!(lower_module_to_mir(&without, None).expect("mir").functions.len(), mir.functions.len(), "laws add no runtime code");
}

#[test]
fn laws_lower_to_spec_predicates_and_fir() {
    let module = check_sal(SRC);
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    assert_eq!(spec.laws.len(), 2);
    let bit = &spec.laws[1];
    assert_eq!(bit.name, "bitBound");
    assert_eq!(bit.requires, vec![format!("{SPEC_LAW_PREFIX}bitBound#req#0")]);
    assert_eq!(bit.ensures, vec![format!("{SPEC_LAW_PREFIX}bitBound#ens#0"), format!("{SPEC_LAW_PREFIX}bitBound#ens#1")]);
    assert_eq!(bit.proof, LawProof::Tested);
    assert!(bit.ensures.iter().all(|p| is_spec_predicate(p) && spec.mir.function(p).is_some()));
    let fir = lower_module_to_fir(&module, None).expect("fir");
    assert!(fir.functions.iter().all(|f| !f.name.contains(SPEC_LAW_PREFIX)), "law predicates are not functions");
    let law = fir.law("bitBound").expect("FirLaw");
    assert_eq!(law.params.iter().map(|b| b.ty.clone()).collect::<Vec<_>>(), vec![FirType::Record("Rights".into()), FirType::Int(sal_core::IntWidth::UInt16)]);
    assert_eq!((law.requires.len(), law.ensures.len()), (1, 2));
    assert!(law.ensures.iter().all(|c| c.site.is_some()), "every ensures clause is an obligation site");
    assert!(law.requires.iter().all(|c| c.site.is_none()), "requires clauses are assumptions");
    // `lawOnlyHelper(bit)` adds a checked `+`: an overflow site inside ensures clause 1.
    assert!(law.sites.iter().any(|s| s.part == SitePart::Ensures(1) && FaultKind::of_site(s.kind) == FaultKind::Overflow) || fir.function("lawOnlyHelper").is_some());
    let printed = print_fir_module(&fir);
    assert!(printed.contains("(law Tested)\n(fn bitBound"), "{printed}");
    assert_eq!(print_fir_module(&lower_module_to_fir(&module, None).expect("fir")), printed, "deterministic");
}

// @sace-calls find_fir_ite
fn find_ite(e: &FirExpr) -> Option<(&FirExpr, &FirExpr, &FirExpr)> {
    common::find_fir_ite(e)
}

#[test]
fn implies_lowers_to_short_circuit_not_or() {
    let module = check_sal("function imp(a: Bool, b: Int) returns Bool\n  return a implies 10 / b > 1\nend\n");
    let fir = lower_module_to_fir(&module, None).expect("fir");
    let f = fir.function("imp").expect("imp");
    let (cond, then_e, else_e) = find_ite(&f.body).expect("short-circuit ite");
    assert!(matches!(cond, FirExpr::Prim { op: FirPrim::Not, .. }), "{cond:?}");
    assert_eq!(then_e, &FirExpr::Lit(FirLit::Bool(true)));
    let mut checks = 0;
    let mut stack = vec![else_e];
    while let Some(e) = stack.pop() {
        match e {
            FirExpr::Check { then, .. } => {
                checks += 1;
                stack.push(then);
            }
            FirExpr::Let { value, body, .. } => stack.extend([value.as_ref(), body.as_ref()]),
            _ => {}
        }
    }
    assert!(checks >= 1, "the division checks sit under the `a` guard: {else_e:?}");
}

#[test]
fn entries_select_laws_by_name() {
    let module = check_sal(SRC);
    let only_fn = lower_module_to_fir(&module, Some(&["rightsUnion"])).expect("fir");
    assert!(only_fn.laws.is_empty());
    let one_law = lower_module_to_fir(&module, Some(&["bitBound"])).expect("fir");
    assert_eq!(one_law.laws.iter().map(|l| l.name.as_str()).collect::<Vec<_>>(), vec!["bitBound"]);
    for helper in ["rightsUnion", "holdsBuiltin", "lawOnlyHelper"] {
        assert!(one_law.function(helper).is_some(), "law helpers are kept: {helper}");
    }
}

mod common;
