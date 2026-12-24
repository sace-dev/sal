//! Unit tests of [`super`]: certified single-variant helpers lose their dead `Err` arms and are
//! unboxed, single-variant internal choices are erased, and every unproved, tampered, exported or
//! `SMT`-only case leaves the module exactly as [`link_proved`] alone would.

use super::{VariantThin, link_proved_thin};
use crate::elide::{PlainLowering, elide_proved_for_target, link_proved};
use crate::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use crate::fir::lower_spec_to_fir_partial;
use crate::mir::refs::{expr_children, for_each_stmt, stmt_parts};
use crate::mir::{MirExpr, MirExprKind, MirModule, MirStmt, MirType, lower_module_to_mir, verify_mir_native};
use crate::opt::{ProvedVariant, ensures_variant};
use crate::spec::lower_module_to_spec_mir;
use sal_core::ast::{BinOp, ContractClause, Item, Module};

/// `half` never returns `Err` under its `requires` (Lean-certified in the forged facts), and
/// `run` meets that `requires` before calling it.
const HALF: &str = "function half(x: Int) returns Result<Int, Int>\n  requires x >= 0\n  ensures isOk(result)\ndo\n  if x < 0\n    return Err(x)\n  end\n  return Ok(x / 2)\nend\n\
function run(x: Int) returns Int\ndo\n  if x < 0\n    return 0\n  end\n  match half(x)\n    case Ok(v)\n      return v + 1\n    case Err(e)\n      return e - 1000\n  end\nend\n";

/// `Square` is never built, so `Shape` keeps one variant; `wrap` always returns `Some`.
const SHAPE: &str = "choice Shape\n  Circle(r: Int)\n  Square(s: Int)\nend\n\
function mk(x: Int) returns Shape\ndo\n  return Circle(r: x)\nend\n\
function area(s: Shape) returns Int\ndo\n  match s\n    case Circle(r)\n      return r * 3\n    case Square(q)\n      return q * q\n  end\nend\n\
function wrap(x: Int) returns Option<Int>\ndo\n  return Some(x + 1)\nend\n\
function run(x: Int) returns Int\ndo\n  let k = x & 1023\n  match wrap(k)\n    case Some(v)\n      return area(mk(v))\n    case None\n      return 0 - 1\n  end\nend\n";

const RUN: &[&str] = &["run"];

fn checked(src: &str) -> Result<Module, String> {
    let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
    sal_core::check_module(&module).map_err(|e| e.to_string())?;
    Ok(module)
}

/// Facts of every `FIR` function `certify` accepts, every site at `trust`.
fn facts(module: &Module, trust: FactTrust, certify: &dyn Fn(&str) -> bool) -> Result<ProvedFacts, String> {
    let spec = lower_module_to_spec_mir(module, None).map_err(|e| e.to_string())?;
    let (fir, _) = lower_spec_to_fir_partial(&spec);
    let mut out = ProvedFacts::default();
    for f in fir.functions.iter().filter(|f| certify(&f.name)) {
        let sites = f.sites.iter().map(|s| (s.id, trust)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    Ok(out)
}

type Built = (MirModule, VariantThin, Vec<String>);

/// The linked module with (`thin`) or without variant thinning, what thinning did, and the
/// link's report lines.
fn build(module: &Module, facts: &ProvedFacts, entries: Option<&[&str]>, thin: bool, smt: bool) -> Result<Built, String> {
    let mut el = elide_proved_for_target(module, sal_core::TargetId::Native, facts, entries, smt);
    let mut mir = lower_module_to_mir(&el.module, entries).map_err(|e| e.to_string())?;
    let (link, report) = if thin {
        link_proved_thin(&mut mir, &mut el, entries, &mut PlainLowering).map_err(|e| e.to_string())?
    } else {
        (link_proved(&mut mir, &el, entries, &mut PlainLowering).map_err(|e| e.to_string())?, VariantThin::default())
    };
    verify_mir_native(&mir).map_err(|e| e.to_string())?;
    Ok((mir, report, link.lines))
}

/// Every expression of `mir`, children included.
fn exprs(mir: &MirModule) -> Vec<&MirExpr> {
    fn walk<'a>(e: &'a MirExpr, out: &mut Vec<&'a MirExpr>) {
        out.push(e);
        expr_children(e).into_iter().for_each(|c| walk(c, out));
    }
    let mut out = Vec::new();
    for f in &mir.functions {
        for_each_stmt(&f.body, &mut |s| stmt_parts(s).0.into_iter().for_each(|e| walk(e, &mut out)));
    }
    out
}

/// `(matches on a built-in Result, Err values built)` across `mir`.
fn result_shape(mir: &MirModule) -> (usize, usize) {
    let mut matches = 0;
    for f in &mir.functions {
        for_each_stmt(&f.body, &mut |s| {
            if let MirStmt::Match { scrutinee, .. } = s
                && matches!(&scrutinee.ty, MirType::Choice(c) if c.starts_with("__sal_res"))
            {
                matches += 1;
            }
        });
    }
    let errs = exprs(mir).into_iter().filter(|e| matches!(&e.kind, MirExprKind::Variant { choice, tag: 1, .. } if choice.starts_with("__sal_res"))).count();
    (matches, errs)
}

/// Arm counts of every `match` on a call of `half`.
fn half_arms(mir: &MirModule) -> Vec<usize> {
    let mut out = Vec::new();
    for f in &mir.functions {
        for_each_stmt(&f.body, &mut |s| {
            if let MirStmt::Match { scrutinee, arms } = s
                && matches!(&scrutinee.kind, MirExprKind::Call { callee, .. } if callee.starts_with("half"))
            {
                out.push(arms.len());
            }
        });
    }
    out
}

fn ret_of<'a>(mir: &'a MirModule, name: &str) -> Option<&'a MirType> {
    mir.functions.iter().find(|f| f.name == name).map(|f| &f.ret)
}

#[test]
fn a_certified_ok_helper_is_unboxed_and_its_err_paths_pruned() -> Result<(), String> {
    let module = checked(HALF)?;
    let (mir, thin, lines) = build(&module, &facts(&module, FactTrust::Certified, &|_| true)?, Some(RUN), true, false)?;
    assert_eq!(thin.unboxed, ["half"], "{:?}", thin.lines());
    assert_eq!(thin.single.get("half").map(String::as_str), Some("Ok"));
    assert!(thin.dead_returns >= 1 && thin.dead_arms >= 1, "{:?}", thin.lines());
    // `half` and its `requires`-free clone (if any) return the bare `Int`; no `Err` survives.
    let halves: Vec<_> = mir.functions.iter().filter(|f| f.name.starts_with("half")).collect();
    assert!(!halves.is_empty() && halves.iter().all(|f| matches!(f.ret, MirType::Int(_))), "{halves:?}");
    assert_eq!(result_shape(&mir), (0, 0), "{mir:?}");
    // Every surviving body certificate still aligns on the rewritten site order.
    assert!(lines.iter().all(|l| !l.contains("do not match")), "{lines:?}");
    Ok(())
}

#[test]
fn unproved_tampered_and_smt_only_facts_thin_nothing() -> Result<(), String> {
    let module = checked(HALF)?;
    let plain = build(&module, &ProvedFacts::default(), Some(RUN), false, false)?.0;
    assert_eq!(result_shape(&plain).1, 1, "{plain:?}");
    let mut tampered = facts(&module, FactTrust::Certified, &|_| true)?;
    if let Some(f) = tampered.functions.get_mut("half") {
        f.fir_hash[0] ^= 1;
    }
    let stale = facts(&checked(&HALF.replace("x / 2", "x / 2 + 0"))?, FactTrust::Certified, &|_| true)?;
    let cases = [
        ("none", ProvedFacts::default(), false),
        ("tampered", tampered, false),
        ("stale", stale, false),
        ("smt-only", facts(&module, FactTrust::SmtChecked, &|_| true)?, true),
    ];
    for (what, f, smt) in cases {
        let (thinned, thin, _) = build(&module, &f, Some(RUN), true, smt)?;
        // Only matches on a local bound to a literal `Ok(..)` / `Err(..)` (the runtime `ensures`
        // check of each `return`) may lose an arm: their tag is known by construction.
        assert!(thin.unboxed.is_empty() && thin.dead_returns == 0 && !thin.single.contains_key("half"), "{what}: {:?}", thin.lines());
        assert_eq!(half_arms(&thinned), [2], "{what}: `run` keeps its `Err` arm");
        assert_eq!(result_shape(&thinned).1, 1, "{what}: `half` still returns `Err`");
        assert!(matches!(ret_of(&thinned, "half"), Some(MirType::Choice(_))), "{what}");
    }
    Ok(())
}

#[test]
fn an_exported_result_function_keeps_its_abi() -> Result<(), String> {
    let module = checked(HALF)?;
    let (mir, thin, _) = build(&module, &facts(&module, FactTrust::Certified, &|_| true)?, None, true, false)?;
    assert!(thin.unboxed.is_empty(), "{:?}", thin.lines());
    assert!(matches!(ret_of(&mir, "half"), Some(MirType::Choice(c)) if c.starts_with("__sal_res")));
    // The caller's dead `Err` arm still goes; `half` builds no `Err` it is proved never to return.
    let (matches, errs) = result_shape(&mir);
    assert_eq!(errs, 0, "{mir:?}");
    assert!(matches <= 1 && thin.dead_arms + thin.dead_returns >= 2, "{:?}", thin.lines());
    Ok(())
}

#[test]
fn a_single_variant_internal_choice_is_erased_and_some_unboxed() -> Result<(), String> {
    let module = checked(SHAPE)?;
    let (mir, thin, _) = build(&module, &ProvedFacts::default(), Some(RUN), true, false)?;
    assert_eq!(thin.unboxed, ["wrap"], "{:?}", thin.lines());
    assert_eq!(thin.erased, ["Shape"], "{:?}", thin.lines());
    assert!(!mir.choices.contains_key("Shape") && mir.records.contains_key("Shape$only"));
    assert!(matches!(ret_of(&mir, "wrap"), Some(MirType::Int(_))) && matches!(ret_of(&mir, "mk"), Some(MirType::Record(r)) if r == "Shape$only"));
    let variants = exprs(&mir).into_iter().filter(|e| matches!(e.kind, MirExprKind::Variant { .. })).count();
    assert_eq!(variants, 0, "{mir:?}");
    // Exported, the same module keeps `Shape` and `wrap`'s `Option` return.
    let (mir, thin, _) = build(&module, &ProvedFacts::default(), None, true, false)?;
    assert!(thin.unboxed.is_empty() && thin.erased.is_empty() && mir.choices.contains_key("Shape"), "{:?}", thin.lines());
    Ok(())
}

#[test]
fn ensures_variant_recognizes_only_exact_variant_clauses() -> Result<(), String> {
    let src = "function a(x: Int) returns Result<Int, Int>\n  ensures isOk(result)\n  ensures result.isOk()\n  ensures not isErr(result)\n  ensures isOk(result) and x > 0\n  ensures isErr(result)\ndo\n  return Ok(x)\nend\n\
function b(x: Int) returns Option<Int>\n  ensures isSome(result)\n  ensures not result.isNone()\n  ensures isNone(result)\ndo\n  return Some(x)\nend\n";
    let (ok, some) = (Some(ProvedVariant::Ok), Some(ProvedVariant::Some));
    assert_eq!(variants_of(src)?, [ok, ok, ok, None, None, some, some, None]);
    Ok(())
}

/// [`ensures_variant`] of every `ensures` clause of every function of `src` (parsed only).
fn variants_of(src: &str) -> Result<Vec<Option<ProvedVariant>>, String> {
    let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
    let mut got = Vec::new();
    for item in &module.items {
        if let Item::Fn(decl) = item {
            got.extend(decl.contracts.iter().filter_map(|c| match c {
                ContractClause::Ensures(e, _) => Some(ensures_variant(e, &module, decl)),
                ContractClause::Requires(..) | ContractClause::Decreases(..) => None,
            }));
        }
    }
    Ok(got)
}

#[test]
fn a_shadowed_variant_test_proves_no_variant() -> Result<(), String> {
    // A user `isOk` that is always `true` makes the forged-certified `ensures` true of `Err` too.
    let user_fn = format!("function isOk(r: Result<Int, Int>) returns Bool\ndo\n  return true\nend\n{HALF}");
    assert_eq!(variants_of(&user_fn)?, [None], "a user `isOk` shadows the built-in");
    let extern_fn = format!("extern function isSome(o: Option<Int>) returns Bool\n{}", HALF.replace("isOk(result)", "not isErr(result)"));
    assert_eq!(variants_of(&extern_fn)?, [None], "any user variant-test name disables every clause");
    let param = "function half(x: Int, isOk: Fn(Result<Int, Int>) returns Bool) returns Result<Int, Int>\n  ensures isOk(result)\n  ensures result.isOk()\ndo\n  return Ok(x)\nend\n";
    assert_eq!(variants_of(param)?, [None, None], "a parameter `isOk` shadows the built-in");
    assert_eq!(variants_of(HALF)?, [Some(ProvedVariant::Ok)], "unshadowed control");
    let module = checked(&user_fn)?;
    let facts = facts(&module, FactTrust::Certified, &|_| true)?;
    let el = elide_proved_for_target(&module, sal_core::TargetId::Native, &facts, Some(RUN), false);
    assert!(el.variants.is_empty(), "{:?}", el.variants);
    let (mir, thin, _) = build(&module, &facts, Some(RUN), true, false)?;
    assert!(thin.unboxed.is_empty() && thin.dead_returns == 0 && !thin.single.contains_key("half"), "{:?}", thin.lines());
    assert_eq!(result_shape(&mir).1, 1, "`half` keeps its `Err` return");
    Ok(())
}

/// `half` is (forged-)certified `ensures isOk(result)`, but its dead `Err` payload `PAYLOAD` can
/// trap or have effects before the `return`; `log_and_abort` bumps `log` and divides by zero.
const IMPURE: &str = "function log_and_abort(edit log: Int) returns Int\ndo\n  log = log + 1\n  return 10 / (log - log)\nend\n\
function half(x: Int) returns Result<Int, Int>\n  ensures isOk(result)\ndo\n  var log = x\n  if x == 0\n    return Err(PAYLOAD)\n  end\n  return Ok(x + log)\nend\n\
function run(x: Int) returns Int\ndo\n  match half(x)\n    case Ok(v)\n      return v\n    case Err(e)\n      return e\n  end\nend\n";

/// The payload of every `return Err(..)` of `name` in `mir`.
fn err_payloads<'a>(mir: &'a MirModule, name: &str) -> Vec<&'a MirExpr> {
    let mut out = Vec::new();
    for f in mir.functions.iter().filter(|f| f.name == name) {
        for_each_stmt(&f.body, &mut |s| {
            if let MirStmt::Return(Some(MirExpr { kind: MirExprKind::Variant { tag: 1, fields, .. }, .. })) = s {
                out.extend(fields.iter().map(|(_, v)| v));
            }
        });
    }
    out
}

#[test]
fn a_dead_err_with_a_trapping_or_effectful_payload_is_kept() -> Result<(), String> {
    for (payload, div) in [("log_and_abort(edit log)", false), ("10 / x", true)] {
        let module = checked(&IMPURE.replace("PAYLOAD", payload))?;
        let (mir, thin, lines) = build(&module, &facts(&module, FactTrust::Certified, &|_| true)?, Some(RUN), true, false)?;
        // Still proved (so callers' `Err` arms go), but never unboxed and its `return` is kept.
        assert_eq!(thin.single.get("half").map(String::as_str), Some("Ok"), "{payload}: {:?}", thin.lines());
        assert!(thin.unboxed.is_empty() && thin.dead_returns == 0, "{payload}: {:?}", thin.lines());
        let kept = err_payloads(&mir, "half");
        let ok = |e: &&MirExpr| match &e.kind {
            MirExprKind::Call { callee, .. } => !div && callee.starts_with("log_and_abort"),
            // `10 / 0` still traps `TRAP_DIV_ZERO` before the `return`, not `TRAP_CONTRACT`.
            MirExprKind::Binary { op, .. } => div && *op == BinOp::Div,
            _ => false,
        };
        assert!(!kept.is_empty() && kept.iter().all(ok), "{payload}: {kept:?}");
        assert!(lines.iter().all(|l| !l.contains("do not match")), "{lines:?}");
    }
    Ok(())
}

#[test]
fn a_choice_owning_a_box_in_a_dead_variant_is_not_erased() -> Result<(), String> {
    let src = "choice Boxed\n  Only(x: Int)\n  Dead(q: Own<Int>)\nend\n\
function mk(x: Int) returns Boxed\ndo\n  return Only(x: x)\nend\n\
function get(b: Boxed) returns Int\ndo\n  match b\n    case Only(x)\n      return x\n    case Dead(q)\n      return 0\n  end\nend\n\
function wrap(x: Int) returns Option<Int>\ndo\n  return Some(x + 1)\nend\n\
function run(x: Int) returns Int\ndo\n  match wrap(x & 1023)\n    case Some(v)\n      return get(mk(v))\n    case None\n      return 0\n  end\nend\n";
    let module = checked(src)?;
    let (mir, thin, _) = build(&module, &ProvedFacts::default(), Some(RUN), true, false)?;
    // Erasing `Boxed` would leave its drop glue on a box-free record: the whole thinning (`wrap`'s
    // unboxing included) would be reverted by the post-link verifier.
    assert!(thin.erased.is_empty() && mir.choices.contains_key("Boxed"), "{:?}", thin.lines());
    assert!(thin.unboxed == ["wrap"] && thin.notes.is_empty(), "{:?}", thin.lines());
    Ok(())
}
