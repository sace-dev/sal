use sal_core::ast::{Expr, Span};
use sal_core::{check_module_native, parse_module};
use sal_mir::lower_module_to_mir;
use sal_mir::mir::{MirStmt, TRAP_CONTRACT};
use sal_mir::refined::{RefinedAliasMap, const_satisfies_alias, subst_self};

fn count_contract_traps(stmts: &[MirStmt]) -> usize {
    let mut n = 0;
    for s in stmts {
        match s {
            MirStmt::TrapIf { code, .. } if *code == TRAP_CONTRACT => n += 1,
            MirStmt::If { then_body, else_body, .. } => {
                n += count_contract_traps(then_body) + count_contract_traps(else_body);
            }
            MirStmt::While { body, .. } => n += count_contract_traps(body),
            MirStmt::Match { arms, .. } => {
                for a in arms {
                    n += count_contract_traps(&a.body);
                }
            }
            _ => {}
        }
    }
    n
}

fn lower_checked(src: &str) -> sal_mir::MirModule {
    let m = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    check_module_native(&m).unwrap_or_else(|e| panic!("check failed: {e:?}\n{src}"));
    lower_module_to_mir(&m, None).unwrap_or_else(|e| panic!("lower failed: {e:?}\n{src}"))
}

#[test]
fn c4_closures_and_generic_specializations_receive_refined_contracts() {
    let mir = lower_checked(
        "\
public type Port = UInt16 where self >= 1 and self <= 65535

function id<a>(x: a) returns a do
  return x
end

function run(raw: UInt16) returns UInt16 do
  let f: Fn(Port) returns Port = function(p: Port) returns Port do
    return p
  end
  let a: Port = id<Port>(raw)
  let b: Port = f(a)
  return b
end
",
    );
    let closure_fns: Vec<_> = mir.functions.iter().filter(|f| f.name.contains("__sal_closure_")).collect();
    assert!(!closure_fns.is_empty(), "expected lifted closure function");
    for cf in &closure_fns {
        assert!(
            count_contract_traps(&cf.body) >= 1,
            "lifted closure `{}` must have refinement contract traps",
            cf.name
        );
    }
    let generic_fns: Vec<_> = mir.functions.iter().filter(|f| f.name.contains("id") && f.name != "id").collect();
    assert!(!generic_fns.is_empty(), "expected monomorphized id<Port>, found: {:?}", mir.functions.iter().map(|f| &f.name).collect::<Vec<_>>());
    for gf in &generic_fns {
        assert!(
            count_contract_traps(&gf.body) >= 1,
            "monomorphized `{}` must have refinement contract traps",
            gf.name
        );
    }
}

#[test]
fn c5_unannotated_var_arrays_slices_and_containers_emit_refinement_guards() {
    let mir = lower_checked(
        "\
public type Port = UInt16 where self >= 1 and self <= 65535

function unannotatedVar(valid: Port, raw: UInt16) returns UInt16 do
  var x = valid
  x = raw
  return x
end

function arrayLitAndRepeat(raw: UInt16) returns UInt16 do
  let a: Array<Port, 2> = [raw, 80]
  let b: Array<Port, 2> = [raw; 2]
  return arrayGet(a, 0) + arrayGet(b, 0)
end

function setSlice(edit s: Slice<Port>, raw: UInt16) returns Unit do
  sliceSet(edit s, 0, raw)
end

function arrayAndSliceSet(raw: UInt16) returns UInt16 do
  var a: Array<Port, 2> = [80, 443]
  arraySet(edit a, 0, raw)
  setSlice(asEditSlice(edit a), raw)
  return arrayGet(a, 0)
end

function containerWrites(raw: UInt16) returns Int effects [alloc] do
  let xs: List<Port> = listNew()
  listPush(xs, raw)
  listSet(xs, 0, raw)
  let m: Map<Port, Port> = mapNew()
  mapSet(m, raw, raw)
  let s: Set<Port> = setNew()
  setInsert(s, raw)
  let q: Queue<Port> = queueNew()
  queuePush(q, raw)
  let p: Pool<Port> = poolNew()
  let pid = poolAlloc(p, raw)
  let _ = poolSet(p, pid, raw)
  return listLength(xs)
end
",
    );
    assert!(count_contract_traps(&mir.function("unannotatedVar").expect("fn").body) >= 1);
    assert!(count_contract_traps(&mir.function("arrayLitAndRepeat").expect("fn").body) >= 2);
    assert!(count_contract_traps(&mir.function("setSlice").expect("fn").body) >= 1);
    assert!(count_contract_traps(&mir.function("arrayAndSliceSet").expect("fn").body) >= 1);
    // listPush (1) + listSet (1) + mapSet (2) + setInsert (1) + queuePush (1) + poolAlloc (1) + poolSet (1) = 8
    assert!(
        count_contract_traps(&mir.function("containerWrites").expect("fn").body) >= 8,
        "every container write of raw UInt16 into Port slot must emit TRAP_CONTRACT"
    );
}

#[test]
fn h1_option_and_result_refined_payloads_lower_and_guard() {
    let mir = lower_checked(
        "\
public type Port = UInt16 where self >= 1 and self <= 65535

function makeOpt(raw: UInt16) returns Option<Port> do
  return Some(raw)
end

function makeRes(raw: UInt16) returns Result<Port, Int> do
  return Ok(raw)
end
",
    );
    assert!(count_contract_traps(&mir.function("makeOpt").expect("fn").body) >= 1);
    assert!(count_contract_traps(&mir.function("makeRes").expect("fn").body) >= 1);
}

#[test]
fn h4_const_elision_masks_shifts_and_preserves_overflow_traps() {
    let m = parse_module(
        "\
type HighBitZero = UInt8 where (self << 1) == 0
type OverflowPred = UInt8 where (self + 100) > 0
",
    )
    .expect("parse");
    let map = RefinedAliasMap::from_module(&m);
    let sp = Span::new(0, 0);
    // 128u8 << 1 == 0 in 8-bit arithmetic
    assert!(const_satisfies_alias(&Expr::IntLit(128, sp), &sal_core::ast::TypeExpr::named("HighBitZero"), &map));
    assert!(!const_satisfies_alias(&Expr::IntLit(64, sp), &sal_core::ast::TypeExpr::named("HighBitZero"), &map));
    // 200u8 + 100 overflows UInt8 -> must NOT statically elide the guard!
    assert!(!const_satisfies_alias(&Expr::IntLit(200, sp), &sal_core::ast::TypeExpr::named("OverflowPred"), &map));
}

#[test]
fn m1_subst_self_respects_variant_shadowing_and_avoids_variable_capture() {
    // 1. Pattern::Variant binding `self` shadows outer `self`
    let m = parse_module(
        "\
function f(o: Option<Int>) returns Bool do
  return match o
    case Some(self)
      self > 0
    case None
      self > 1
  end
end
",
    )
    .expect("parse");
    let sal_core::Item::Fn(func) = &m.items[0] else { panic!("expected fn") };
    let sal_core::ast::Stmt::Return { value: Some(expr), .. } = &func.body[0] else { panic!("expected return") };
    let out = subst_self(expr, &Expr::Var("p".to_string(), Span::new(0, 0)));
    let printed = sal_core::parser::format_expr(&out);
    assert!(printed.contains("self > 0"), "variant-bound `self` must stay shadowed: {printed}");
    assert!(printed.contains("p > 1"), "free `self` in None arm must be substituted: {printed}");

    // 2. Capture avoidance when predicate introduces `let x = 0` and we substitute `self -> x`
    let m2 = parse_module(
        "\
function g() returns Bool do
  return if true
    let x: Int = 0
    self > x
  else
    true
  end
end
",
    )
    .expect("parse");
    let sal_core::Item::Fn(func2) = &m2.items[0] else { panic!("expected fn") };
    let sal_core::ast::Stmt::Return { value: Some(expr2), .. } = &func2.body[0] else { panic!("expected return") };
    let out2 = subst_self(expr2, &Expr::Var("x".to_string(), Span::new(0, 0)));
    let printed2 = sal_core::parser::format_expr(&out2);
    assert!(!printed2.contains("x > x"), "inner `let x` must NOT capture substituted `x`: {printed2}");
    assert!(printed2.contains("x > $ref_x_"), "expected alpha-renamed inner binder: {printed2}");
}
