use sal_core::ast::{ContractClause, Item};
use sal_core::numeric::IntWidth;
use sal_emit::emit::{
    LeanEmitOptions, emit_lean_from_module, emit_lean_refined_decls, extract_lean_refined_specs,
    inject_lean_refined_contracts, lean_refined_prop,
};

fn parse_checked(src: &str) -> sal_core::ast::Module {
    let m = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = sal_core::check_module(&m) {
        panic!("check failed: {:?}\n{src}", e.diagnostics);
    }
    m
}

#[test]
fn c2_lean_injects_both_requires_and_ensures_for_edit_params() {
    let m = parse_checked(
        "\
type Port = UInt16 where self >= 1 and self <= 65535
function bumpPort(edit p: Port) returns Unit
  requires p < 65535
do
  p = p + 1
end
",
    );
    let injected = inject_lean_refined_contracts(&m);
    let f = injected.items.iter().find_map(|i| match i {
        Item::Fn(f) if f.sig.name == "bumpPort" => Some(f),
        _ => None,
    }).expect("bumpPort");
    assert!(f.contracts.iter().any(|c| matches!(c, ContractClause::Requires(..))), "missing edit requires");
    assert!(f.contracts.iter().any(|c| matches!(c, ContractClause::Ensures(..))), "missing edit ensures");

    let lean = emit_lean_from_module(&m, None, &LeanEmitOptions { namespace: "AuditEdit".to_string(), ..LeanEmitOptions::default() })
        .expect("emit lean");
    assert!(!lean.source.contains("sorry"), "Lean output must have zero sorry:\n{}", lean.source);
}

#[test]
fn c3_and_h2_lean_chained_unrefined_and_namespaced_aliases() {
    let m = parse_checked(
        "\
namespace a
  public type Num = UInt16 where self >= 100 and self <= 200
  public type EvenNum = Num where self % 2 == 0
  public type MyEvenNum = EvenNum
  public function idA(x: MyEvenNum) returns UInt16
    ensures result >= 100
    return x
  end
end

namespace b
  public type Num = UInt16 where self <= 10
  public function idB(x: Num) returns UInt16
    ensures result <= 10
    return x
  end
end
",
    );
    let specs = extract_lean_refined_specs(&m);
    assert!(specs.contains_key("a::Num"));
    assert!(specs.contains_key("a::EvenNum"));
    assert!(specs.contains_key("a::MyEvenNum"), "unrefined alias of refined alias must be extracted");
    assert!(specs.contains_key("b::Num"));
    assert!(!specs.contains_key("Num"), "bare colliding name `Num` must NEVER be keyed");

    let pred_str = sal_core::parser::format_expr(&specs["a::MyEvenNum"].predicate);
    assert!(pred_str.contains("self >= 100") && pred_str.contains("self % 2 == 0"), "missing ancestor pred: {pred_str}");

    let decls = emit_lean_refined_decls(&m, "AuditNs").expect("emit decls");
    assert!(decls.contains("«a::MyEvenNum».IsValid"), "missing decl:\n{decls}");
    assert!(decls.contains("«b::Num».IsValid"), "missing b::Num decl:\n{decls}");

    let lean = emit_lean_from_module(&m, None, &LeanEmitOptions { namespace: "AuditNs".to_string(), ..LeanEmitOptions::default() })
        .expect("emit lean");
    assert!(!lean.source.contains("sorry"));
}

#[test]
fn h1_lean_erases_nested_option_and_result_refined_types() {
    let m = parse_checked(
        "\
type Port = UInt16 where self >= 1 and self <= 65535
type UInt24 = UInt32 where self <= 16777215

function makeOpt(p: Port) returns Option<Port> do
  return Some(p)
end

function makeRes(raw: UInt32) returns Result<UInt24, Int> do
  if raw <= 16777215
    return Ok(raw)
  else
    return Err(1)
  end
end
",
    );
    let lean = emit_lean_from_module(&m, None, &LeanEmitOptions { namespace: "AuditOptRes".to_string(), ..LeanEmitOptions::default() })
        .expect("emit lean for Option<Port> / Result<UInt24, Int>");
    assert!(!lean.source.contains("sorry"));
}

#[test]
fn h3_lean_rewrite_self_covers_calls_if_and_avoids_capture() {
    let m = parse_checked(
        "\
function helper(v: UInt16) returns Bool do
  return v >= 1
end
function mkOpt(v: UInt16) returns Option<UInt16> do
  return Some(v)
end
type ComplexPort = UInt16 where if helper(self)
  match mkOpt(0)
    case Some(p)
      self > p
    case None
      false
  end
else
  false
end
function usePort(p: ComplexPort) returns UInt16 do
  return p
end
",
    );
    let injected = inject_lean_refined_contracts(&m);
    let f = injected.items.iter().find_map(|i| match i {
        Item::Fn(f) if f.sig.name == "usePort" => Some(f),
        _ => None,
    }).expect("usePort");
    let ContractClause::Requires(req, _) = &f.contracts[0] else { panic!("expected requires") };
    let rendered = sal_core::parser::format_expr(req);
    assert!(rendered.contains("helper(p)"), "self inside Call/If must be substituted: {rendered}");
    assert!(!rendered.contains("p > p"), "match arm `Some(p)` must NOT capture param `p`: {rendered}");
    assert!(rendered.contains("p > $ref_p_"), "expected alpha-renamed match binding: {rendered}");
}

#[test]
fn h5_lean_int128_emits_signed_sdiv_srem_and_sshiftright() {
    let m = sal_core::parse_module(
        "\
type SignedDiv = Int128 where (self / 2) >= -10
type SignedRem = Int128 where (self % 2) == 0
type SignedShr = Int128 where (self >> 1) >= -10
",
    )
    .expect("parse");
    let specs = extract_lean_refined_specs(&m);
    let p_div = lean_refined_prop(&specs["SignedDiv"].predicate, "v", IntWidth::Int128).expect("div");
    let p_rem = lean_refined_prop(&specs["SignedRem"].predicate, "v", IntWidth::Int128).expect("rem");
    let p_shr = lean_refined_prop(&specs["SignedShr"].predicate, "v", IntWidth::Int128).expect("shr");
    assert!(p_div.contains("BitVec.sdiv"), "Int128 / must use BitVec.sdiv: {p_div}");
    assert!(p_rem.contains("BitVec.srem"), "Int128 % must use BitVec.srem: {p_rem}");
    assert!(
        p_shr.contains("BitVec.sshiftRight") && p_shr.contains("(SalRt.valI128"),
        "Int128 >> must use BitVec.sshiftRight with SalRt.valI128: {p_shr}"
    );
}
