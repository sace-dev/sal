use sal_core::{
    Item, SymbolRef, SymbolRefKind, check_module, check_module_native, extract_contract,
    extract_refs, parse_module, pretty_print_module,
};

fn check_ok(src: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed:\n{src}\nerr: {e}"));
    if let Err(err) = check_module_native(&module) {
        let msgs: Vec<String> = err.diagnostics.iter().map(|d| format!("{}:{}: {}", d.line, d.col, d.message)).collect();
        panic!("expected check ok, got:\n{}\nfor:\n{src}", msgs.join("\n"));
    }
}

fn check_err(src: &str, needle: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed:\n{src}\nerr: {e}"));
    let err = check_module(&module).expect_err(&format!("expected check failure containing `{needle}` for:\n{src}"));
    let joined: String = err.diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join(" | ");
    assert!(
        joined.contains(needle),
        "expected diagnostic containing `{needle}`, got:\n{joined}\nfor:\n{src}"
    );
}

#[test]
fn parses_and_pretty_prints_refined_type_aliases_roundtrip() {
    let src = "\
public type UInt24 = UInt32 where self <= 16777215
public type Int24 = Int32 where self >= -8388608 and self <= 8388607
public type UInt48 = UInt64 where self <= 281474976710655
public type Port = UInt16 where self >= 1 and self <= 65535
private type PlainU32 = UInt32
";
    let m1 = parse_module(src).expect("parse");
    assert_eq!(m1.items.len(), 5);
    assert!(matches!(&m1.items[0], Item::TypeAlias(t) if t.name == "UInt24" && t.predicate.is_some()));
    assert!(matches!(&m1.items[4], Item::TypeAlias(t) if t.name == "PlainU32" && t.predicate.is_none()));
    assert_eq!(m1.items[0].kind_name(), "type_alias");
    assert_eq!(m1.items[0].namespace(), "type");

    let printed = pretty_print_module(&m1);
    let m2 = parse_module(&printed).expect("reparse printed");
    assert!(m1.eq_ignoring_spans(&m2), "pretty-print round-trip mismatch:\n{printed}");

    // Contextual keywords `type` and `where` remain usable as local variable names.
    check_ok(
        "\
function keepVars() returns Int do
  let type: Int = 1
  let where: Int = 2
  return type + where
end
",
    );
}

#[test]
fn validates_alias_base_cycles_and_predicate_purity() {
    check_ok(
        "\
public type UInt24 = UInt32 where self <= 0xFFFFFF
public type Int24 = Int32 where self >= -8388608 and self <= 8388607
public type UInt48 = UInt64 where self <= 0xFFFFFFFFFFFF
public type Port = UInt16 where self >= 1 and self <= 65535
public type EvenPort = Port where self % 2 == 0
public type PlainU32 = UInt32
",
    );

    // Non-Bool predicate
    check_err("type Bad = UInt32 where self + 1\n", "must evaluate to `Bool`");

    // Impure predicate
    check_err(
        "\
function noisy(x: UInt32) returns Bool effects [io] do
  return x > 0
end
type Bad = UInt32 where noisy(self)
",
        "pure",
    );

    // Unknown variable in predicate
    check_err("type Bad = UInt32 where other <= 10\n", "unknown identifier `other`");

    // Non-integer base types
    check_err("type Bad = String where true\n", "integer scalar base type");
    check_err("type Bad = Float where true\n", "integer scalar base type");
    check_err("record Box\n  v: Int\nend\ntype Bad = Box\n", "integer scalar base type");

    // Cyclic aliases
    check_err("type Loop = Loop\n", "cyclic type alias");
    check_err("type A = B\ntype B = A\n", "cyclic type alias");

    // Built-in name collision
    check_err("type UInt32 = UInt16\n", "built-in type");

    // Private alias exposed through public function
    check_err(
        "\
namespace net
  private type SecretPort = UInt16 where self >= 1
  public function expose(p: SecretPort) returns UInt16 do
    return p
  end
end
",
        "exposes private type",
    );
}

#[test]
fn rejects_out_of_range_constants_at_compile_time() {
    let defs = "\
public type UInt24 = UInt32 where self <= 0xFFFFFF
public type Int24 = Int32 where self >= -8388608 and self <= 8388607
public type UInt48 = UInt64 where self <= 0xFFFFFFFFFFFF
public type Port = UInt16 where self >= 1 and self <= 65535
public type EvenPort = Port where self % 2 == 0
record Conn
  port: Port
end
function usePort(p: Port) returns UInt16 do
  return p
end
";
    // Valid boundary constants
    check_ok(&format!(
        "{defs}
function validBounds() returns UInt64 do
  let a: UInt24 = 0
  let b: UInt24 = 0xFFFFFF
  let c: Int24 = -8388608
  let d: Int24 = 8388607
  let e: UInt48 = 0xFFFFFFFFFFFF
  let p: Port = 1
  let q: Port = 65535
  let ep: EvenPort = 80
  let conn = Conn(port: 443)
  let _ = usePort(8080)
  return (a as UInt64) + (b as UInt64) + (c as UInt64) + (d as UInt64) + e + (p as UInt64) + (q as UInt64) + (ep as UInt64) + (conn.port as UInt64)
end
"
    ));

    // Out-of-range let literals
    check_err(&format!("{defs}function f() returns Port do let bad: Port = 0\n return bad end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns UInt24 do let bad: UInt24 = 0x1000000\n return bad end\n"), "violates refinement predicate of `UInt24`");
    check_err(&format!("{defs}function f() returns Int24 do let bad: Int24 = -8388609\n return bad end\n"), "violates refinement predicate of `Int24`");
    check_err(&format!("{defs}function f() returns Int24 do let bad: Int24 = 8388608\n return bad end\n"), "violates refinement predicate of `Int24`");
    check_err(&format!("{defs}function f() returns UInt48 do let bad: UInt48 = 0x1000000000000\n return bad end\n"), "violates refinement predicate of `UInt48`");

    // Constant expression, cast, return, call arg, assignment, record ctor, chained alias
    check_err(&format!("{defs}function f() returns Port do let bad: Port = 1 - 1\n return bad end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns Port do return 0 as Port end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns Port do return 0 end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns UInt16 do return usePort(0) end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns Port do var p: Port = 80\n p = 0\n return p end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns Conn do return Conn(port: 0) end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns EvenPort do let bad: EvenPort = 0\n return bad end\n"), "violates refinement predicate of `Port`");
    check_err(&format!("{defs}function f() returns EvenPort do let bad: EvenPort = 3\n return bad end\n"), "violates refinement predicate of `EvenPort`");
}

#[test]
fn supports_arithmetic_comparisons_bitwise_match_and_containers() {
    check_ok(
        "\
public type UInt24 = UInt32 where self <= 0xFFFFFF
public type Port = UInt16 where self >= 1 and self <= 65535

function ops(p: Port, q: Port, x: UInt24) returns Bool do
  let gt = p > 0
  let lt = 0 < p
  let next: UInt16 = p + 1
  let low: UInt32 = x & 0xFF
  let smaller = min(p, q)
  let tag: Int = match p
    case 80
      1
    case 443
      2
    case _
      0
  end
  return gt and lt and next > 0 and low <= 255 and smaller >= 1 and tag >= 0
end

function containers(p: Port, x: UInt24) returns Option<Port> effects [alloc] do
  let xs: List<Port> = listNew()
  let arr: Array<Port, 2> = [p, 443]
  let m: Map<Port, UInt24> = mapNew()
  let _ = arr
  let _ = xs
  let _ = m
  return Some(p)
end
",
    );
}

#[test]
fn contract_hash_changes_on_bound_edit_and_preserves_alias_name() {
    let m1 = parse_module(
        "\
public type Port = UInt16 where self >= 1 and self <= 65535
function open(p: Port) returns Port do
  return p
end
",
    )
    .expect("parse m1");
    let m2 = parse_module(
        "\
public type Port = UInt16 where self >= 1024 and self <= 65535
function open(p: Port) returns Port do
  return p
end
",
    )
    .expect("parse m2");

    let c1 = extract_contract(&m1.items[0]);
    let c2 = extract_contract(&m2.items[0]);
    assert_ne!(c1.hash, c2.hash, "changing alias bound must change contract hash");
    assert!(c1.surface.contains("where"), "contract surface must include refinement predicate");

    let fn_contract = extract_contract(&m1.items[1]);
    assert!(
        fn_contract.surface.contains("Port"),
        "caller contract surface must preserve alias name: {}",
        fn_contract.surface
    );
    let refs = extract_refs(&m1.items[1]);
    assert!(
        refs.contains(&SymbolRef { name: "Port".to_string(), kind: SymbolRefKind::TypeRef }),
        "caller must record TypeRef to Port: {refs:?}"
    );
}

#[test]
fn supports_qualified_and_use_imported_refined_aliases() {
    check_ok(
        "\
namespace stdlib.bounded
  public type UInt24 = UInt32 where self <= 0xFFFFFF
  public type Port = UInt16 where self >= 1 and self <= 65535
end

namespace app
  use stdlib::bounded
  use stdlib::bounded as b

  public function make() returns Port do
    let x: b::UInt24 = 0x123456
    let _ = x
    let p: Port = 8080
    return p
  end
end
",
    );

    check_err(
        "\
namespace stdlib.bounded
  public type Port = UInt16 where self >= 1 and self <= 65535
end

namespace app
  use stdlib::bounded

  public function bad() returns Port do
    let p: Port = 0
    return p
  end
end
",
        "violates refinement predicate of `stdlib::bounded::Port`",
    );
}
