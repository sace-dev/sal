use sal_core::{check_module, check_module_native, extract_contract, parse_module};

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
fn c1_edit_parameter_requires_exact_nominal_alias_equality() {
    let defs = "\
public type Port = UInt16 where self >= 1 and self <= 65535
public type SafePort = Port where self >= 1024
function zeroU16(edit x: UInt16) returns Unit do
  x = 0
end
function setPort(edit p: Port) returns Unit do
  p = 80
end
";
    // Reject widening Port -> UInt16 through `edit`
    check_err(
        &format!("{defs}function bad() returns Port do var p: Port = 80\n zeroU16(edit p)\n return p end\n"),
        "exact type `UInt16`, got `Port`",
    );
    // Reject widening SafePort -> Port through `edit`
    check_err(
        &format!("{defs}function bad() returns SafePort do var sp: SafePort = 8080\n setPort(edit sp)\n return sp end\n"),
        "exact type `Port`, got `SafePort`",
    );
    // Reject narrowing UInt16 -> Port through `edit`
    check_err(
        &format!("{defs}function bad() returns UInt16 do var u: UInt16 = 80\n setPort(edit u)\n return u end\n"),
        "exact type `Port`, got `UInt16`",
    );
    // Exact alias match still succeeds
    check_ok(&format!("{defs}function ok() returns Port do var p: Port = 80\n setPort(edit p)\n return p end\n"));
}

#[test]
fn c5_compound_types_are_invariant_and_arrays_check_const_predicates() {
    let defs = "\
public type Port = UInt16 where self >= 1 and self <= 65535
function takeList(xs: List<Port>) returns Int do return listLength(xs) end
function takeArr(xs: Array<Port, 2>) returns Port do return arrayGet(xs, 0) end
function takeSlice(xs: Slice<Port>) returns Int do return sliceLength(xs) end
function takeOpt(o: Option<Port>) returns Bool do return isSome(o) end
function callU16(f: Fn(UInt16) returns Unit) returns Unit do f(0) end
";
    // Container / Array / Slice / Option / Fn alias invariance
    check_err(
        &format!("{defs}function bad() returns Int effects [alloc] do let xs: List<UInt16> = listNew()\n return takeList(xs) end\n"),
        "expects `List<Port>`, got `List<UInt16>`",
    );
    check_err(
        &format!("{defs}function bad() returns Port do let xs: Array<UInt16, 2> = [0, 1]\n return takeArr(xs) end\n"),
        "expects `Array<Port, 2>`, got `Array<UInt16, 2>`",
    );
    check_err(
        &format!("{defs}function bad() returns Int do let xs: Array<UInt16, 2> = [0, 1]\n let s = asSlice(xs)\n return takeSlice(s) end\n"),
        "expects `Slice<Port>`, got `Slice<UInt16>`",
    );
    check_err(
        &format!("{defs}function bad() returns Bool do let o: Option<UInt16> = Some(0 as UInt16)\n return takeOpt(o) end\n"),
        "expects `Option<Port>`, got `Option<UInt16>`",
    );
    check_err(
        &format!("{defs}function bad() returns Unit do let cb: Fn(Port) returns Unit = function(p: Port) returns Unit do let _ = p end\n callU16(cb) end\n"),
        "expects `Fn(UInt16) returns Unit`",
    );
    // Compile-time const checks in array literal and arraySet
    check_err(
        &format!("{defs}function bad() returns Array<Port, 2> do let a: Array<Port, 2> = [1 - 1, 80]\n return a end\n"),
        "violates refinement predicate of `Port`",
    );
    check_err(
        &format!("{defs}function bad() returns Array<Port, 2> do var a: Array<Port, 2> = [80, 443]\n arraySet(edit a, 0, 1 - 1)\n return a end\n"),
        "violates refinement predicate of `Port`",
    );
}

#[test]
fn h1_builtin_variant_payloads_check_refined_consts_and_accept_dynamic() {
    let defs = "public type Port = UInt16 where self >= 1 and self <= 65535\n";
    check_err(
        &format!("{defs}function bad() returns Option<Port> do return Some(0) end\n"),
        "violates refinement predicate of `Port`",
    );
    check_err(
        &format!("{defs}function bad() returns Option<Port> do return Some(1 - 1) end\n"),
        "violates refinement predicate of `Port`",
    );
    check_err(
        &format!("{defs}function bad() returns Result<Port, Int> do return Ok(1 - 1) end\n"),
        "violates refinement predicate of `Port`",
    );
    check_ok(&format!(
        "{defs}function okOpt(raw: UInt16) returns Option<Port> do return Some(raw) end\n\
         function okRes(raw: UInt16) returns Result<Port, Int> do return Ok(raw) end\n"
    ));
}

#[test]
fn h4_const_eval_masks_shifts_to_width_and_checks_overflow() {
    // 128_u8 << 1 wraps to 0 in 8 bits (previously i128 gave 256, falsely rejecting 128!)
    check_ok(
        "\
type HighBitZero = UInt8 where (self << 1) == 0
function ok() returns HighBitZero do
  let x: HighBitZero = 128
  return x
end
",
    );
    // 64_u8 << 1 == 128 != 0 -> still rejected at compile time
    check_err(
        "\
type HighBitZero = UInt8 where (self << 1) == 0
function bad() returns HighBitZero do
  let x: HighBitZero = 64
  return x
end
",
        "violates refinement predicate of `HighBitZero`",
    );
    // Overflowing predicate arithmetic (200_u8 + 100) must return unknown, never falsely reject/accept via i128
    check_ok(
        "\
type CheckedAdd = UInt8 where (self + 100) == 0
function runtimeTrap() returns CheckedAdd do
  let x: CheckedAdd = 200
  return x
end
",
    );
}

#[test]
fn l1_type_alias_predicate_contributes_to_canonical_fn_types_hash() {
    let m1 = parse_module(
        "public type P = UInt16 where (function(x: UInt16) returns Bool do let f: Fn(UInt16) returns Fn(UInt16) returns Bool effects [io] = function(a: UInt16) returns Fn(UInt16) returns Bool effects [io] do return function(b: UInt16) returns Bool effects [io] do return a == b end end\n let _ = f\n return x > 0 end)(self)\n",
    )
    .expect("parse m1");
    let c1 = extract_contract(&m1.items[0]);
    assert!(c1.surface.contains("fn-types["), "expected canonical fn-types suffix: {}", c1.surface);
}
