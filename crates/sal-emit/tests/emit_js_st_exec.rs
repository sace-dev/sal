mod common;

use common::check_sal;
use sal_emit::{EmitError, EmitTarget, emit_module};

fn run_node_esm(js_module: &str, harness: &str) {
    common::run_node_esm("js_st", js_module, harness, false);
}

#[test]
fn js_bigint_precision_and_checked_overflow_exec() {
    let src = "\
function maxI64() returns Int\n  effects none\ndo\n  return 9223372036854775807\nend\n\
function minI64() returns Int\n  effects none\ndo\n  return -9223372036854775808\nend\n\
function maxU64() returns UInt64\n  effects none\ndo\n  return 18446744073709551615\nend\n\
function addU64(a: UInt64, b: UInt64) returns UInt64\n  effects none\ndo\n  return a + b\nend\n\
function subU64(a: UInt64, b: UInt64) returns UInt64\n  effects none\ndo\n  return a - b\nend\n\
function addU8(a: UInt8, b: UInt8) returns UInt8\n  effects none\ndo\n  return a + b\nend\n\
function divI8(a: Int8, b: Int8) returns Int8\n  effects none\ndo\n  return a / b\nend\n\
function remI8(a: Int8, b: Int8) returns Int8\n  effects none\ndo\n  return a % b\nend\n\
function negI8(a: Int8) returns Int8\n  effects none\ndo\n  return -a\nend\n\
function narrowI16ToI8(x: Int16) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n\
function floatToU8(x: Float64) returns UInt8\n  effects none\ndo\n  return x as UInt8\nend\n\
function floatToI64(x: Float64) returns Int64\n  effects none\ndo\n  return x as Int64\nend\n";
    let module = check_sal(src);
    let js = emit_module(&module, EmitTarget::Js).expect("emit js int module");

    run_node_esm(
        &js,
        r#"
function assertEq(a, b, msg) {
  if (a !== b) throw new Error(msg + ": got " + String(a) + ", expected " + String(b));
}
function assertThrowsRange(fn, msg) {
  let threw = false;
  try { fn(); } catch (e) {
    if (e instanceof RangeError) threw = true;
    else throw new Error(msg + ": expected RangeError, got " + e);
  }
  if (!threw) throw new Error(msg + ": expected RangeError but did not throw");
}
assertEq(maxI64(), 9223372036854775807n, "Int64::MAX");
assertEq(minI64(), -9223372036854775808n, "Int64::MIN");
assertEq(maxU64(), 18446744073709551615n, "UInt64::MAX");
assertEq(subU64(maxU64(), 1n), 18446744073709551614n, "UInt64 exact above 2^53");
assertEq(addU64(9007199254740993n, 1n), 9007199254740994n, "zero 2^53 precision loss");
assertEq(addU8(200n, 55n), 255n, "UInt8 max ok");
assertEq(divI8(-7n, 2n), -3n, "Int8 trunc div");
assertEq(narrowI16ToI8(127n), 127n, "narrow in-range ok");
assertEq(narrowI16ToI8(-128n), -128n, "narrow min ok");
assertEq(floatToU8(-0.9), 0n, "float trunc -0.9 to UInt8");
assertEq(floatToU8(255.9), 255n, "float trunc 255.9 to UInt8");
assertThrowsRange(() => addU8(255n, 1n), "UInt8(255) + 1");
assertThrowsRange(() => addU64(maxU64(), 1n), "UInt64::MAX + 1");
assertThrowsRange(() => divI8(-128n, -1n), "Int8(-128) / -1");
assertThrowsRange(() => remI8(-128n, -1n), "Int8(-128) % -1");
assertThrowsRange(() => divI8(10n, 0n), "Int8 div by zero");
assertThrowsRange(() => negI8(-128n), "neg Int8::MIN");
assertThrowsRange(() => narrowI16ToI8(128n), "Int16(128) as Int8");
assertThrowsRange(() => narrowI16ToI8(-129n), "Int16(-129) as Int8");
assertThrowsRange(() => floatToU8(Number.NaN), "NaN as UInt8");
assertThrowsRange(() => floatToU8(Number.POSITIVE_INFINITY), "Inf as UInt8");
assertThrowsRange(() => floatToU8(-1.0), "-1.0 as UInt8");
assertThrowsRange(() => floatToU8(256.0), "256.0 as UInt8");
assertThrowsRange(() => floatToI64(9223372036854775808.0), "2^63 as Int64");
"#,
    );
}

#[test]
fn js_match_int_bool_and_payload_choice_exec() {
    let src = "\
choice Mode\n  Idle\n  Active\nend\n\
choice Shape\n  Empty\n  Circle(radius: Int)\n  Rect(w: Int, h: Int)\nend\n\
function classifyInt(n: Int) returns Int\n  effects none\ndo\n\
  match n\n    case -1\n      return 100\n    case 0\n      return 200\n    case 7\n      return 700\n    else\n      return n + 1\n  end\nend\n\
function boolScore(flag: Bool) returns Int\n  effects none\ndo\n\
  match flag\n    case true\n      return 11\n    case false\n      return 22\n  end\nend\n\
function modeCode(m: Mode) returns Int\n  effects none\ndo\n\
  match m\n    case Idle\n      return 0\n    case Active\n      return 1\n  end\nend\n\
function shapeArea(s: Shape) returns Int\n  effects none\ndo\n\
  match s\n    case Empty\n      return 0\n    case Circle(r)\n      return r * r * 3\n    case Rect(w, h)\n      return w * h\n  end\nend\n\
function makeRect(w: Int, h: Int) returns Shape\n  effects none\ndo\n  return Rect(w: w, h: h)\nend\n\
function widthOnly(s: Shape) returns Int\n  effects none\ndo\n\
  match s\n    case Rect(w, _)\n      return w\n    else\n      return -1\n  end\nend\n";
    let module = check_sal(src);
    let js = emit_module(&module, EmitTarget::Js).expect("emit js match module");

    run_node_esm(
        &js,
        r#"
function assertEq(a, b, msg) {
  if (a !== b) throw new Error(msg + ": got " + String(a) + ", expected " + String(b));
}
assertEq(classifyInt(-1n), 100n, "match -1");
assertEq(classifyInt(0n), 200n, "match 0");
assertEq(classifyInt(7n), 700n, "match 7");
assertEq(classifyInt(41n), 42n, "match else");
assertEq(boolScore(true), 11n, "match true");
assertEq(boolScore(false), 22n, "match false");
assertEq(modeCode(Mode.Idle), 0n, "match Mode.Idle");
assertEq(modeCode(Mode.Active), 1n, "match Mode.Active");
assertEq(shapeArea(Shape.Empty), 0n, "match Shape.Empty");
assertEq(shapeArea(Shape.Circle(4n)), 48n, "match Shape.Circle");
const r = makeRect(6n, 7n);
assertEq(r.tag, "Rect", "tagged choice ctor");
assertEq(shapeArea(r), 42n, "match SAL-constructed Rect");
assertEq(widthOnly(r), 6n, "match ignored binding");
assertEq(widthOnly(Shape.Empty), -1n, "match choice wildcard");
"#,
    );
}

#[test]
fn js_nested_record_choice_mvs_exec() {
    let src = "\
record Inner\n  x: Int\n  y: Int\nend\n\
choice Payload\n  NoneVal\n  Boxed(inner: Inner)\nend\n\
record Outer\n  inner: Inner\n  payload: Payload\nend\n\
function mvsCopyIsolation() returns Int\n  effects none\ndo\n\
  let mut a = Outer(inner: Inner(x: 10, y: 20), payload: Boxed(inner: Inner(x: 5, y: 6)))\n\
  let mut b = a\n  b.inner.x = 999\n\
  let mut i = Inner(x: 1, y: 2)\n  let o = Outer(inner: i, payload: NoneVal)\n  i.x = 777\n\
  return a.inner.x + o.inner.x\nend\n\
function bumpEdit(edit o: Outer) returns Unit\n  effects none\ndo\n\
  o.inner.x = o.inner.x + 1\nend\n\
function readDoesNotMutateHost(o: Outer) returns Int\n  effects none\ndo\n\
  let mut copy = o\n  copy.inner.x = 555\n  return copy.inner.x\nend\n\
function eqOuter(a: Outer, b: Outer) returns Bool\n  effects none\ndo\n  return a == b\nend\n\
function extractBoxed(p: Payload) returns Int\n  effects none\ndo\n\
  match p\n    case NoneVal\n      return 0\n    case Boxed(inn)\n      let mut m = inn\n      m.x = m.x + 100\n      return m.x\n  end\nend\n";
    let module = check_sal(src);
    let js = emit_module(&module, EmitTarget::Js).expect("emit js mvs module");

    run_node_esm(
        &js,
        r#"
function assertEq(a, b, msg) {
  if (a !== b) throw new Error(msg + ": got " + String(a) + ", expected " + String(b));
}
assertEq(mvsCopyIsolation(), 11n, "MVS deep clone prevents record aliasing");
const host = { inner: { x: 10n, y: 20n }, payload: Payload.Boxed({ x: 3n, y: 4n }) };
assertEq(readDoesNotMutateHost(host), 555n, "read copy returns mutated copy");
assertEq(host.inner.x, 10n, "read param never mutates host object");
bumpEdit(host);
assertEq(host.inner.x, 11n, "edit param mutates host object in place");
const host2 = { inner: { x: 11n, y: 20n }, payload: { tag: "Boxed", inner: { x: 3n, y: 4n } } };
assertEq(eqOuter(host, host2), true, "structural equality on nested record/choice");
assertEq(extractBoxed(host.payload), 103n, "match payload record clone");
assertEq(host.payload.inner.x, 3n, "match binding mutation does not alias host payload");
"#,
    );
}

#[test]
fn js_exact_decimal128_exec() {
    let src = "\
unit Money: Decimal\n\
record Invoice\n  total: Money\nend\n\
function addPointOneAndTwo() returns Bool\n  effects none\ndo\n\
  let a: Decimal = 0.1\n  let b: Decimal = 0.2\n  let sum: Decimal = a + b\n  return sum == 0.3\nend\n\
function addDec(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return a + b\nend\n\
function mulDec(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return a * b\nend\n\
function decToI8(d: Decimal) returns Int8\n  effects none\ndo\n  return d as Int8\nend\n\
function floatToDec(f: Float64) returns Decimal\n  effects none\ndo\n  return f as Decimal\nend\n\
function u64ToDec(u: UInt64) returns Decimal\n  effects none\ndo\n  return u as Decimal\nend\n\
function makeInvoice() returns Invoice\n  effects none\ndo\n  return Invoice(total: (0.1 + 0.2) Money)\nend\n";
    let module = check_sal(src);
    let js = emit_module(&module, EmitTarget::Js).expect("emit js decimal module");

    run_node_esm(
        &js,
        r#"
function assertEq(a, b, msg) {
  if (a !== b) throw new Error(msg + ": got " + String(a) + ", expected " + String(b));
}
function assertThrowsRange(fn, msg) {
  let threw = false;
  try { fn(); } catch (e) {
    if (e instanceof RangeError) threw = true;
    else throw new Error(msg + ": expected RangeError, got " + e);
  }
  if (!threw) throw new Error(msg + ": expected RangeError");
}
assertEq(addPointOneAndTwo(), true, "0.1 + 0.2 == 0.3 exact");
const inv = makeInvoice();
assertEq(inv.total.m, 3n, "Invoice Money mantissa");
assertEq(inv.total.s, 1, "Invoice Money scale");
const normOk = mulDec({ m: 5n, s: 28 }, { m: 2n, s: 1 });
assertEq(normOk.m, 1n, "normalize-before-overflow mantissa");
assertEq(normOk.s, 28, "normalize-before-overflow scale");
assertEq(decToI8({ m: -1289n, s: 1 }), -128n, "Decimal trunc to Int8");
assertEq(u64ToDec(18446744073709551615n).m, 18446744073709551615n, "UInt64::MAX to Decimal");
const maxDec = { m: 9999999999999999999999999999999999n, s: 0 };
assertThrowsRange(() => addDec(maxDec, { m: 1n, s: 0 }), "Decimal coeff overflow");
assertThrowsRange(() => mulDec({ m: 1n, s: 28 }, { m: 1n, s: 1 }), "Decimal scale overflow");
assertThrowsRange(() => decToI8({ m: 128n, s: 0 }), "Decimal as Int8 overflow");
assertThrowsRange(() => floatToDec(Number.NaN), "NaN as Decimal");
assertThrowsRange(() => floatToDec(Number.POSITIVE_INFINITY), "Inf as Decimal");
"#,
    );
}

#[test]
fn st_case_nested_struct_checked_and_fail_closed_decimal() {
    let src = "\
record Outer\n  inner: Inner\n  code: UInt8\nend\n\
record Inner\n  x: Int\n  y: Int\nend\n\
choice Mode\n  Idle\n  Run\nend\n\
function dispatchMode(m: Mode, flag: Bool, n: Int) returns Int\n  effects none\ndo\n\
  let mut acc: Int = 0\n\
  match m\n    case Idle\n      acc = 1\n    case Run\n      acc = 2\n  end\n\
  match flag\n    case true\n      acc = acc + 10\n    case false\n      acc = acc + 20\n  end\n\
  match n\n    case 0\n      return acc\n    else\n      return acc + n\n  end\nend\n\
function buildOuter(a: Int, b: Int, c: UInt8) returns Outer\n  effects none\ndo\n\
  let mut localOuter = Outer(inner: Inner(x: a, y: b), code: c)\n\
  localOuter.inner.x = localOuter.inner.x + 1\n\
  return Outer(inner: Inner(x: localOuter.inner.x, y: b), code: c + 1)\nend\n\
function checkedMath(a: Int8, b: Int8, w: Int16, u: UInt8) returns Int\n  effects none\ndo\n\
  let q: Int8 = a / b\n  let n: Int8 = w as Int8\n  let wide: Int16 = u as Int16\n\
  return (q as Int) + (n as Int) + (wide as Int)\nend\n";
    let module = check_sal(src);
    let st = emit_module(&module, EmitTarget::St).expect("emit st module");

    // Topological STRUCT ordering: Inner must appear before Outer
    let inner_pos = st.find("TYPE Inner :\nSTRUCT").expect("Inner struct");
    let outer_pos = st.find("TYPE Outer :\nSTRUCT").expect("Outer struct");
    assert!(inner_pos < outer_pos, "Inner must precede Outer:\n{st}");

    // CASE ... OF for Choice, Bool, and Int with ELSE
    assert!(st.contains("CASE m OF"), "missing choice CASE:\n{st}");
    assert!(st.contains("Idle:"), "missing choice arm:\n{st}");
    assert!(st.contains("IF flag THEN"), "missing bool IF:\n{st}");
    assert!(!st.contains("CASE flag OF"), "BOOL is not a CASE selector:\n{st}");
    assert!(st.contains("CASE n OF"), "missing int CASE:\n{st}");
    assert!(st.contains("END_CASE;"), "missing END_CASE:\n{st}");

    // Nested STRUCT field assignment
    assert!(
        st.contains("localOuter.inner.x := a;"),
        "missing nested let struct init:\n{st}"
    );
    assert!(
        st.contains("buildOuter.inner.x := localOuter.inner.x;"),
        "missing nested return struct init:\n{st}"
    );

    // Checked arithmetic helpers and bounds guards
    assert!(st.contains("SAL_FAULT : BOOL;"), "missing fault flag:\n{st}");
    assert!(st.contains("FUNCTION SAL_DIV_SINT : SINT"), "missing SAL_DIV_SINT:\n{st}");
    assert!(
        st.contains("IF (a = -128) AND (b = -1) THEN"),
        "missing MIN / -1 guard:\n{st}"
    );
    assert!(st.contains("FUNCTION SAL_ADD_USINT : USINT"), "missing SAL_ADD_USINT:\n{st}");
    assert!(
        st.contains("FUNCTION SAL_CAST_INT_TO_SINT : SINT"),
        "missing narrowing guard:\n{st}"
    );
    assert!(st.contains("USINT_TO_INT(u)"), "widening should stay direct:\n{st}");

    // Decimal stays fail-closed on ST
    let dec_mod = check_sal(
        "function price(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return a + b\nend\n",
    );
    let err = emit_module(&dec_mod, EmitTarget::St).expect_err("ST must reject Decimal");
    assert_eq!(
        err,
        EmitError::Unsupported {
            target: "st",
            construct: "Decimal".to_string()
        }
    );

    // Payload Choice stays fail-closed on ST
    let payload_mod = check_sal("choice Ev\n  Empty\n  Click(x: Int)\nend\n");
    let err = emit_module(&payload_mod, EmitTarget::St).expect_err("ST must reject payload choice");
    assert!(
        matches!(err, EmitError::Unsupported { target: "st", ref construct } if construct.contains("payload")),
        "unexpected error: {err:?}"
    );
}
