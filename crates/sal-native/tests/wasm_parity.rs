mod common;

use common::{lock_and_reset, parse_wasm_sections, run_node_wasm_with_loader};
use sal_native::runtime::sal_rt_live_allocations;
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{WasmError, compile_module_wasm};

const DECIMAL_PARITY_SAL: &str = "\
function decPointOnePlusTwo() returns Bool do return (0.1 as Decimal) + 0.2 == 0.3 end\n\
function decReversedUntyped() returns Bool\ndo\n  let a: Decimal = 0.1\n  return 0.3 == 0.2 + a\nend\n\
function decFromIntEq() returns Bool do return decimalFromInt(1) == decimalFromInt(1) end\n\
function decBuiltins() returns Int\ndo\n\
  let a = decimalFromScaled(15, 1)\n  let b = decimalFromInt(2)\n  let c = decimalMul(a, b)\n\
  let d = decimalSub(c, decimalFromScaled(5, 1))\n  let m = decimalMantissa(d)\n  let s = decimalScale(d)\n\
  if decimalLessThan(a, d) and decimalEquals(d, 2.5)\n    return m * 10 + s\n  end\n  return -1\nend\n\
function decWide128Lit() returns Bool\ndo\n\
  let big: Decimal = 100000000000000000000.5\n  let base: Decimal = 100000000000000000000.0\n  let neg: Decimal = -100000000000000000000.5\n\
  return (big - base) == 0.5 and (neg + base) == -0.5\nend\n\
function decCmpAll(x: Int, y: Int) returns Int\ndo\n\
  let a: Decimal = x as Decimal\n  let b: Decimal = y as Decimal\n  let mut bits = 0\n\
  if a == b\n    bits = bits + 1\n  end\n  if a != b\n    bits = bits + 2\n  end\n\
  if a < b\n    bits = bits + 4\n  end\n  if a <= b\n    bits = bits + 8\n  end\n\
  if a > b\n    bits = bits + 16\n  end\n  if a >= b\n    bits = bits + 32\n  end\n  return bits\nend\n\
function u64DecRoundtrip(x: UInt64) returns UInt64\ndo\n  let d: Decimal = x as Decimal\n  return d as UInt64\nend\n\
function u64DecPositive(x: UInt64) returns Int\ndo\n  let d: Decimal = x as Decimal\n  if d > 0.0\n    return 1\n  end\n  return 0\nend\n\
function decMulOverflow() returns Int\ndo\n  let a: Decimal = 1000000000000000000\n  return (a * a) as Int\nend\n\
function dec300ToI8() returns Int do return ((300.0 as Decimal) as Int8) as Int end\n\
function float300ToI8() returns Int do return (300.0 as Int8) as Int end\n\
function decNeg1ToU64() returns UInt64 do return ((-1.0) as Decimal) as UInt64 end\n\
function floatNeg1ToU64() returns UInt64 do return (-1.0) as UInt64 end\n\
function floatDivToDec(a: Int, b: Int) returns Int\ndo\n  let f: Float = (a as Float) / (b as Float)\n  return (f as Decimal) as Int\nend\n\
function decToFloatRoundtrip() returns Int\ndo\n  let d: Decimal = 12.5\n  return ((d as Float) * 2.0) as Int\nend\n";

const NESTED_RECORD_CHOICE_SAL: &str = "\
record A\n  v: Int\nend\n\
record B\n  a: A\n  w: Int\nend\n\
record C\n  b: B\n  tag: Int\nend\n\
choice Node\n  Leaf(a: A)\n  Pair(b: B, extra: Int)\n  NoneNode\nend\n\
record Envelope\n  item: Node\n  code: Int\nend\n\
function bumpA(edit a: A) returns Unit do a.v = a.v + 10 end\n\
function bumpB(edit b: B) returns Unit\ndo\n  bumpA(edit b.a)\n  b.w = b.w + 5\nend\n\
function makeC(v: Int) returns C do return C(b: B(a: A(v: v), w: 2), tag: 3) end\n\
function flipNode(n: Node) returns Node\ndo\n\
  match n\n    case Leaf(a)\n      return Pair(b: B(a: A(v: a.v + 1), w: 4), extra: 7)\n    case Pair(b, extra)\n      return Leaf(a: A(v: b.a.v + b.w + extra))\n    case NoneNode\n      return NoneNode\n  end\n  return NoneNode\nend\n\
function nestedRecordAndEdit() returns Int\ndo\n\
  let mut c = makeC(1)\n  let r0 = c.b.a.v\n  let r1 = makeC(8).b.a.v\n  c.b.a.v = 99\n  let r2 = c.b.a.v\n\
  bumpA(edit c.b.a)\n  bumpB(edit c.b)\n  c.b = B(a: c.b.a, w: c.b.w + 1)\n  let r3 = c.b.a.v * 100 + c.b.w\n\
  c.b.a = A(v: 6)\n  return r0 * 1000000 + r1 * 100000 + r2 * 1000 + r3 + c.b.a.v + c.tag\nend\n\
function nestedChoiceAndMatch() returns Int\ndo\n\
  let mut env = Envelope(item: Leaf(a: A(v: 10)), code: 4)\n  env.item = flipNode(env.item)\n  let mut acc = 0\n\
  match env.item\n    case Pair(b, extra)\n      env.item = NoneNode\n      acc = acc + b.a.v * 100 + b.w * 10 + extra\n    case Leaf(a)\n      acc = -1\n    case NoneNode\n      acc = -2\n  end\n\
  let mut n: Node = Pair(b: B(a: A(v: 3), w: 5), extra: 9)\n  n = flipNode(n)\n\
  match n\n    case Leaf(a)\n      acc = acc + a.v\n    else\n      acc = -999\n  end\n  return acc + env.code\nend\n";

const NESTED_DECIMAL_WALLET_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
record Money\n  amt: Decimal\nend\n\
record Wallet\n  primary: Money\n  bonus: Decimal\nend\n\
choice MaybeWallet\n  HasWallet(w: Wallet)\n  EmptyWallet\nend\n\
function makeWallet() returns Wallet\ndo\n  let t1: Decimal = 1.5\n  let t2: Decimal = 2.5\n  return Wallet(primary: Money(amt: t1 + t2), bonus: (0.25 as Decimal) + 0.25)\nend\n\
function bumpWallet(edit w: Wallet) returns Unit\ndo\n  let inc: Decimal = (0.5 as Decimal) + 0.5\n  w.primary.amt = w.primary.amt + inc\n  w.bonus = w.bonus + 0.5\nend\n\
function makeMaybeWallet() returns MaybeWallet do return HasWallet(w: makeWallet()) end\n\
function nestedDecimalWalletCheck() returns Int\ndo\n\
  let mut w = makeWallet()\n  bumpWallet(edit w)\n\
  match makeMaybeWallet()\n    case HasWallet(inner)\n      let total: Decimal = w.primary.amt + w.bonus + inner.primary.amt + inner.bonus\n      return (total * 10.0) as Int\n    case EmptyWallet\n      return -1\n  end\n  return -2\nend\n\
function loopNestedDecimalPeak() returns Int\ndo\n\
  let mut i = 0\n  let mut peak = 0\n  while i < 10\n    let mut w = makeWallet()\n    bumpWallet(edit w)\n    let mw = makeMaybeWallet()\n    let live = sal_rt_live_allocations()\n    if live > peak\n      peak = live\n    end\n    i = i + 1\n  end\n  return peak\nend\n";

const SCALAR_EDIT_WASM_SAL: &str = "\
unit Cents: Int\n\
record A\n  v: Int\nend\n\
record B\n  a: A\nend\n\
record C\n  b: B\nend\n\
record DecBox\n  amt: Decimal\nend\n\
record Point\n  x: Int\n  y: Int\nend\n\
choice Shape\n  Dot\n  Rect(w: Int, h: Int)\n  Shifted(origin: Point, pad: Int)\nend\n\
record Canvas\n  origin: Point\n  active: Shape\nend\n\
function inc(edit x: Int) returns Unit do x = x + 1 end\n\
function incRet(edit x: Int) returns Int\ndo\n  x = x + 1\n  return x * 10\nend\n\
function fwd2(edit x: Int) returns Unit do inc(edit x) end\n\
function fwd1(edit x: Int) returns Unit\ndo\n  fwd2(edit x)\n  x = x + 2\nend\n\
function toggle(edit b: Bool) returns Unit do b = not b end\n\
function incU8(edit u: UInt8) returns Unit do u = u + 1 end\n\
function addF64(edit f: Float64, d: Float64) returns Unit do f = f + d end\n\
function addCents(edit c: Cents, d: Cents) returns Unit do c = c + d end\n\
function addDec(edit d: Decimal, delta: Decimal) returns Unit\ndo\n  let tmp: Decimal = delta + 0.0\n  d = d + tmp\nend\n\
function fwdDec2(edit d: Decimal) returns Unit do addDec(edit d, 0.2) end\n\
function fwdDec1(edit d: Decimal) returns Unit do fwdDec2(edit d) end\n\
function areaOf(s: Shape) returns Int\ndo\n  match s\n    case Dot\n      return 1\n    case Rect(w, h)\n      return w * h\n    case Shifted(pt, pad)\n      return pt.x + pt.y + pad\n  end\n  return 0\nend\n\
function bumpScalar(edit v: Int, delta: Int) returns Unit do v = v + delta end\n\
function mutateNested(edit c: Canvas, dx: Int) returns Int\ndo\n  c.origin.x = c.origin.x + dx\n  return areaOf(c.active) + c.origin.x\nend\n\
function valueSemanticsCheck() returns Int\ndo\n\
  let mut a = Canvas(origin: Point(x: 3, y: 4), active: Rect(w: 5, h: 6))\n  let mut b = a\n  b.origin.x = 99\n\
  let r1 = mutateNested(edit a, 7)\n  let mut counter: Int = 5\n  bumpScalar(edit counter, 8)\n\
  return r1 + a.origin.x + b.origin.x + counter\nend\n\
function scalarEditTypesCheck() returns Int\ndo\n\
  let mut n = 41\n  inc(edit n)\n  if n != 42\n    return -1\n  end\n\
  let mut r = 4\n  let ret = incRet(edit r)\n  if r != 5 or ret != 50\n    return -2\n  end\n\
  let mut flag = false\n  toggle(edit flag)\n  if not flag\n    return -3\n  end\n\
  let mut u: UInt8 = 250\n  incU8(edit u)\n  if (u as Int) != 251\n    return -4\n  end\n\
  let mut f: Float64 = 1.5\n  addF64(edit f, 2.5)\n  if (f as Int) != 4\n    return -5\n  end\n\
  let mut cents: Cents = 100 Cents\n  addCents(edit cents, 25 Cents)\n  if (cents as Int) != 125\n    return -6\n  end\n\
  let mut a = A(v: 9)\n  inc(edit a.v)\n  let mut c = C(b: B(a: A(v: 19)))\n  inc(edit c.b.a.v)\n\
  let mut fw = 7\n  fwd1(edit fw)\n  fwd1(edit c.b.a.v)\n\
  let mut loopN = 0\n  let mut i = 0\n  while i < 5\n    inc(edit loopN)\n    i = i + 1\n  end\n\
  return n + (u as Int) + (f as Int) + (cents as Int) + a.v + c.b.a.v + fw + loopN\nend\n\
function decimalEditCheck() returns Int\ndo\n\
  let mut d: Decimal = 0.1\n  addDec(edit d, 0.2)\n  if d != 0.3\n    return -1\n  end\n\
  fwdDec1(edit d)\n  if d != 0.5\n    return -2\n  end\n\
  let mut bx = DecBox(amt: 1.25)\n  addDec(edit bx.amt, 0.75)\n  if bx.amt != 2.0\n    return -3\n  end\n\
  let mut acc: Decimal = 0.0\n  let mut i = 0\n  while i < 10\n    addDec(edit acc, 0.1)\n    i = i + 1\n  end\n\
  if acc != 1.0\n    return -4\n  end\n  return ((d + bx.amt + acc) * 10.0) as Int\nend\n";

#[test]
fn wasm_decimal_exactness_traps_and_zero_leaks() {
    let _guard = lock_and_reset();
    let artifact = compile_module_wasm(&common::check_sal(DECIMAL_PARITY_SAL)).expect("compile WASM dec");

    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decPointOnePlusTwo", &[]).expect("0.1+0.2"), 1);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decReversedUntyped", &[]).expect("rev"), 1);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decFromIntEq", &[]).expect("fromInt"), 1);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decBuiltins", &[]).expect("builtins"), 251);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decWide128Lit", &[]).expect("128-bit"), 1);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decCmpAll", &[1, 2]).expect("cmp <"), 14);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decCmpAll", &[2, 2]).expect("cmp =="), 41);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decCmpAll", &[3, 2]).expect("cmp >"), 50);
    assert_eq!(sal_rt_live_allocations(), 0);

    let big_u64 = (1u64 << 63) + 5;
    let rt_u64 = run_wasm_with_runtime(&artifact.bytes, "u64DecRoundtrip", &[big_u64.cast_signed()])
        .expect("UInt64 roundtrip")
        .cast_unsigned();
    assert_eq!(rt_u64, big_u64);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "u64DecPositive", &[(1u64 << 63).cast_signed()]).expect("u64 > 0"), 1);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decToFloatRoundtrip", &[]).expect("f64"), 25);
    assert_eq!(sal_rt_live_allocations(), 0);

    for trap_fn in ["decMulOverflow", "dec300ToI8", "float300ToI8", "decNeg1ToU64", "floatNeg1ToU64"] {
        let res = run_wasm_with_runtime(&artifact.bytes, trap_fn, &[]);
        assert!(matches!(res, Err(WasmError::Trap { .. })), "{trap_fn} must trap, got {res:?}");
        assert_eq!(sal_rt_live_allocations(), 0, "{trap_fn} leaked handles");
    }
    assert!(matches!(run_wasm_with_runtime(&artifact.bytes, "floatDivToDec", &[1, 0]), Err(WasmError::Trap { .. })));
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decPointOnePlusTwo", &[]).expect("post-trap"), 1);
    assert_eq!(sal_rt_live_allocations(), 0);

    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        false,
        "if (loaded.decPointOnePlusTwo() !== true) throw new Error('es 0.1+0.2');\n\
         if (loaded.decFromIntEq() !== true) throw new Error('es fromInt');\n\
         if (loaded.decWide128Lit() !== true) throw new Error('es 128-bit');\n\
         if (BigInt.asUintN(64, loaded.u64DecRoundtrip(1n << 63n)) !== (1n << 63n)) throw new Error('es u64');\n\
         mustTrap('es overflow', () => loaded.decMulOverflow());\n\
         mustTrap('es 300->i8', () => loaded.dec300ToI8());\n\
         mustTrap('es -1->u64', () => loaded.decNeg1ToU64());\n\
         if (loaded.liveAllocations() !== 0) throw new Error('es leaked: ' + loaded.liveAllocations());",
    );
}

#[test]
fn wasm_nested_record_choice_and_self_aliasing() {
    let artifact = compile_module_wasm(&common::check_sal(NESTED_RECORD_CHOICE_SAL)).expect("compile nested");
    assert_eq!(parse_wasm_sections(&artifact.bytes).into_iter().map(|(id, _)| id).collect::<Vec<_>>(), vec![1, 3, 5, 6, 7, 10]);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "nestedRecordAndEdit", &[]).expect("rec"), 1_910_917);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "nestedChoiceAndMatch", &[]).expect("choice"), 1_168);

    let out_of_order = "\
record Outer\n  opt: Opt\n  n: Int\nend\n\
choice Opt\n  SomeInner(inner: Inner)\n  NoInner\nend\n\
record Inner\n  x: Int\nend\n\
function testDeclOrder() returns Int\ndo\n\
  let o = Outer(opt: SomeInner(inner: Inner(x: 42)), n: 8)\n\
  match o.opt\n    case SomeInner(i)\n      return i.x + o.n\n    case NoInner\n      return 0\n  end\n  return -1\nend\n";
    let ooo = compile_module_wasm(&common::check_sal(out_of_order)).expect("compile out-of-order");
    assert_eq!(parse_wasm_sections(&ooo.bytes).into_iter().map(|(id, _)| id).collect::<Vec<_>>(), vec![1, 3, 5, 6, 7, 10]);
    assert_eq!(run_wasm_with_runtime(&ooo.bytes, "testDeclOrder", &[]).expect("decl order"), 50);
}

#[test]
fn wasm_nested_decimal_record_choice_zero_leaks() {
    let _guard = lock_and_reset();
    let artifact = compile_module_wasm(&common::check_sal(NESTED_DECIMAL_WALLET_SAL)).expect("compile wallet");
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "nestedDecimalWalletCheck", &[]).expect("wallet"), 105);
    assert_eq!(sal_rt_live_allocations(), 0, "nestedDecimalWalletCheck leaked handles");
    let peak = run_wasm_with_runtime(&artifact.bytes, "loopNestedDecimalPeak", &[]).expect("peak");
    assert!(peak <= 60, "callee decimal temps leaked inside loop: peak={peak}");
    assert_eq!(sal_rt_live_allocations(), 0, "loopNestedDecimalPeak leaked handles");
}

#[test]
fn wasm_scalar_edit_params_and_value_semantics() {
    let _guard = lock_and_reset();
    let pure_scalar = "\
function inc(edit x: Int) returns Unit do x = x + 1 end\n\
function runPure() returns Int\ndo\n  let mut n = 41\n  inc(edit n)\n  return n\nend\n";
    let pure = compile_module_wasm(&common::check_sal(pure_scalar)).expect("compile pure scalar edit");
    assert_eq!(parse_wasm_sections(&pure.bytes).into_iter().map(|(id, _)| id).collect::<Vec<_>>(), vec![1, 3, 5, 6, 7, 10]);
    assert_eq!(run_wasm_with_runtime(&pure.bytes, "runPure", &[]).expect("runPure"), 42);
    run_node_wasm_with_loader(
        &pure.bytes,
        &pure.js_loader,
        false,
        "if (loaded.runPure() !== 42n) throw new Error('es runPure');\n\
         const mem = new BigInt64Array(loaded.memory.buffer);\n\
         mem[0] = 41n; loaded.inc(0);\n\
         if (mem[0] !== 42n) throw new Error('es direct inc: ' + mem[0]);",
    );

    let artifact = compile_module_wasm(&common::check_sal(SCALAR_EDIT_WASM_SAL)).expect("compile scalar edit");
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "scalarEditTypesCheck", &[]).expect("types"), 470);
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "decimalEditCheck", &[]).expect("dec"), 35);
    assert_eq!(sal_rt_live_allocations(), 0, "decimalEditCheck leaked handles");
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "valueSemanticsCheck", &[]).expect("vsc"), 162);
    assert_eq!(sal_rt_live_allocations(), 0, "valueSemanticsCheck leaked handles");

    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        false,
        "if (loaded.scalarEditTypesCheck() !== 470n) throw new Error('es types');\n\
         if (loaded.decimalEditCheck() !== 35n) throw new Error('es dec');\n\
         if (loaded.valueSemanticsCheck() !== 162n) throw new Error('es valueSemanticsCheck');\n\
         if (loaded.liveAllocations() !== 0) throw new Error('es leaked: ' + loaded.liveAllocations());",
    );
}
