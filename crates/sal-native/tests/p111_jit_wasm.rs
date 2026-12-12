//! Phase 1.1.1 parity across Cranelift JIT, Cranelift AOT and WebAssembly: `for` ranges,
//! `break` / `continue`, `if` / `match` expressions, bitwise ops with checked shifts and
//! rotates, fixed-size arrays, disjoint field `edit`, namespaces and `assert` / `assertEq`,
//! plus the Wave 2A-2 red-team regressions (array returns, structural `assertEq`, effectful
//! `arrayLength`, diverging branches, rotate hints, shadowing, payload tails, branch `old`).

mod common;

use common::{check_sal, compile_and_link_aot, lock_and_reset, node_available, run_aot_case};
use sal_native::runtime::sal_rt_live_allocations;
use sal_native::jit::{compile_module_native, compile_module_native_for_entry, run_module_tests_native};
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{compile_module_object, compile_module_wasm};
use std::fmt::Write as _;

const LOOPS: &str = "\
function forSum() returns Int\n  var total = 0\n  for index in 0..100\n    if index % 2 == 1\n      continue\n    end\n    if index >= 10\n      break\n    end\n    total = total + index\n  end\n  return total\nend\n\
function forInt32() returns Int\n  var total: Int32 = 0\n  let lo: Int32 = -3\n  for i in lo..5\n    total = total + i\n  end\n  return total as Int\nend\n\
function forU8Full() returns Int\n  var count = 0\n  var last: UInt8 = 0\n  let top: UInt8 = 255\n  for i in 0..top\n    count = count + 1\n    last = i\n  end\n  return count * 1000 + (last as Int)\nend\n\
function forU8Continue() returns Int\n  var odd = 0\n  let top: UInt8 = 255\n  for i in 250..top\n    if i % 2 == 0\n      continue\n    end\n    odd = odd + (i as Int)\n  end\n  return odd\nend\n\
function forEmpty() returns Int\n  var n = 0\n  for i in 5..5\n    n = n + 1\n  end\n  for i in 9..2\n    n = n + 1\n  end\n  return n\nend\n\
function whileContinue() returns Int\n  var n = 0\n  while true\n    n = n + 1\n    if n < 5\n      continue\n    end\n    break\n  end\n  return n\nend\n\
function nestedReturn() returns Int\n  for i in 0..10\n    for j in 0..10\n      if j > i\n        break\n      end\n      if i * j == 12\n        return i * 100 + j\n      end\n    end\n  end\n  return -1\nend\n";

const BRANCHES: &str = "\
record Pair\n  a: Int\n  b: Int\nend\n\
choice Light\n  Red\n  Amber\n  Green(seconds: Int)\nend\n\
function signOf(x: Int) returns Int\n  return if x > 0\n    1\n  else if x < 0\n    -1\n  else\n    0\n  end\nend\n\
function ifExpr() returns Int\n  return signOf(9) * 100 + signOf(-4) * 10 + signOf(0)\nend\n\
function wait(light: Light) returns Int\n  let base = match light\n    case Red\n      30\n    case Amber\n      5\n    case Green(seconds)\n      let doubled = seconds * 2\n      doubled + 1\n  end\n  return base\nend\n\
function matchExpr() returns Int\n  return wait(Green(seconds: 20)) * 100 + wait(Amber) + wait(Red) * 10000\nend\n\
function narrowIf() returns Int\n  let x: UInt8 = if true\n    200\n  else\n    1\n  end\n  return x as Int\nend\n\
function earlyRet(x: Int) returns Int\n  let y = if x > 0\n    x\n  else\n    return 100\n  end\n  return y + 1\nend\n\
function neverExpr() returns Int\n  return earlyRet(5) * 1000 + earlyRet(-5)\nend\n\
function loopExprExit() returns Int\n  var total = 0\n  for i in 0..10\n    total = total + if i == 3\n      continue\n    else if i > 5\n      break\n    else\n      i\n    end\n  end\n  return total\nend\n\
function lazyLogic() returns Int\n  let d = 0\n  if d != 0 and 10 / d > 1\n    return -1\n  end\n  let v = if d == 0 or 10 / d > 1\n    7\n  else\n    8\n  end\n  return v\nend\n\
function recordIf(flag: Bool) returns Int\n  let p = if flag\n    Pair(a: 1, b: 2)\n  else\n    Pair(a: 3, b: 4)\n  end\n  return p.a * 10 + p.b\nend\n\
function recordIfBoth() returns Int\n  return recordIf(true) * 100 + recordIf(false)\nend\n\
function choiceMatchExpr() returns Int\n  let next: Light = match Amber\n    case Red\n      Green(seconds: 3)\n    case Amber\n      Red\n    case Green(seconds)\n      Amber\n  end\n  return wait(next)\nend\n";

const BITS: &str = "\
function bitsBasic() returns Int\n  let a = 0b1100\n  let b = 0b1010\n  return (a & b) * 100 + (a | b) * 10 + (a ^ b) + ~0\nend\n\
function bitNotU8() returns Int\n  let x: UInt8 = 0x0F\n  return (~x) as Int\nend\n\
function shlI8() returns Int\n  let x: Int8 = 0x40\n  return (x << 1) as Int\nend\n\
function shlU8Lit() returns Int\n  let x: UInt8 = 1 << 7\n  return x as Int\nend\n\
function shrI8() returns Int\n  let x: Int8 = -128\n  return (x >> 7) as Int\nend\n\
function shrU8() returns Int\n  let x: UInt8 = 0x80\n  return (x >> 7) as Int\nend\n\
function shrI16() returns Int\n  let x: Int16 = -32768\n  let n: Int16 = 15\n  return (x >> n) as Int\nend\n\
function shrU16() returns Int\n  let x: UInt16 = 0x8000\n  let n: UInt32 = 15\n  return (x >> n) as Int\nend\n\
function shrU32() returns Int\n  let x: UInt32 = 0xF000_0000\n  let n: UInt32 = 28\n  return (x >> n) as Int\nend\n\
function shrI32() returns Int\n  let x: Int32 = -64\n  return (x >> 3) as Int\nend\n\
function shift64() returns Int\n  return (1 << 62) + (-16 >> 2)\nend\n\
function shrU64() returns Int\n  let x: UInt64 = 0x8000_0000_0000_0000\n  return (x >> 63) as Int\nend\n\
function rotU8() returns Int\n  let x: UInt8 = 0b1000_0001\n  return rotateLeft(x, 1) as Int\nend\n\
function rotU16() returns Int\n  let x: UInt16 = 1\n  let n: UInt32 = 1\n  return rotateRight(x, n) as Int\nend\n\
function rotI8() returns Int\n  let x: Int8 = -128\n  return rotateLeft(x, 1) as Int\nend\n\
function rotI16() returns Int\n  let x: Int16 = 1\n  return rotateRight(x, 1) as Int\nend\n\
function rotU32() returns Int\n  let x: UInt32 = 0x8000_0001\n  return rotateLeft(x, 4) as Int\nend\n\
function rot64() returns Int\n  return rotateRight(1, 1)\nend\n\
function trapShl64() returns Int\n  let x = 1\n  let n = 64\n  return x << n\nend\n\
function trapShlNeg() returns Int\n  let x = 1\n  let n = -1\n  return x << n\nend\n\
function trapShlU8() returns Int\n  let x: UInt8 = 1\n  let n: UInt8 = 8\n  return (x << n) as Int\nend\n\
function trapShrI16() returns Int\n  let x: Int16 = 1\n  let n: Int16 = 16\n  return (x >> n) as Int\nend\n\
function trapRotU8() returns Int\n  let x: UInt8 = 1\n  let n: UInt8 = 8\n  return rotateLeft(x, n) as Int\nend\n\
function trapRotNeg() returns Int\n  let n = -1\n  return rotateRight(5, n)\nend\n";

const ARRAYS: &str = "\
record Pages\n  rows: Array<Array<Int, 2>, 2>\nend\nfunction nestedPut() returns Int\n  var p = Pages(rows: [[1, 2], [3, 4]])\n  var a = [[5, 6], [7, 8]]\n  var b = [p, p]\n  let i: UInt32 = 1\n  arraySet(edit a[i], 0, 9)\n  arraySet(edit p.rows[i], 0, arrayGet(arrayGet(p.rows, i), 0) + 1)\n  arraySet(edit b[i].rows[0], 1, 5)\n  return a[1][0] * 100 + p.rows[1][0] * 10 + b[1].rows[0][1]\nend\nfunction pairTemp() returns Array<Int, 2>\n  return [10, 20]\nend\nfunction tempView() returns Int\n  return sliceGet(asSlice([1, 2, 3]), 1) + sliceGet(asSlice(pairTemp()), 0)\nend\nfunction branchWidth() returns Int\n  let x: UInt8 = 42\n  let y = if true\n    250\n  else\n    x\n  end\n  let z = match 0\n  case 0\n    1\n  else\n    x\n  end\n  return rotateLeft(y + z, 1) as Int\nend\n\
record Holder\n  vals: Array<Int, 3>\n  tag: Int\nend\n\
record Account\n  balance: Int\nend\n\
record Bank\n  low: Account\n  high: Account\nend\n\
function arraySum() returns Int\n  var xs = [10, 20, 30]\n  arraySet(edit xs, 1, 25)\n  var total = 0\n  for i in 0..arrayLength(xs)\n    total = total + arrayGet(xs, i)\n  end\n  return total\nend\n\
function arrayU8() returns Int\n  var xs: Array<UInt8, 3> = [1, 2, 3]\n  let i: UInt32 = 2\n  arraySet(edit xs, i, 250)\n  let j: Int32 = 2\n  return arrayGet(xs, j) as Int\nend\n\
function bump(edit xs: Array<Int, 2>, i: Int32) returns Unit\n  let next = arrayGet(xs, i) + 1\n  arraySet(edit xs, i, next)\n  return Unit\nend\n\
function arrayEdit() returns Int\n  var xs = [5, 7]\n  bump(edit xs, 1)\n  return arrayGet(xs, 1) * 10 + arrayGet(xs, 0)\nend\n\
function arrayInRecord() returns Int\n  var h = Holder(vals: [1, 2, 3], tag: 4)\n  arraySet(edit h.vals, 0, 9)\n  return arrayGet(h.vals, 0) * 100 + arrayGet(h.vals, 2) * 10 + h.tag\nend\n\
function trapArrGet() returns Int\n  let xs = [1, 2, 3]\n  let i = 3\n  return arrayGet(xs, i)\nend\n\
function trapArrNeg() returns Int\n  let xs = [1, 2, 3]\n  let i: Int32 = -1\n  return arrayGet(xs, i)\nend\n\
function trapArrSet() returns Int\n  var xs = [1, 2, 3]\n  let i: UInt32 = 3\n  arraySet(edit xs, i, 9)\n  return 0\nend\n\
function move(edit from: Account, edit to: Account, amount: Int) returns Unit\n  from.balance = from.balance - amount\n  to.balance = to.balance + amount\n  return Unit\nend\n\
function disjointEdit() returns Int\n  var bank = Bank(low: Account(balance: 100), high: Account(balance: 7))\n  move(edit bank.low, edit bank.high, 30)\n  return bank.low.balance * 1000 + bank.high.balance\nend\n\
namespace bank\n  function open(n: Int) returns Int\n    return n + 1\n  end\n  function twice() returns Int\n    return open(1) + bank::open(2)\n  end\nend\n\
function namespaced() returns Int\n  return bank::open(41) * 10 + bank::twice()\nend\n\
function assertOk() returns Int\n  assertEq(2 + 2, 4)\n  assert(true)\n  let x: UInt8 = 7\n  assertEq(x, 7)\n  return 1\nend\n\
function trapAssertEq() returns Int\n  assertEq(2 + 2, 5)\n  return 1\nend\n\
function trapAssert() returns Int\n  assert(1 == 2)\n  return 1\nend\n";

/// `(function, Some(expected) | None for a trap)`.
const CASES: &[(&str, Option<i64>)] = &[
    ("forSum", Some(20)), ("forInt32", Some(4)), ("forU8Full", Some(255_254)), ("forU8Continue", Some(251 + 253)),
    ("forEmpty", Some(0)), ("whileContinue", Some(5)), ("nestedReturn", Some(403)),
    ("ifExpr", Some(90)), ("matchExpr", Some(304_105)), ("narrowIf", Some(200)), ("neverExpr", Some(6100)),
    ("loopExprExit", Some(12)), ("lazyLogic", Some(7)), ("recordIfBoth", Some(1234)), ("choiceMatchExpr", Some(30)),
    ("bitsBasic", Some(945)), ("bitNotU8", Some(240)), ("shlI8", Some(-128)), ("shlU8Lit", Some(128)),
    ("shrI8", Some(-1)), ("shrU8", Some(1)), ("shrI16", Some(-1)), ("shrU16", Some(1)), ("shrU32", Some(15)),
    ("shrI32", Some(-8)), ("shift64", Some((1 << 62) - 4)), ("shrU64", Some(1)), ("rotU8", Some(3)),
    ("rotU16", Some(0x8000)), ("rotI8", Some(1)), ("rotI16", Some(-32768)), ("rotU32", Some(0x18)),
    ("rot64", Some(i64::MIN)),
    ("trapShl64", None), ("trapShlNeg", None), ("trapShlU8", None), ("trapShrI16", None), ("trapRotU8", None),
    ("trapRotNeg", None),
    ("nestedPut", Some(945)), ("tempView", Some(12)), ("branchWidth", Some(247)),
    ("arraySum", Some(65)), ("arrayU8", Some(250)), ("arrayEdit", Some(85)), ("arrayInRecord", Some(934)),
    ("trapArrGet", None), ("trapArrNeg", None), ("trapArrSet", None), ("disjointEdit", Some(70_037)),
    ("namespaced", Some(425)), ("assertOk", Some(1)), ("trapAssertEq", None), ("trapAssert", None),
];

fn source() -> String {
    format!("{LOOPS}{BRANCHES}{BITS}{ARRAYS}")
}

#[test]
fn jit_executes_phase_111_features() {
    let _guard = lock_and_reset();
    let module = check_sal(&source());
    let compiled = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    for &(name, expected) in CASES {
        let got = compiled.call_i64(name, &[]).ok();
        assert_eq!(got, expected, "JIT `{name}`");
    }
    assert_eq!(compiled.call_i64("bank::open", &[41]).ok(), Some(42));
    let entry = compile_module_native_for_entry(&module, "bank::twice").unwrap_or_else(|e| panic!("entry: {e}"));
    assert_eq!(entry.call_i64("bank::twice", &[]).ok(), Some(5));
}

#[test]
fn aot_matches_jit_on_phase_111_features() {
    let module = check_sal(&source());
    let artifact = compile_module_object(&module).unwrap_or_else(|e| panic!("AOT compile: {e}"));
    assert!(artifact.exports.iter().any(|s| s == "sal_ns_4bank4open"), "{:?}", artifact.exports);
    let mut c_main = String::from("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <signal.h>\n");
    c_main.push_str("static void on_trap(int sig) { _Exit(100 + sig); }\nextern int64_t sal_ns_4bank4open(int64_t);\n");
    for (name, _) in CASES {
        let _ = writeln!(c_main, "extern int64_t {name}(void);");
    }
    c_main.push_str("int main(int argc, char **argv) {\n  signal(SIGILL, on_trap); signal(SIGTRAP, on_trap); signal(SIGFPE, on_trap);\n  int k = atoi(argv[1]);\n  int64_t r = 0;\n  switch (k) {\n");
    for (idx, (name, _)) in CASES.iter().enumerate() {
        let _ = writeln!(c_main, "    case {idx}: r = {name}(); break;");
    }
    c_main.push_str("    default: r = sal_ns_4bank4open(41); break;\n  }\n  printf(\"%lld\\n\", (long long)r);\n  return 0;\n}\n");
    let (_dir, exe) = compile_and_link_aot(&module, &c_main, "p111_aot", None);
    let run = |arg: &str| {
        let out = run_aot_case(&exe, arg);
        let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
        out.status.success().then(|| text.parse::<i64>().ok()).flatten()
    };
    for (idx, &(name, expected)) in CASES.iter().enumerate() {
        assert_eq!(run(&idx.to_string()), expected, "AOT `{name}`");
    }
    assert_eq!(run("9999"), Some(42), "AOT `sal_ns_4bank4open`");
}

#[test]
fn wasm_matches_jit_on_phase_111_features() {
    if !node_available() {
        eprintln!("skipping WASM execution: node is unavailable");
        return;
    }
    let _guard = lock_and_reset();
    let module = check_sal(&source());
    let artifact = compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM compile: {e}"));
    assert!(artifact.exports.iter().any(|s| s == "bank::open"), "{:?}", artifact.exports);
    for &(name, expected) in CASES {
        let got = run_wasm_with_runtime(&artifact.bytes, name, &[]).ok();
        assert_eq!(got, expected, "WASM `{name}`");
    }
    assert_eq!(run_wasm_with_runtime(&artifact.bytes, "bank::open", &[41]).ok(), Some(42));
}

#[test]
fn native_test_runner_reports_each_test() {
    let _guard = lock_and_reset();
    let src = "function add(a: Int, b: Int) returns Int\n  return a + b\nend\n\
test \"passes\"\n  assertEq(add(2, 3), 5)\n  assert(add(1, 1) == 2)\nend\n\
test \"assert fails\"\n  assert(add(1, 1) == 3)\nend\n\
test \"assertEq fails\"\n  let x: UInt8 = 7\n  assertEq(x, 8)\nend\n\
test \"early return passes\"\n  if add(1, 2) == 3\n    return\n  end\n  assert(false)\nend\n\
namespace shapes\n  function square(n: Int) returns Int\n    return n * n\n  end\n  test \"square\"\n    assertEq(square(4), 16)\n  end\nend\n\
test \"entry\"\n  assertEq(shapes::square(3), 9)\nend\n\
function entry() returns Int\n  return 1\nend\n";
    let module = check_sal(src);
    let results = run_module_tests_native(&module).unwrap_or_else(|e| panic!("test runner: {e}"));
    let summary: Vec<(&str, bool)> = results.iter().map(|(n, r)| (n.as_str(), r.is_ok())).collect();
    assert_eq!(
        summary,
        [
            ("passes", true),
            ("assert fails", false),
            ("assertEq fails", false),
            ("early return passes", true),
            ("shapes::square", true),
            ("entry", true),
        ]
    );
    let compiled = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    assert_eq!(compiled.call_i64("entry", &[]).ok(), Some(1));
    assert!(compile_module_wasm(&module).is_ok());
    assert!(compile_module_object(&module).is_ok());
}

/// Wave 2A-2 regressions shared by every backend (WebAssembly 1.0 has no `String`).
const WAVE2: &str = "\
record P\n  a: Int\n  b: Int\nend\n\
choice Shape\n  Dot\n  Box(p: P)\n  Row(xs: Array<Int, 2>)\nend\n\
function mkArr(x: Int32) returns Array<Int32, 3>\n  return [x, x + 1, x + 2]\nend\n\
function arrRet() returns Int\n  let xs = mkArr(5)\n  return (arrayGet(xs, 0) + arrayGet(xs, 2)) as Int\nend\n\
function mkGrid(k: Int) returns Array<Array<Int, 2>, 2>\n  return [[k, 2], [3, 4]]\nend\n\
function gridRet() returns Int\n  let g = mkGrid(1)\n  return arrayGet(arrayGet(g, 1), 0) * 10 + arrayGet(arrayGet(g, 0), 0)\nend\n\
function mkDecs() returns Array<Decimal, 2>\n  let a: Decimal = 1.5\n  let b: Decimal = 2.25\n  return [a, a + b]\nend\n\
function decArrRet() returns Int\n  let ds = mkDecs()\n  let total = arrayGet(ds, 0) + arrayGet(ds, 1)\n  if total == 5.25\n    return 1\n  end\n  return 0\nend\n\
function bumpDecs(edit ds: Array<Decimal, 2>) returns Unit\n  let one: Decimal = 1.0\n  let next = arrayGet(ds, 0) + one\n  arraySet(edit ds, 0, next)\n  return Unit\nend\n\
function decArrEdit() returns Int\n  var ds = mkDecs()\n  bumpDecs(edit ds)\n  if arrayGet(ds, 0) == 2.5\n    return 1\n  end\n  return 0\nend\n\
function eqAgg() returns Int\n  assertEq(P(a: 1, b: 2), P(a: 1, b: 2))\n  assertEq([1, 2], [1, 2])\n  let xs = [3, 4]\n  assertEq(xs, [3, 4])\n  assertEq(Box(p: P(a: 1, b: 2)), Box(p: P(a: 1, b: 2)))\n  assertEq(Row(xs: [4, 5]), Row(xs: [4, 5]))\n  assertEq(Dot, Dot)\n  return 1\nend\n\
function trapEqRecord() returns Int\n  assertEq(P(a: 1, b: 2), P(a: 1, b: 3))\n  return 1\nend\n\
function trapEqArray() returns Int\n  let xs = [1, 2]\n  assertEq(xs, [1, 3])\n  return 1\nend\n\
function trapEqPayload() returns Int\n  assertEq(Box(p: P(a: 1, b: 2)), Box(p: P(a: 9, b: 2)))\n  return 1\nend\n\
function trapEqTag() returns Int\n  assertEq(Dot, Box(p: P(a: 1, b: 2)))\n  return 1\nend\n\
function trapEqRowPayload() returns Int\n  assertEq(Row(xs: [4, 5]), Row(xs: [4, 6]))\n  return 1\nend\n\
function trapLenDiv() returns Int\n  let d = 0\n  return arrayLength([10 / d])\nend\n\
function trapLenGet() returns Int\n  let m = [[1, 2], [3, 4]]\n  let i = 999\n  return arrayLength(arrayGet(m, i))\nend\n\
function bumpRet(edit c: Array<Int, 1>) returns Array<Int, 2>\n  let next = arrayGet(c, 0) + 1\n  arraySet(edit c, 0, next)\n  return [1, 2]\nend\n\
function lenCall() returns Int\n  var counter = [0]\n  let n = arrayLength(bumpRet(edit counter))\n  return n * 10 + arrayGet(counter, 0)\nend\n\
function lenEarly() returns Int\n  let n = arrayLength(if true\n    return 42\n  else\n    [1, 2]\n  end)\n  return n\nend\n\
function nestedDiverge(c1: Bool, c2: Bool) returns Int\n  let x = if c1\n    if c2\n      return 1\n    else\n      return 2\n    end\n  else\n    3 as UInt8\n  end\n  return (x as Int) * 10\nend\n\
function divergeA() returns Int\n  return nestedDiverge(true, true) * 1000 + nestedDiverge(true, false) * 100 + nestedDiverge(false, true)\nend\n\
function divergeLhs(c: Bool) returns Int\n  let u: UInt8 = 5\n  let v = (if c\n    if u > 1\n      return 1\n    else\n      return 2\n    end\n  else\n    3 as UInt8\n  end) + u\n  return v as Int\nend\n\
function divergeB() returns Int\n  return divergeLhs(true) * 10 + divergeLhs(false)\nend\n\
function divergeMatch(k: Int) returns Int\n  let x = match k\n    case 0\n      if k == 0\n        return 7\n      else\n        return 8\n      end\n    case _\n      9 as UInt8\n  end\n  return x as Int\nend\n\
function divergeC() returns Int\n  return divergeMatch(0) * 100 + divergeMatch(1)\nend\n\
function rotHint() returns Int\n  let x: UInt8 = rotateLeft(1, 3)\n  let y: UInt8 = rotateRight(1, 1)\n  return (x as Int) * 1000 + (y as Int)\nend\n\
function shadowIf(flag: Bool) returns Int\n  let x = P(a: 1, b: 2)\n  let r = if flag\n    let x: Int = 5\n    x\n  else\n    x.a\n  end\n  return r + x.b * 100\nend\n\
function shadowRet() returns Int\n  return shadowIf(true) * 1000 + shadowIf(false)\nend\n\
function payloadRec(s: Shape) returns Int\n  let p = match s\n    case Box(p)\n      p\n    case _\n      return -1\n  end\n  return p.a * 10 + p.b\nend\n\
function payloadArr(s: Shape) returns Int\n  let ys = match s\n    case Row(xs)\n      xs\n    case _\n      return -1\n  end\n  return arrayGet(ys, 0) * 10 + arrayGet(ys, 1)\nend\n\
function payloadAll() returns Int\n  return payloadRec(Box(p: P(a: 1, b: 2))) * 10000 + payloadArr(Row(xs: [5, 6])) * 100 + payloadRec(Dot) + 1\nend\n\
function bumpIf(edit a: P, up: Bool) returns Unit\n  ensures if up\n    a.a == old(a.a) + 1\n  else\n    a.a == old(a.a) - 1\n  end\n  if up\n    a.a = a.a + 1\n  else\n    a.a = a.a - 1\n  end\n  return Unit\nend\n\
function oldIf() returns Int\n  var p = P(a: 10, b: 0)\n  bumpIf(edit p, true)\n  bumpIf(edit p, true)\n  bumpIf(edit p, false)\n  return p.a\nend\n\
function badIf(edit a: P, up: Bool) returns Unit\n  ensures if up\n    a.a == old(a.a) + 1\n  else\n    a.a == old(a.a)\n  end\n  a.a = a.a + 1\n  return Unit\nend\n\
function trapOldIf() returns Int\n  var p = P(a: 1, b: 0)\n  badIf(edit p, false)\n  return p.a\nend\n\
function discardAgg() returns Int\n  P(a: 1, b: 2)\n  [1, 2]\n  return 3\nend\n\
function trapDiscard() returns Int\n  let m = [[1, 2], [3, 4]]\n  let i = 7\n  arrayGet(m, i)\n  return 0\nend\n\
namespace rt\n  extern function sal_rt_live_allocations() returns Int\nend\n\
function liveNs() returns Int\n  return rt::sal_rt_live_allocations()\nend\n";

/// `String` `assertEq` regressions (Cranelift JIT and AOT only).
const WAVE2_STR: &str = "\
record Named\n  name: String\n  n: Int\nend\n\
function eqStr() returns Int\n  assertEq(\"hi\", \"hi\")\n  assertEq(Named(name: \"x\", n: 1), Named(name: \"x\", n: 1))\n  return 1\nend\n\
function trapEqStr() returns Int\n  assertEq(\"hi\", \"ho\")\n  return 1\nend\n\
function trapEqNamed() returns Int\n  assertEq(Named(name: \"x\", n: 1), Named(name: \"y\", n: 1))\n  return 1\nend\n";

/// `(function, Some(expected) | None for a trap)` for [`WAVE2`].
const WAVE2_CASES: &[(&str, Option<i64>)] = &[
    ("arrRet", Some(12)), ("gridRet", Some(31)), ("decArrRet", Some(1)), ("decArrEdit", Some(1)),
    ("eqAgg", Some(1)), ("trapEqRecord", None), ("trapEqArray", None), ("trapEqPayload", None),
    ("trapEqTag", None), ("trapEqRowPayload", None), ("trapLenDiv", None), ("trapLenGet", None),
    ("lenCall", Some(21)), ("lenEarly", Some(42)), ("divergeA", Some(1230)), ("divergeB", Some(18)),
    ("divergeC", Some(709)), ("rotHint", Some(8128)), ("shadowRet", Some(205_201)), ("payloadAll", Some(125_600)),
    ("oldIf", Some(11)), ("trapOldIf", None), ("discardAgg", Some(3)), ("trapDiscard", None), ("liveNs", Some(0)),
];

/// `(function, Some(expected) | None for a trap)` for [`WAVE2_STR`].
const WAVE2_STR_CASES: &[(&str, Option<i64>)] = &[("eqStr", Some(1)), ("trapEqStr", None), ("trapEqNamed", None)];

fn wave2_native_cases() -> impl Iterator<Item = &'static (&'static str, Option<i64>)> {
    WAVE2_CASES.iter().chain(WAVE2_STR_CASES)
}

#[test]
fn jit_closes_wave2a2_findings_without_leaks() {
    let _guard = lock_and_reset();
    let module = check_sal(&format!("{WAVE2}{WAVE2_STR}"));
    let compiled = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    for &(name, expected) in wave2_native_cases() {
        let got = compiled.call_i64(name, &[]).ok();
        assert_eq!(got, expected, "JIT `{name}`");
        if expected.is_some() {
            assert_eq!(sal_rt_live_allocations(), 0, "JIT `{name}` leaked runtime allocations");
        }
    }
}

#[test]
fn aot_closes_wave2a2_findings_without_leaks() {
    let module = check_sal(&format!("{WAVE2}{WAVE2_STR}"));
    let cases: Vec<&(&str, Option<i64>)> = wave2_native_cases().collect();
    let mut c_main = String::from("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <signal.h>\n");
    c_main.push_str("static void on_trap(int sig) { _Exit(100 + sig); }\nextern int64_t sal_rt_live_allocations(void);\n");
    for (name, _) in &cases {
        let _ = writeln!(c_main, "extern int64_t {name}(void);");
    }
    c_main.push_str("int main(int argc, char **argv) {\n  signal(SIGILL, on_trap); signal(SIGTRAP, on_trap); signal(SIGFPE, on_trap);\n  int k = atoi(argv[1]);\n  int64_t r = 0;\n  switch (k) {\n");
    for (idx, (name, _)) in cases.iter().enumerate() {
        let _ = writeln!(c_main, "    case {idx}: r = {name}(); break;");
    }
    c_main.push_str("    default: return 1;\n  }\n  printf(\"%lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations());\n  return 0;\n}\n");
    let (_dir, exe) = compile_and_link_aot(&module, &c_main, "p111_wave2a2_aot", None);
    for (idx, &&(name, expected)) in cases.iter().enumerate() {
        let out = run_aot_case(&exe, &idx.to_string());
        let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
        let parsed: Vec<i64> = text.split_whitespace().filter_map(|t| t.parse().ok()).collect();
        let got = out.status.success().then(|| parsed.first().copied()).flatten();
        assert_eq!(got, expected, "AOT `{name}` ({text})");
        if expected.is_some() {
            assert_eq!(parsed.get(1).copied(), Some(0), "AOT `{name}` leaked runtime allocations");
        }
    }
}

#[test]
fn wasm_closes_wave2a2_findings_without_leaks() {
    if !node_available() {
        eprintln!("skipping WASM execution: node is unavailable");
        return;
    }
    let _guard = lock_and_reset();
    let module = check_sal(WAVE2);
    let artifact = compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM compile: {e}"));
    for &(name, expected) in WAVE2_CASES {
        let got = run_wasm_with_runtime(&artifact.bytes, name, &[]).ok();
        assert_eq!(got, expected, "WASM `{name}`");
        if expected.is_some() {
            assert_eq!(sal_rt_live_allocations(), 0, "WASM `{name}` leaked runtime allocations");
        }
    }
}
