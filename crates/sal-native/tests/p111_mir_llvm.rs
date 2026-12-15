//! Phase 1.1.1 through `SAL-MIR` and the LLVM IR backend (`clang -O3` and `clang -Oz`): `for`
//! ranges with `break` / `continue`, `if` / `match` expressions (diverging arms, lazy `&&` /
//! `||`), bitwise ops with checked shifts and rotates, fixed-size arrays, disjoint field `edit`,
//! namespaces with `--entry`, and `assert` / `assertEq`. Every case runs natively and is pinned
//! to an exact value or a trap; MIR is verified before and after optimization.

use sal_native::llvm::{emit_mir_llvm_ir, find_clang};
use sal_mir::mir::{
    MirDecFrame, MirError, MirExpr, MirExprKind, MirFunction, MirModule, MirPlace, MirStmt, MirType,
    demangle_symbol, fold_constants, lower_module_to_mir, mangle_symbol, optimize_mir, verify_mir,
};
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};
use sal_core::ast::{BinOp, Module};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

mod common;

use common::{TempDir, check_sal};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Exp {
    V(i64),
    Trap,
}

type Case = (&'static str, &'static [i64], Exp);

fn harness(cases: &[Case]) -> String {
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (idx, (name, args, _)) in cases.iter().enumerate() {
        decls.insert(*name, vec!["int64_t"; args.len()].join(", "));
        let call: Vec<String> = args.iter().map(|a| if *a == i64::MIN { "INT64_MIN".to_string() } else { format!("{a}LL") }).collect();
        let _ = writeln!(body, "    case {idx}: r = {name}({}); break;", call.join(", "));
    }
    let mut out = String::from(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         static void on_trap(int sig) { _Exit(128 + sig); }\n",
    );
    for (name, params) in decls {
        let params = if params.is_empty() { "void".to_string() } else { params };
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  signal(SIGILL, on_trap); signal(SIGABRT, on_trap);\n\
         \x20 signal(SIGFPE, on_trap);\n#ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
         \x20 int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         \x20 printf(\"%lld\\n\", (long long)r);\n  return 0;\n}}\n"
    );
    out
}

fn outcome(exe: &Path, idx: usize) -> Exp {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Exp::V(text.trim().parse().unwrap_or_else(|_| panic!("bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => Exp::Trap,
        other => panic!("{} case {idx} crashed ({other:?}): {}", exe.display(), String::from_utf8_lossy(&out.stderr)),
    }
}

/// Build `module` with LLVM `-O3` and `-Oz` (tree-shaken to `entries`) and check every case.
fn run_llvm(label: &str, module: &Module, entries: Option<Vec<String>>, cases: &[Case]) {
    run_llvm_rt(label, module, entries, cases, false);
}

/// [`run_llvm`], optionally linking `libsal_rt.a` (`Decimal`, `Bytes`, allocation counters).
fn run_llvm_rt(label: &str, module: &Module, entries: Option<Vec<String>>, cases: &[Case], rt: bool) {
    let mut mir = lower_module_to_mir(module, None).unwrap_or_else(|e| panic!("{label}: lower: {e}"));
    verify_mir(&mir).unwrap_or_else(|e| panic!("{label}: verify: {e}"));
    optimize_mir(&mut mir).unwrap_or_else(|e| panic!("{label}: optimize: {e}"));
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let c_main = harness(cases);
    let archive = dir.path().join("libsal_rt.a");
    let flags = if rt { build_runtime_staticlib(&archive).expect("build libsal_rt.a") } else { Vec::new() };
    let libs: Vec<&Path> = if rt { vec![archive.as_path()] } else { Vec::new() };
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: entries.clone(), ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &libs, &flags, &c_main, &exe).unwrap_or_else(|e| panic!("link {label}/{opt:?}: {e}\n{}", art.ir));
        for (idx, (name, args, exp)) in cases.iter().enumerate() {
            assert_eq!(outcome(&exe, idx), *exp, "{label}: {opt:?} {name}{args:?}");
        }
    }
}

const LOOP_SAL: &str = "\
function sumEven(n: Int) returns Int\n  var total = 0\n  for i in 0..n\n    if i % 2 == 1\n      continue\n    end\n\
    if i >= 10\n      break\n    end\n    total = total + i\n  end\n  return total\nend\n\
function contI32(a: Int, b: Int) returns Int\n  var n = 0\n  for i in (a as Int32)..(b as Int32)\n    n = n + 1\n    continue\n  end\n  return n\nend\n\
function lastU8(lo: Int) returns Int\n  let top: UInt8 = 255\n  var last: UInt8 = 0\n  var n = 0\n  for i in (lo as UInt8)..top\n\
    last = i\n    n = n + 1\n    if i > 100\n      continue\n    end\n  end\n  return (last as Int) * 1000 + n\nend\n\
function nested(k: Int) returns Int\n  for i in 0..10\n    for j in 0..10\n      if i * j == k\n        return i * 100 + j\n      end\n    end\n  end\n  return -1\nend\n\
function whileCont(m: Int) returns Int\n  var n = 0\n  while true\n    n = n + 1\n    if n < m\n      continue\n    end\n    break\n  end\n  return n\nend\n";

const LOOP_CASES: &[Case] = &[
    ("sumEven", &[100], Exp::V(20)), ("sumEven", &[5], Exp::V(6)), ("sumEven", &[0], Exp::V(0)),
    ("contI32", &[0, 5], Exp::V(5)), ("contI32", &[5, 5], Exp::V(0)), ("contI32", &[9, 2], Exp::V(0)), ("contI32", &[-3, 2], Exp::V(5)),
    ("lastU8", &[250], Exp::V(254_005)), ("lastU8", &[0], Exp::V(254_255)), ("lastU8", &[255], Exp::V(0)), ("lastU8", &[256], Exp::Trap),
    ("nested", &[12], Exp::V(206)), ("nested", &[97], Exp::V(-1)), ("whileCont", &[5], Exp::V(5)),
];

const EXPR_SAL: &str = "\
choice Light\n  Red\n  Amber\n  Green(seconds: Int)\nend\n\
function sign(x: Int) returns Int\n  return if x > 0\n    1\n  else if x < 0\n    -1\n  else\n    0\n  end\nend\n\
function wait(k: Int, s: Int) returns Int\n  let light = if k == 0\n    Red\n  else if k == 1\n    Amber\n  else\n    Green(seconds: s)\n  end\n\
  let base = match light\n    case Red\n      30\n    case Amber\n      5\n    case Green(seconds)\n      let doubled = seconds * 2\n      doubled + 1\n  end\n  return base\nend\n\
function u8pick(c: Int) returns Int\n  let x: UInt8 = if c > 0\n    200\n  else\n    1\n  end\n  return x as Int\nend\n\
function early(x: Int) returns Int\n  let y = if x > 0\n    x\n  else\n    return 100\n  end\n  return y + 1\nend\n\
function loopExpr(n: Int) returns Int\n  var total = 0\n  for i in 0..n\n    total = total + if i == 3\n      continue\n    else if i > 5\n      break\n    else\n      i\n    end\n  end\n  return total\nend\n\
function allDiverge(x: Int) returns Int\n  let y = 5 + match x > 0\n    case true\n      return 1\n    case false\n      return 2\n  end\n  return y\nend\n\
function lazyAnd(a: Int, b: Int) returns Int\n  if a != 0 and (if b >= 0\n    10 / b\n  else\n    0\n  end) == 5\n    return 1\n  end\n  return 0\nend\n\
function lazyOr(a: Int, b: Int) returns Int\n  if a == 0 or (if b >= 0\n    10 / b\n  else\n    0\n  end) == 5\n    return 1\n  end\n  return 0\nend\n\
function lazyPlain(a: Int, b: Int) returns Int\n  if a != 0 and 10 / b == 5\n    return 1\n  end\n  return 0\nend\n\
function order(a: Int) returns Int\n  var x = a\n  let y = x * 10 + if a > 0\n    x = 7\n    x\n  else\n    0\n  end\n  return y * 100 + x\nend\n";

const EXPR_CASES: &[Case] = &[
    ("sign", &[9], Exp::V(1)), ("sign", &[-4], Exp::V(-1)), ("sign", &[0], Exp::V(0)),
    ("wait", &[2, 20], Exp::V(41)), ("wait", &[1, 0], Exp::V(5)), ("wait", &[0, 0], Exp::V(30)),
    ("u8pick", &[1], Exp::V(200)), ("u8pick", &[0], Exp::V(1)), ("early", &[5], Exp::V(6)), ("early", &[-5], Exp::V(100)),
    ("loopExpr", &[10], Exp::V(12)), ("allDiverge", &[3], Exp::V(1)), ("allDiverge", &[-3], Exp::V(2)),
    ("lazyAnd", &[0, 0], Exp::V(0)), ("lazyAnd", &[1, 2], Exp::V(1)), ("lazyAnd", &[1, 0], Exp::Trap),
    ("lazyOr", &[0, 0], Exp::V(1)), ("lazyOr", &[1, 2], Exp::V(1)), ("lazyOr", &[1, 0], Exp::Trap),
    ("lazyPlain", &[0, 0], Exp::V(0)), ("lazyPlain", &[1, 0], Exp::Trap), ("order", &[3], Exp::V(3707)), ("order", &[-1], Exp::V(-1001)),
];

const BIT_SAL: &str = "\
function band(a: Int, b: Int) returns Int do return a & b end\n\
function bor(a: Int, b: Int) returns Int do return a | b end\n\
function bxor(a: Int, b: Int) returns Int do return a ^ b end\n\
function bnot(a: Int) returns Int do return ~a end\n\
function bnotU8(a: Int) returns Int do return (~(a as UInt8)) as Int end\n\
function shlI(a: Int, n: Int) returns Int do return a << n end\n\
function shrI(a: Int, n: Int) returns Int do return a >> n end\n\
function shrI8(a: Int, n: Int) returns Int do return ((a as Int8) >> (n as Int8)) as Int end\n\
function shrU8(a: Int, n: Int) returns Int do return ((a as UInt8) >> (n as UInt8)) as Int end\n\
function shrU32(a: Int, n: Int) returns Int do return ((a as UInt32) >> (n as UInt32)) as Int end\n\
function shlU8c(a: Int, n: Int) returns Int do return ((a as UInt8) << (n as UInt32)) as Int end\n\
function shlIc(a: Int, n: Int) returns Int do return a << (n as UInt32) end\n\
function rotl8(a: Int, n: Int) returns Int do return rotateLeft(a as UInt8, n as UInt8) as Int end\n\
function rotr16(a: Int, n: Int) returns Int do return rotateRight(a as UInt16, n as UInt32) as Int end\n\
function rotlI8(a: Int, n: Int) returns Int do return rotateLeft(a as Int8, n as Int8) as Int end\n\
function rotrI(a: Int, n: Int) returns Int do return rotateRight(a, n) end\n\
function constBits() returns Int\n  let x = (240 & 60) + (1 << 10) + ~0 + rotateLeft(1, 3)\n  return x\nend\n";

const BIT_CASES: &[Case] = &[
    ("band", &[12, 10], Exp::V(8)), ("bor", &[12, 10], Exp::V(14)), ("bxor", &[12, 10], Exp::V(6)), ("bxor", &[-1, 5], Exp::V(-6)),
    ("bnot", &[0], Exp::V(-1)), ("bnot", &[i64::MIN], Exp::V(i64::MAX)), ("bnotU8", &[5], Exp::V(250)),
    ("shlI", &[1, 63], Exp::V(i64::MIN)), ("shlI", &[3, 0], Exp::V(3)), ("shlI", &[1, 64], Exp::Trap), ("shlI", &[1, -1], Exp::Trap),
    ("shrI", &[-16, 2], Exp::V(-4)), ("shrI", &[i64::MIN, 63], Exp::V(-1)), ("shrI", &[1, 64], Exp::Trap),
    ("shrI8", &[-128, 4], Exp::V(-8)), ("shrI8", &[1, 8], Exp::Trap), ("shrI8", &[1, -1], Exp::Trap),
    ("shrU8", &[255, 4], Exp::V(15)), ("shrU8", &[1, 8], Exp::Trap), ("shrU32", &[0xF000_0000, 28], Exp::V(15)),
    ("shlU8c", &[1, 7], Exp::V(128)), ("shlU8c", &[3, 7], Exp::V(128)), ("shlU8c", &[1, 8], Exp::Trap), ("shlU8c", &[1, 4_294_967_295], Exp::Trap),
    ("shlIc", &[3, 4], Exp::V(48)), ("shlIc", &[1, 64], Exp::Trap),
    ("rotl8", &[129, 1], Exp::V(3)), ("rotl8", &[1, 8], Exp::Trap), ("rotr16", &[1, 1], Exp::V(32768)), ("rotr16", &[1, 16], Exp::Trap),
    ("rotlI8", &[-128, 1], Exp::V(1)), ("rotlI8", &[1, -1], Exp::Trap),
    ("rotrI", &[1, 1], Exp::V(i64::MIN)), ("rotrI", &[5, 0], Exp::V(5)), ("rotrI", &[5, -1], Exp::Trap), ("rotrI", &[5, 64], Exp::Trap),
    ("constBits", &[], Exp::V(48 + 1024 - 1 + 8)),
];

const AGG_SAL: &str = "\
record Grid\n  rows: Array<Array<Int, 2>, 2>\n  tag: Int\nend\n\
record Account\n  balance: Int\nend\n\
record Bank\n  low: Account\n  high: Account\nend\n\
record Pair\n  x: Int\n  y: Int\nend\n\
function arrSum(k: Int) returns Int\n  var xs = [10, 20, 30]\n  arraySet(edit xs, 1, 25 + k)\n  var total = 0\n\
  for i in 0..arrayLength(xs)\n    total = total + arrayGet(xs, i)\n  end\n  return total\nend\n\
function arrU8(i: Int, v: Int) returns Int\n  var xs: Array<UInt8, 3> = [1, 2, 3]\n  let j: UInt32 = i as UInt32\n\
  arraySet(edit xs, j, v as UInt8)\n  let k: Int32 = 2\n  return (arrayGet(xs, k) as Int) * 1000 + (arrayGet(xs, 0) as Int)\nend\n\
function arrGetI32(i: Int) returns Int\n  let xs = [1, 2, 3]\n  return arrayGet(xs, i as Int32)\nend\n\
function arrGetI(i: Int) returns Int do return arrayGet([7, 8, 9], i) end\n\
function bump(edit xs: Array<Int, 2>, i: Int32) returns Unit\n  let next = arrayGet(xs, i) + 1\n  arraySet(edit xs, i, next)\nend\n\
function bumpCall(v: Int) returns Int\n  var xs = [5, v]\n  bump(edit xs, 1)\n  return arrayGet(xs, 1) * 10 + arrayGet(xs, 0)\nend\n\
function setCell(edit g: Array<Array<Int, 2>, 2>, i: Int, j: Int, v: Int) returns Unit\n\
  var row = arrayGet(g, i)\n  arraySet(edit row, j, v)\n  arraySet(edit g, i, row)\nend\n\
function gridTest(v: Int, i: Int) returns Int\n  var grid = Grid(rows: [[1, 2], [3, 4]], tag: 9)\n  setCell(edit grid.rows, i, 0, v)\n\
  let r = arrayGet(grid.rows, 1)\n  return arrayGet(r, 0) * 100 + arrayGet(arrayGet(grid.rows, 0), 1) * 10 + grid.tag\nend\n\
function mkArr(a: Int) returns Array<Int, 3> do return [a, a + 1, a + 2] end\n\
function useMk(a: Int) returns Int\n  let xs = mkArr(a)\n  return arrayGet(xs, 2) + arrayLength(mkArr(0))\nend\n\
function move(edit from: Account, edit to: Account, amount: Int) returns Unit\n\
  from.balance = from.balance - amount\n  to.balance = to.balance + amount\nend\n\
function swap(edit a: Int, edit b: Int) returns Unit\n  let t = a\n  a = b\n  b = t\nend\n\
function bankTest(amount: Int) returns Int\n  var bank = Bank(low: Account(balance: 100), high: Account(balance: 7))\n\
  move(edit bank.low, edit bank.high, amount)\n  swap(edit bank.low.balance, edit bank.high.balance)\n\
  return bank.low.balance * 1000 + bank.high.balance\nend\n\
function asserts(a: Int, b: Int) returns Int\n  assert(a >= 0)\n  assertEq(a + 1, b)\n  return a + b\nend\n\
function assertF(a: Int) returns Int\n  let x = (a as Float) / 2.0\n  assertEq(x, 1.5)\n  assertEq(a > 0, true)\n  return 1\nend\n\
function assertAgg(a: Int, b: Int) returns Int\n  assertEq(Pair(x: a, y: 2), Pair(x: 1, y: 2))\n  assertEq([1, b], [1, 2])\n  return 7\nend\n\
function bumpCount(edit c: Int) returns Int\n  c = c + 1\n  return c\nend\n\
function onceTest() returns Int\n  var c = 0\n  assertEq(bumpCount(edit c), 1)\n  return c\nend\n\
function oldLit(x: Int32) returns Int32\n  effects none\n  ensures result == old(1) + x\ndo\n  return x + 1\nend\n\
function oldCall(x: Int) returns Int do return oldLit(x as Int32) as Int end\n";

const AGG_CASES: &[Case] = &[
    ("arrSum", &[0], Exp::V(65)), ("arrU8", &[2, 250], Exp::V(250_001)), ("arrU8", &[0, 9], Exp::V(3009)),
    ("arrU8", &[3, 1], Exp::Trap), ("arrU8", &[-1, 1], Exp::Trap),
    ("arrGetI32", &[2], Exp::V(3)), ("arrGetI32", &[-1], Exp::Trap), ("arrGetI32", &[3], Exp::Trap),
    ("arrGetI", &[0], Exp::V(7)), ("arrGetI", &[-1], Exp::Trap), ("arrGetI", &[3], Exp::Trap),
    ("bumpCall", &[7], Exp::V(85)), ("gridTest", &[7, 1], Exp::V(729)), ("gridTest", &[7, 0], Exp::V(329)), ("gridTest", &[7, 2], Exp::Trap),
    ("useMk", &[4], Exp::V(9)), ("bankTest", &[30], Exp::V(37_070)),
    ("asserts", &[1, 2], Exp::V(3)), ("asserts", &[-1, 0], Exp::Trap), ("asserts", &[1, 3], Exp::Trap),
    ("assertF", &[3], Exp::V(1)), ("assertF", &[4], Exp::Trap),
    ("assertAgg", &[1, 2], Exp::V(7)), ("assertAgg", &[2, 2], Exp::Trap), ("assertAgg", &[1, 3], Exp::Trap),
    ("onceTest", &[], Exp::V(1)), ("oldCall", &[5], Exp::V(6)),
];

const NS_SAL: &str = "\
namespace bank\n  record Acct\n    bal: Int\n  end\n  private function fee(x: Int) returns Int\n    return x / 10\n  end\n\
  function open(x: Int) returns Int\n    let a = Acct(bal: x - fee(x))\n    return a.bal\n  end\n\
  test \"open works\"\n    assertEq(open(100), 90)\n  end\nend\n\
namespace other\n  function open(x: Int) returns Int\n    return x + 1\n  end\nend\n\
function top(x: Int) returns Int\n  return bank::open(x) + other::open(x)\nend\n";

#[test]
fn for_ranges_break_continue_execute_through_llvm() {
    run_llvm("p111_loops", &check_sal(LOOP_SAL), None, LOOP_CASES);
}

#[test]
fn if_match_expressions_and_lazy_logic_execute_through_llvm() {
    run_llvm("p111_exprs", &check_sal(EXPR_SAL), None, EXPR_CASES);
}

#[test]
fn bitwise_shift_rotate_ops_and_count_traps_execute_through_llvm() {
    run_llvm("p111_bits", &check_sal(BIT_SAL), None, BIT_CASES);
}

#[test]
fn arrays_disjoint_edits_and_assertions_execute_through_llvm() {
    run_llvm("p111_aggs", &check_sal(AGG_SAL), None, AGG_CASES);
}

#[test]
fn namespaces_mangle_bijectively_and_entry_accepts_both_spellings() {
    assert_eq!(mangle_symbol("bank::open"), "sal_ns_4bank4open");
    assert_eq!(mangle_symbol("a::bc::d"), "sal_ns_1a2bc1d");
    assert_eq!(mangle_symbol("top"), "top");
    assert_eq!(mangle_symbol("sal_ns_x"), "sal_ns_8sal_ns_x");
    for name in ["bank::open", "a::bc::d", "sal_ns_x", "sal_ns_4bank4open"] {
        assert_eq!(demangle_symbol(&mangle_symbol(name)).as_deref(), Some(name));
    }
    assert_eq!(demangle_symbol("sal_ns_4bank"), None, "a single plain segment is not a mangled form");
    assert_eq!(demangle_symbol("top"), None);
    let module = check_sal(NS_SAL);
    let mir = lower_module_to_mir(&module, Some(&["bank::open"])).expect("qualified entry");
    let names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["bank::fee", "bank::open"], "tests are never lowered; private helpers are reachable");
    let by_mangled = lower_module_to_mir(&module, Some(&["sal_ns_5other4open"])).expect("mangled entry");
    assert_eq!(by_mangled.functions.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["other::open"]);
    assert!(matches!(lower_module_to_mir(&module, Some(&["open"])), Err(MirError::EntryNotFound(_))));
    let shaken = sal_mir::mir::retain_reachable_items(&module, &["sal_ns_4bank4open"]).expect("retain mangled");
    assert_eq!(shaken.items.iter().map(sal_core::Item::name).collect::<Vec<_>>(), ["bank::Acct", "bank::fee", "bank::open"]);
    let ir = emit_mir_llvm_ir(&lower_module_to_mir(&module, None).expect("full"), LlvmOptLevel::O3).expect("emit");
    assert!(ir.contains("define i64 @\"sal_ns_4bank4open\"(") && ir.contains("define i64 @\"top\"("), "{ir}");
    assert!(!ir.contains("::"), "qualified names must never reach native symbols:\n{ir}");
    run_llvm("p111_ns_entry", &module, Some(vec!["bank::open".to_string()]), &[("sal_ns_4bank4open", &[100], Exp::V(90))]);
    run_llvm("p111_ns_full", &module, None, &[("top", &[100], Exp::V(191)), ("sal_ns_5other4open", &[1], Exp::V(2))]);
    if find_clang().is_some() {
        let opts = LlvmBuildOptions { opt: LlvmOptLevel::Oz, entries: Some(vec!["sal_ns_4bank4open".to_string()]), ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &opts).expect("mangled --entry");
        assert_eq!(art.exports, ["sal_ns_4bank4open"], "only the (mangled) `--entry` root is exported");
    }
}

fn int(v: i128) -> MirExpr {
    MirExpr::new(MirType::Int(IntWidth::Int64), MirExprKind::Int(v))
}

fn unit_fn(name: &str, body: Vec<MirStmt>) -> MirModule {
    let f = MirFunction { name: name.to_string(), params: vec![], ret: MirType::Unit, pure: true, body, dec_frame: MirDecFrame::Skip, keep_decimals: vec![], origin: sal_mir::mir::MirFnOrigin::User, linkage: sal_mir::mir::MirLinkage::Export };
    MirModule { functions: vec![f], ..MirModule::default() }
}

#[test]
fn mir_verifies_folds_and_emits_p111_constructs() {
    for src in [LOOP_SAL, EXPR_SAL, BIT_SAL, AGG_SAL, NS_SAL] {
        let mut mir = lower_module_to_mir(&check_sal(src), None).expect("lower");
        verify_mir(&mir).expect("lowered MIR verifies");
        optimize_mir(&mut mir).expect("optimized MIR verifies");
    }
    let bits = lower_module_to_mir(&check_sal(BIT_SAL), None).expect("lower bits");
    match bits.function("constBits").and_then(|f| f.body.first()) {
        Some(MirStmt::Let { value, .. }) => assert_eq!(value.kind, MirExprKind::Int(48 + 1024 - 1 + 8)),
        other => panic!("constBits must fold to a constant, got {other:?}"),
    }
    let shift = |n| MirExpr::new(MirType::Int(IntWidth::Int64), MirExprKind::Binary { op: BinOp::Shl, lhs: Box::new(int(1)), rhs: Box::new(int(n)) });
    let mut body = vec![MirStmt::Expr(shift(64)), MirStmt::Expr(shift(-1)), MirStmt::Expr(shift(62))];
    fold_constants(&mut body);
    assert!(matches!(&body[0], MirStmt::Expr(MirExpr { kind: MirExprKind::Binary { .. }, .. })), "out-of-range shift must keep its trap");
    assert!(matches!(&body[1], MirStmt::Expr(MirExpr { kind: MirExprKind::Binary { .. }, .. })), "negative shift must keep its trap");
    assert_eq!(body[2], MirStmt::Expr(int(1 << 62)));
    let bad_break = unit_fn("stray", vec![MirStmt::Break]);
    assert!(matches!(verify_mir(&bad_break), Err(MirError::Verify { message, .. }) if message.contains("outside of a loop")));
    let i32_ty = MirType::Int(IntWidth::Int32);
    let mixed = MirStmt::ForRange { var: "i".to_string(), ty: i32_ty, start: int(0), end: int(3), body: vec![MirStmt::Continue] };
    assert!(matches!(verify_mir(&unit_fn("mixed", vec![mixed])), Err(MirError::Verify { message, .. }) if message.contains("share one Int")));
    let ok = MirStmt::ForRange { var: "i".to_string(), ty: MirType::Int(IntWidth::Int64), start: int(0), end: int(3), body: vec![MirStmt::Continue] };
    verify_mir(&unit_fn("fine", vec![ok])).expect("continue inside for verifies");
    let ir = emit_mir_llvm_ir(&lower_module_to_mir(&check_sal(LOOP_SAL), None).expect("loops"), LlvmOptLevel::O3).expect("emit loops");
    assert!(ir.contains("forstep") && ir.contains("add nsw i32") && ir.contains("add nuw i8"), "{ir}");
    let ir = emit_mir_llvm_ir(&bits, LlvmOptLevel::O3).expect("emit bits");
    for needle in ["@\"llvm.fshl.i8\"", "@\"llvm.fshr.i16\"", "ashr i8", "lshr i8", "icmp uge i32", "xor i64"] {
        assert!(ir.contains(needle), "missing `{needle}`:\n{ir}");
    }
    let aggs = lower_module_to_mir(&check_sal(AGG_SAL), None).expect("aggs");
    assert_eq!(aggs.records.get("Grid").map(|r| (r.size, r.fields[1].offset)), Some((40, 32)), "arrays are laid out inline");
    let ir = emit_mir_llvm_ir(&aggs, LlvmOptLevel::O3).expect("emit aggs");
    assert!(ir.contains("icmp uge i64") && ir.contains("getelementptr inbounds [16 x i8]"), "{ir}");
}

const FIX_SAL: &str = "\
record Bag\n  items: Array<Int, 2>\nend\n\
choice Shape\n  Dot\n  Circle(r: Int)\n  Rect(w: Int, h: Int)\nend\n\
record Tagged\n  shape: Shape\n  n: Int\nend\n\
function mkBag(d: Int) returns Bag do return Bag(items: [10 / d, 2]) end\n\
function lenOf(d: Int) returns Int do return arrayLength(mkBag(d).items) end\n\
function bumpFirst(edit xs: Array<Int, 2>) returns Int\n  arraySet(edit xs, 0, 99)\n  return 0\nend\n\
function snapGet() returns Int\n  var xs = [5, 6]\n  let v = arrayGet(xs, bumpFirst(edit xs))\n  return v * 1000 + arrayGet(xs, 0)\nend\n\
function sameShape(k: Int, v: Int) returns Int\n  let s = if k == 0\n    Dot\n  else if k == 1\n    Circle(r: v)\n  else\n    Rect(w: v, h: 2)\n  end\n\
\x20 assertEq(s, Rect(w: 3, h: 2))\n  return 1\nend\n\
function sameDot(k: Int) returns Int\n  let s = if k == 0\n    Dot\n  else\n    Circle(r: k)\n  end\n  assertEq(Dot, s)\n  return 1\nend\n\
function sameTagged(k: Int, v: Int) returns Int\n  assertEq(Tagged(shape: Circle(r: v), n: k), Tagged(shape: Circle(r: 7), n: 1))\n  return 2\nend\n\
function rotU8() returns Int\n  let x: UInt8 = rotateLeft(1, 3)\n  let y: UInt8 = rotateLeft(128, 1)\n  return (x as Int) * 1000 + (y as Int)\nend\n";

const FIX_CASES: &[Case] = &[
    ("lenOf", &[1], Exp::V(2)), ("lenOf", &[0], Exp::Trap), ("snapGet", &[], Exp::V(5099)),
    ("sameShape", &[2, 3], Exp::V(1)), ("sameShape", &[2, 4], Exp::Trap), ("sameShape", &[1, 3], Exp::Trap), ("sameShape", &[0, 3], Exp::Trap),
    ("sameDot", &[0], Exp::V(1)), ("sameDot", &[1], Exp::Trap),
    ("sameTagged", &[1, 7], Exp::V(2)), ("sameTagged", &[1, 8], Exp::Trap), ("sameTagged", &[2, 7], Exp::Trap),
    ("rotU8", &[], Exp::V(8001)),
];

/// `Never` operands that `sal-core` rejects today; `SAL-MIR` still lowers them soundly (an
/// unchecked module), so a future checker relaxation cannot reach the backends malformed.
const DIV_SAL: &str = "\
function divIf(c: Int) returns Int\n  if (if c > 0\n    return 1\n  else\n    return 2\n  end)\n    return 3\n  end\n  return 4\nend\n\
function divWhile(c: Int) returns Int\n  while (if c > 0\n    return 1\n  else\n    return 2\n  end)\n    return 3\n  end\n  return 4\nend\n\
function divFor(c: Int) returns Int\n  var t = 0\n  for i in (if c > 0\n    return 1\n  else\n    return 2\n  end)..10\n    t = t + i\n  end\n  return t\nend\n\
function divMatch(c: Int) returns Int\n  match (if c > 0\n    return 1\n  else\n    return 2\n  end)\n    case 0\n      return 3\n    case _\n      return 4\n  end\nend\n\
function divAdd(c: Int) returns Int\n  let z = (if c > 0\n    return 1\n  else\n    return 2\n  end) + (1 as Int8)\n  return z as Int\nend\n";

const DIV_CASES: &[Case] = &[
    ("divIf", &[1], Exp::V(1)), ("divIf", &[0], Exp::V(2)), ("divWhile", &[1], Exp::V(1)), ("divWhile", &[0], Exp::V(2)),
    ("divFor", &[1], Exp::V(1)), ("divFor", &[0], Exp::V(2)), ("divMatch", &[1], Exp::V(1)), ("divMatch", &[0], Exp::V(2)),
    ("divAdd", &[1], Exp::V(1)), ("divAdd", &[0], Exp::V(2)),
];

const RT_FIX_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function mkDecs(n: Int) returns Array<Decimal, 2>\n  let a: Decimal = (n as Decimal) * 1.5 + 1000000000000000000.0\n  let b: Decimal = a + 0.25\n  return [a + b, b]\nend\n\
function scaleDecs(edit xs: Array<Decimal, 2>, k: Int) returns Unit\n  let v = arrayGet(xs, 0) * (k as Decimal)\n  arraySet(edit xs, 0, v)\nend\n\
function decArr(n: Int) returns Int\n  var xs = mkDecs(n)\n  let live = sal_rt_live_allocations()\n  scaleDecs(edit xs, 2)\n\
  return live * 1000 + (((arrayGet(xs, 0) + arrayGet(xs, 1) - 5000000000000000000.0) * 4.0) as Int)\nend\n\
function decArrOuter(n: Int) returns Int\n  let x = decArr(n)\n  return sal_rt_live_allocations() * 1000 + x\nend\n\
function bytesEq(a: Int, b: Int) returns Int\n  effects [alloc]\ndo\n  let x: Bytes = bytesNew()\n  let y: Bytes = bytesNew()\n\
  let _ = bytesPush(x, a as UInt8)\n  let _ = bytesPush(y, b as UInt8)\n  assertEq(x, y)\n  return 1\nend\n";

#[test]
fn redteam_wave2a1_fixes_execute_through_llvm() {
    run_llvm("p111_fixes", &check_sal(FIX_SAL), None, FIX_CASES);
    let unchecked = sal_core::parse_module(DIV_SAL).expect("parse never operands");
    run_llvm("p111_never", &unchecked, None, DIV_CASES);
    let module = check_sal(RT_FIX_SAL);
    let mir = lower_module_to_mir(&module, None).expect("lower decimal arrays");
    let frame = |name: &str| mir.function(name).map(|f| (f.dec_frame, f.keep_decimals.clone()));
    assert_eq!(frame("mkDecs"), Some((MirDecFrame::ReleaseAll, vec![])), "Array<Decimal, N> is inline, not an opaque handle");
    assert_eq!(frame("scaleDecs"), Some((MirDecFrame::ReleaseAll, vec!["xs".to_string()])));
    // Only the two returned (wide, table-backed: small ones are packed words) decimals survive
    // `mkDecs`; every caller frame then releases to zero.
    let cases: &[Case] = &[("decArr", &[2], Exp::V(2063)), ("decArrOuter", &[2], Exp::V(2063)), ("bytesEq", &[3, 3], Exp::V(1)), ("bytesEq", &[3, 4], Exp::Trap)];
    run_llvm_rt("p111_fixes_rt", &module, None, cases, true);
}

#[test]
fn verifier_rejects_induction_writes_empty_arrays_and_extern_symbol_collisions() {
    let i64_ty = MirType::Int(IntWidth::Int64);
    let write_i = MirStmt::Assign { place: MirPlace { local: "i".to_string(), fields: vec![], ty: i64_ty.clone() }, value: int(9) };
    let for_write = MirStmt::ForRange { var: "i".to_string(), ty: i64_ty.clone(), start: int(0), end: int(3), body: vec![write_i] };
    assert!(matches!(verify_mir(&unit_fn("w", vec![for_write])), Err(MirError::Verify { message, .. }) if message.contains("read-only")));
    let empty = MirType::Array(Box::new(i64_ty), 0);
    let bad = MirStmt::Let { name: "a".to_string(), ty: empty.clone(), value: MirExpr::new(empty, MirExprKind::Zero) };
    assert!(matches!(verify_mir(&unit_fn("z", vec![bad])), Err(MirError::Verify { message, .. }) if message.contains("zero-length")));
    let u8_ty = MirType::Int(IntWidth::UInt8);
    let wide = |v| MirExpr::new(u8_ty.clone(), MirExprKind::Int(v));
    let mut body = vec![MirStmt::ForRange { var: "j".to_string(), ty: u8_ty.clone(), start: wide(300), end: wide(0), body: vec![] }];
    fold_constants(&mut body);
    assert_eq!(body.len(), 1, "an out-of-range constant bound must not fold the loop away");
    let clash = "namespace ffi\n  extern function top(x: Int) returns Int effects [ffi]\nend\nfunction top(x: Int) returns Int effects [ffi]\n  return ffi::top(x)\nend\n";
    let err = lower_module_to_mir(&check_sal(clash), None).expect_err("bare extern symbol collides");
    assert!(err.to_string().contains("colliding with function `top`"), "{err}");
    let twins = "namespace a\n  extern function puts(x: Int) returns Int effects [ffi]\nend\nnamespace b\n  extern function puts(x: Int) returns Bool effects [ffi]\nend\n\
function f(x: Int) returns Int effects [ffi]\n  if b::puts(x)\n    return a::puts(x)\n  end\n  return 0\nend\n";
    let err = lower_module_to_mir(&check_sal(twins), None).expect_err("extern symbol twins disagree");
    assert!(err.to_string().contains("different signatures"), "{err}");
}
