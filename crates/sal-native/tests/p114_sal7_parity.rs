//! SAL 1.1.4 `SAL-7` cross-backend parity: real SAL source storing multi-word elements
//! (`Int128` / `UInt128`, records, choices, `Option`, fixed arrays) in `List`, `Map`, `Set`,
//! `Queue` and `Pool`, checked by `sal check`, lowered through `SAL-MIR`, and executed on the
//! Cranelift JIT, the Cranelift AOT object and LLVM `-O3` / `-Oz`. Every case returns the same
//! hand-verified value (the arithmetic is spelled out next to each case, and the `sal-burnin`
//! interpreter agrees except where [`CASES`] notes otherwise) and, read in the caller's frame,
//! leaves no live allocation: the pool a case never drops is released at scope exit (P1-13).
//! WebAssembly 1.0 builds do not link the heap runtime, so every case fails closed there with
//! the same diagnostic as a single-word `List<Int>`.

mod common;

use common::{TempDir, compile_and_link_aot, lock_and_reset};
use sal_core::ast::Module;
use sal_core::{check_module_native, parse_module};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::find_clang;
use sal_native::runtime::{reset_runtime_state, sal_rt_live_allocations};
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object, compile_module_wasm};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

const DECLS: &str = "record Node\n  a: UInt64\n  b: Int32\nend\n\
record Pt\n  x: Int\n  y: Int32\nend\n\
record Holder\n  xs: List<Int>\n  n: Int\nend\n\
choice Job\n  Idle\n  Work(id: Int, items: List<Int>)\n  Wide(v: UInt128)\nend\n\
function big() returns UInt128\n  let k: UInt128 = 1048576\n  return k * k * k * k * k + 5\nend\n\
function negBig() returns Int128\n  let k: Int128 = 1048576\n  return 0 - (k * k * k * k * k + 5)\nend\n";

/// `List<Node>`: 1 + (770 - 5) + (200 + 3) + (300 + 4) = 1273.
const LIST_RECORD: &str = "function listRecord() returns Int effects [alloc]\n\
  let xs: List<Node> = listNew()\n  for i in 0..4\n    listPush(xs, Node(a: (i * 10) as UInt64, b: (i + 1) as Int32))\n  end\n\
  listSet(xs, 1, Node(a: 77, b: -5))\n  var total = 0\n  let len = listLength(xs)\n  for i in 0..len\n    let n = listGet(xs, i)\n\
    total = total + (n.a as Int) * 10 + (n.b as Int)\n  end\n  listDrop(xs)\n  return total\nend\n";

/// `List<UInt128>`: `a = 2^100 + 6`, `b = 3 * (2^100 + 5)`; `b / a = 2`, `a % 1000 = 382`,
/// `b % 1000 = 143` (a one-word slot would keep only the low words 6 and 15).
const LIST_U128: &str = "function listU128() returns Int effects [alloc]\n\
  let xs: List<UInt128> = listNew()\n  let k = big()\n  listPush(xs, k)\n  listPush(xs, k * 3)\n  listSet(xs, 0, k + 1)\n\
  let a = listGet(xs, 0)\n  let b = listGet(xs, 1)\n\
  let r = ((b / a) as Int) * 1000000 + ((a % 1000) as Int) * 1000 + ((b % 1000) as Int)\n  listDrop(xs)\n  return r\nend\n";

/// `List<Int128>`: `-(2^100 + 5) % 1000 = -381` (truncating), `2x / x = 2`: -381000 + 2.
const LIST_I128: &str = "function listI128() returns Int effects [alloc]\n\
  let xs: List<Int128> = listNew()\n  let x = negBig()\n  listPush(xs, x)\n  listPush(xs, 42)\n  listSet(xs, 1, x * 2)\n\
  let a = listGet(xs, 0)\n  let b = listGet(xs, 1)\n  let r = ((a % 1000) as Int) * 1000 + ((b / a) as Int)\n  listDrop(xs)\n  return r\nend\n";

/// `List<Array<Int, 4>>`: 12 * 100 + 5 * 10 + 2 = 1252.
const LIST_ARRAY: &str = "function listArray() returns Int effects [alloc]\n\
  let xs: List<Array<Int, 4>> = listNew()\n  listPush(xs, [1, 2, 3, 4])\n  listPush(xs, [5, 6, 7, 8])\n  listSet(xs, 0, [9, 10, 11, 12])\n\
  let a = listGet(xs, 0)\n  let b = listGet(xs, 1)\n  let r = arrayGet(a, 3) * 100 + arrayGet(b, 0) * 10 + listLength(xs)\n  listDrop(xs)\n  return r\nend\n";

/// `List<Option<Int>>`: digits 5, 9 (`None`), then `59 * 10 - 3` = 587.
const LIST_OPTION: &str = "function listOption() returns Int effects [alloc]\n\
  let xs: List<Option<Int>> = listNew()\n  listPush(xs, Some(5))\n  listPush(xs, None)\n  listPush(xs, Some(-3))\n\
  var total = 0\n  let len = listLength(xs)\n  for i in 0..len\n    let o = listGet(xs, i)\n    match o\n      case Some(v)\n        total = total * 10 + v\n\
      case None\n        total = total * 10 + 9\n    end\n  end\n  listDrop(xs)\n  return total\nend\n";

/// `Map<UInt128, Node>`: 2 entries, value (5, 6) after overwrite, key 7 and value b 9 at index
/// 1, removal flag: 200000 + 50000 + 6000 + 700 + 90 + 1 = 256791.
const MAP_U128: &str = "function mapU128() returns Int effects [alloc]\n\
  let m: Map<UInt128, Node> = mapNew()\n  let k = big()\n  let seven: UInt128 = 7\n  mapSet(m, k, Node(a: 1, b: 2))\n\
  mapSet(m, k + 1, Node(a: 3, b: 4))\n  mapSet(m, k, Node(a: 5, b: 6))\n  let removed = mapRemove(m, k + 1)\n  let has = mapHas(m, k + 1)\n\
  let v = mapGet(m, k)\n  mapSet(m, seven, Node(a: 8, b: 9))\n  let k1 = mapKeyAt(m, 1)\n  let v1 = mapValAt(m, 1)\n  var flag = 0\n\
  if removed and not has\n    flag = 1\n  end\n\
  let r = mapLength(m) * 100000 + (v.a as Int) * 10000 + (v.b as Int) * 1000 + (k1 as Int) * 100 + (v1.b as Int) * 10 + flag\n\
  mapDrop(m)\n  return r\nend\n";

/// `Map<Pt, Node>` (a padded key): 2 entries, value b 60 after overwrite, key (2, 1) at index 1:
/// 20000 + 6000 + 20 + 1 = 26021.
const MAP_RECORD: &str = "function mapRecord() returns Int effects [alloc]\n\
  let m: Map<Pt, Node> = mapNew()\n  mapSet(m, Pt(x: 1, y: 2), Node(a: 10, b: 20))\n  mapSet(m, Pt(x: 2, y: 1), Node(a: 30, b: 40))\n\
  mapSet(m, Pt(x: 1, y: 2), Node(a: 50, b: 60))\n  let v = mapGet(m, Pt(x: 1, y: 2))\n  let k = mapKeyAt(m, 1)\n\
  let r = mapLength(m) * 10000 + (v.b as Int) * 100 + k.x * 10 + (k.y as Int)\n  mapDrop(m)\n  return r\nend\n";

/// `Set<UInt128>`: `{2^100 + 5, 5}` share a low word but stay distinct; 2000 + 50 + 1 = 2051.
const SET_U128: &str = "function setU128() returns Int effects [alloc]\n\
  let s: Set<UInt128> = setNew()\n  let k = big()\n  let five: UInt128 = 5\n  setInsert(s, k)\n  setInsert(s, k)\n  setInsert(s, k + 1)\n\
  setInsert(s, five)\n  let removed = setRemove(s, k + 1)\n  let has = setContains(s, k)\n  let g = setGetAt(s, 1)\n  var flag = 0\n\
  if removed and has and not setContains(s, k + 1)\n    flag = 1\n  end\n\
  let r = setLength(s) * 1000 + (g as Int) * 10 + flag\n  setDrop(s)\n  return r\nend\n";

/// `Set<Pt>`: `{(1, 2), (-1, 2)}`, element 1 is (-1, 2): 2000 + 100 - 10 + 2 = 2092.
const SET_RECORD: &str = "function setRecord() returns Int effects [alloc]\n\
  let s: Set<Pt> = setNew()\n  setInsert(s, Pt(x: 1, y: 2))\n  setInsert(s, Pt(x: 1, y: 2))\n  setInsert(s, Pt(x: 1, y: 3))\n\
  setInsert(s, Pt(x: -1, y: 2))\n  let removed = setRemove(s, Pt(x: 1, y: 3))\n  let g = setGetAt(s, 1)\n  var flag = 0\n\
  if removed and setContains(s, Pt(x: 1, y: 2))\n    flag = 1\n  end\n\
  let r = setLength(s) * 1000 + flag * 100 + g.x * 10 + (g.y as Int)\n  setDrop(s)\n  return r\nend\n";

/// `Queue<Job>`: the stored `Work` child is a `CoW` alias, so pushing 6 to `items` afterwards
/// leaves it at [4, 5]; peek (id 3, len 2) = 320000, pop (5, `items` len 3) = 5300, the `Wide`
/// payload survives = 10, one `Idle` left = 1: 325311.
const QUEUE_CHOICE: &str = "function queueChoice() returns Int effects [alloc]\n\
  let q: Queue<Job> = queueNew()\n  let items: List<Int> = listNew()\n  listPush(items, 4)\n  listPush(items, 5)\n\
  queuePush(q, Work(id: 3, items: items))\n  queuePush(q, Wide(v: big()))\n  queuePush(q, Idle)\n  listPush(items, 6)\n  var r = 0\n\
  let p = queuePeek(q)\n  match p\n    case Work(id, xs)\n      r = id * 100000 + listLength(xs) * 10000\n      listDrop(xs)\n\
    case Wide(v)\n      r = -1\n    case Idle\n      r = -2\n  end\n\
  let j = queuePop(q)\n  match j\n    case Work(id, xs)\n      r = r + listGet(xs, 1) * 1000 + listLength(items) * 100\n      listDrop(xs)\n\
    case Wide(v)\n      r = -3\n    case Idle\n      r = -4\n  end\n\
  let w = queuePop(q)\n  match w\n    case Wide(v)\n      if v == big()\n        r = r + 10\n      end\n\
    case Work(id, xs)\n      r = -5\n      listDrop(xs)\n    case Idle\n      r = -6\n  end\n\
  r = r + queueLength(q)\n  queueDrop(q)\n  listDrop(items)\n  return r\nend\n";

/// `Pool<Node>` (bounded to 2): `c` reuses `a`'s freed slot under a new generation, so `a` is
/// dead and `c` live: 100000 + 20000 + 6000 + 400 + 70 + 2 = 126472.
const POOL_RECORD: &str = "function poolRecord() returns Int effects [alloc]\n\
  let p: Pool<Node> = poolNewBounded(2)\n  let a = poolAlloc(p, Node(a: 1, b: 2))\n  let b = poolAlloc(p, Node(a: 3, b: 4))\n\
  let ok = poolSet(p, a, Node(a: 5, b: 6))\n  let va = poolGet(p, a)\n  let freed = poolFree(p, a)\n  let c = poolAlloc(p, Node(a: 7, b: 8))\n\
  var flag = 0\n  if ok and freed and not poolIsLive(p, a) and poolIsLive(p, c)\n    flag = 1\n  end\n\
  let vb = poolGet(p, b)\n  let vc = poolGet(p, c)\n\
  return flag * 100000 + poolLength(p) * 10000 + (va.b as Int) * 1000 + (vb.b as Int) * 100 + (vc.a as Int) * 10 + poolCapacity(p)\nend\n";

/// `List<Holder>`: both elements share `inner`; `listSet` on the clone splits it and overwrites
/// element 0 with `other`, leaving `hs` intact: 10000 + 300 + 200 + 1 = 10501, and every buffer
/// is freed by the drops.
const LIST_HOLDER: &str = "function listHolder() returns Int effects [alloc]\n\
  let inner: List<Int> = listNew()\n  listPush(inner, 1)\n  let hs: List<Holder> = listNew()\n\
  listPush(hs, Holder(xs: inner, n: 10))\n  listPush(hs, Holder(xs: inner, n: 20))\n  let copy = listClone(hs)\n\
  let other: List<Int> = listNew()\n  listPush(other, 7)\n  listPush(other, 8)\n  listSet(copy, 0, Holder(xs: other, n: 30))\n\
  let a = listGet(hs, 0)\n  let b = listGet(copy, 0)\n  let r = a.n * 1000 + b.n * 10 + listLength(b.xs) * 100 + listLength(a.xs)\n\
  listDrop(a.xs)\n  listDrop(b.xs)\n  listDrop(copy)\n  listDrop(hs)\n  listDrop(other)\n  listDrop(inner)\n  return r\nend\n";

/// `rc(inner)` through the child-slot contract: two stored copies retain it (R1) = 3; a buffer
/// clone does not (R6), the `CoW` split retains both children and the overwrite then releases
/// one (R7, R2) = 4; a borrowed read takes an alias (R5) = 5: 345, then every buffer is freed.
const HOLDER_RC: &str = "function holderRc() returns Int effects [alloc]\n\
  let inner: List<Int> = listNew()\n  let other: List<Int> = listNew()\n  let hs: List<Holder> = listNew()\n\
  listPush(hs, Holder(xs: inner, n: 1))\n  listPush(hs, Holder(xs: inner, n: 2))\n  let r1 = listRefCount(inner)\n  let copy = listClone(hs)\n\
  listSet(copy, 0, Holder(xs: other, n: 3))\n  let r2 = listRefCount(inner)\n  let a = listGet(hs, 0)\n  let r = r1 * 100 + r2 * 10 + listRefCount(inner)\n\
  listDrop(a.xs)\n  listDrop(copy)\n  listDrop(hs)\n  listDrop(other)\n  listDrop(inner)\n  return r\nend\n";

/// `(function, source, expected result, live allocations left in the caller's frame)`.
///
/// The `sal-burnin` reference interpreter returns the same value for every case except
/// `queueChoice` and `holderRc`: it models container children as plain values, so it has no
/// buffer refcounts and treats the peeked child's `R5` alias drop as freeing the stored child.
const CASES: &[(&str, &str, i64, i64)] = &[
    ("listRecord", LIST_RECORD, 1273, 0), ("listU128", LIST_U128, 2_382_143, 0), ("listI128", LIST_I128, -380_998, 0),
    ("listArray", LIST_ARRAY, 1252, 0), ("listOption", LIST_OPTION, 587, 0), ("mapU128", MAP_U128, 256_791, 0),
    ("mapRecord", MAP_RECORD, 26021, 0), ("setU128", SET_U128, 2051, 0), ("setRecord", SET_RECORD, 2092, 0),
    ("queueChoice", QUEUE_CHOICE, 325_311, 0), ("poolRecord", POOL_RECORD, 126_472, 0), ("listHolder", LIST_HOLDER, 10501, 0),
    ("holderRc", HOLDER_RC, 345, 0),
];

/// `sal check` (native rules) of the declarations plus `bodies`.
fn checked(bodies: &[&str]) -> Module {
    let src = format!("{DECLS}{}", bodies.concat());
    let module = parse_module(&src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module_native(&module).unwrap_or_else(|e| panic!("sal check: {e:?}\n{src}"));
    module
}

fn module() -> Module {
    checked(&CASES.iter().map(|c| c.1).collect::<Vec<_>>())
}

#[test]
fn jit_runs_every_case_and_frees_every_buffer() {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&module()).unwrap_or_else(|e| panic!("JIT: {e}"));
    for (name, _, want, live) in CASES {
        reset_runtime_state();
        let got = compiled.call_i64(name, &[]).unwrap_or_else(|e| panic!("JIT {name}: {e}"));
        assert_eq!((got, sal_rt_live_allocations()), (*want, *live), "JIT {name}: (result, live allocations)");
    }
}

/// C driver: `argv[1]` picks a case; prints its result and the live allocations after it.
fn harness() -> String {
    let mut out = String::from("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\nextern int64_t sal_rt_live_allocations(void);\n");
    let mut body = String::new();
    for (idx, (name, ..)) in CASES.iter().enumerate() {
        let _ = writeln!(out, "extern int64_t {name}(void);");
        let _ = writeln!(body, "    case {idx}: r = {name}(); break;");
    }
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         \x20 printf(\"%lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations());\n  return 0;\n}}\n"
    );
    out
}

/// Run every case of `exe` and pin `(result, live allocations)`.
fn check_exe(label: &str, exe: &Path) {
    for (idx, (name, _, want, live)) in CASES.iter().enumerate() {
        let out = Command::new(exe).arg(idx.to_string()).output().unwrap_or_else(|e| panic!("run {label} {name}: {e}"));
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{label} {name} trapped ({:?}): {text}", out.status);
        assert_eq!(text.trim(), format!("{want} {live}"), "{label} {name}: (result, live allocations)");
    }
}

#[test]
fn aot_and_llvm_o3_oz_match_the_expected_values() {
    let module = module();
    let art = compile_module_object(&module).unwrap_or_else(|e| panic!("AOT object: {e}"));
    let has = |name: &str| art.object_bytes.windows(name.len() + 1).any(|w| w[..name.len()] == *name.as_bytes() && w[name.len()] == 0);
    for sym in ["sal_rt_list_push_words", "sal_rt_map_key_at_words", "sal_rt_set_get_at_words", "sal_rt_queue_pop_words", "sal_rt_pool_new_bounded_words", "sal_rt_words_drop"] {
        assert!(has(sym), "the AOT object must import `{sym}`");
    }
    if find_clang().is_none() {
        eprintln!("skipping native execution: no clang found");
        return;
    }
    let dir = TempDir::new("p114_sal7_parity");
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).unwrap_or_else(|e| panic!("libsal_rt.a: {e}"));
    let c_main = harness();
    let (_aot_dir, aot_exe) = compile_and_link_aot(&module, &c_main, "p114_sal7_aot", Some((archive.as_path(), flags.as_slice())));
    check_exe("AOT", &aot_exe);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).unwrap_or_else(|e| panic!("LLVM {opt:?}: {e}"));
        assert!(art.ir.contains("@\"sal_rt_list_get_words\"(") && art.ir.contains("@\"sal_rt_queue_peek_words\"("), "LLVM {opt:?}: words reads");
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        std::fs::write(&obj, &art.object_bytes).unwrap_or_else(|e| panic!("write object: {e}"));
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, &c_main, &exe).unwrap_or_else(|e| panic!("link {opt:?}: {e}"));
        check_exe(&format!("LLVM {opt:?}"), &exe);
    }
}

/// The WASM build error of `src` (empty if it compiles).
fn wasm_error(src: &str) -> String {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module_native(&module).unwrap_or_else(|e| panic!("sal check: {e:?}\n{src}"));
    compile_module_wasm(&module).map(|_| ()).err().map(|e| e.to_string()).unwrap_or_default()
}

/// WebAssembly 1.0 does not link the heap runtime: every multi-word case fails closed with the
/// diagnostic a single-word `List<Int>` gets from the same declarations (the heap-runtime denial,
/// or the record-layout error once a record holds a `List`), never a panic or a slot message.
#[test]
fn wasm_fails_closed_like_single_word_containers() {
    let single = "function listInt() returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  listPush(xs, 4)\n  return listGet(xs, 0)\nend\n";
    let plain = DECLS.split("record Holder").next().unwrap_or(DECLS);
    let negs = DECLS.split_once("function big()").map_or("", |(_, rest)| rest);
    let plain = format!("{plain}function big(){negs}");
    assert!(wasm_error(&format!("{plain}{single}")).contains("heap runtime"), "single-word List<Int>");
    for (name, body, ..) in CASES {
        let decls = if body.contains("Holder") || body.contains("Job") { DECLS.to_string() } else { plain.clone() };
        let (base, err) = (wasm_error(&format!("{decls}{single}")), wasm_error(&format!("{decls}{body}")));
        assert!(!err.is_empty() && !err.contains("word"), "WASM {name}: {err}");
        if base.contains("heap runtime") {
            assert!(err.contains("heap runtime"), "WASM {name}: {err}");
        } else {
            assert_eq!(err, base, "WASM {name}: the same layout diagnostic as single-word code");
        }
    }
}
