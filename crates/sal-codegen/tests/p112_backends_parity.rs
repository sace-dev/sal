//! Phase 1.1.2 Wave 2B: `monomorphize_module` wired through Cranelift JIT / AOT, WebAssembly and
//! the seven source emitters, plus native lowering of `Own<T>`, typed deterministic containers
//! and borrowed `Slice<T>` / `StrSlice` views, with live cross-target parity.

mod common;

use common::{TempDir, check_sal, compile_and_link_aot, lock_and_reset, node_available, run_aot_case, run_hosted_emitted, run_node_wasm};
use sal_codegen::aot::build_runtime_staticlib;
use sal_codegen::jit::compile_module_native;
use sal_codegen::wasm::compile_module_wasm;
use sal_codegen::runtime::sal_rt_live_allocations;
use sal_codegen::{EmitError, EmitTarget, emit_module};
use std::fmt::Write as _;

const OWN: &str = "\
function flag(b: Bool) returns Int\n  if b\n    return 1\n  end\n  return 0\nend\n\
record Node\n  value: Int\n  next: Option<Own<Node>>\nend\n\
record Tree\n  value: Int\n  left: Option<Own<Tree>>\n  right: Option<Own<Tree>>\nend\n\
function build(n: Int) returns Option<Own<Node>> effects [alloc]\n  var head: Option<Own<Node>> = None\n  for i in 0..n\n    head = Some(own(Node(value: i, next: take head)))\n  end\n  return head\nend\n\
function total(xs: Option<Own<Node>>) returns Int\n  return match xs\n    case Some(n)\n      unbox(n).value + total(unbox(n).next)\n    case None\n      0\n  end\nend\n\
function setFirst(xs: Option<Own<Node>>, v: Int) returns Option<Own<Node>> effects [alloc]\n  return match xs\n    case Some(n)\n      let node = unbox(n)\n      Some(own(Node(value: v, next: node.next)))\n    case None\n      None\n  end\nend\n\
function ownChain() returns Int effects [alloc]\n  let a = build(5)\n  let b = a\n  let c = setFirst(b, 100)\n  return total(a) * 1000000 + total(b) * 1000 + total(c)\nend\n\
function leaf(v: Int) returns Option<Own<Tree>> effects [alloc]\n  return Some(own(Tree(value: v, left: None, right: None)))\nend\n\
function tsum(t: Option<Own<Tree>>) returns Int\n  return match t\n    case Some(n)\n      let node = unbox(n)\n      node.value + tsum(node.left) + tsum(node.right)\n    case None\n      0\n  end\nend\n\
function ownTree() returns Int effects [alloc]\n  let t = Some(own(Tree(value: 1, left: leaf(2), right: leaf(3))))\n  var u = t\n  let same = flag(t == u and hash(t) == hash(u))\n  u = Some(own(Tree(value: 9, left: leaf(2), right: None)))\n  let differ = flag(t != u)\n  return tsum(t) * 1000 + tsum(u) * 10 + same + differ\nend\n\
function ownScalar() returns Int effects [alloc]\n  let a = own(41)\n  var b = a\n  b = own(unbox(b) + 1)\n  let nested = own(own(7))\n  return unbox(a) * 10000 + unbox(b) * 10 + unbox(unbox(nested)) - 7\nend\n\
function ownDeep(n: Int) returns Int effects [alloc]\n  let chain = build(n)\n  let copy = chain\n  return match copy\n    case Some(x)\n      unbox(x).value\n    case None\n      -1\n  end\nend\n\
function ownLoop() returns Int effects [alloc]\n  var acc = 0\n  for i in 0..50\n    let tmp = build(3)\n    if i % 7 == 3\n      continue\n    end\n    acc = acc + total(tmp)\n  end\n  return acc\nend\n";

/// `(function, expected)` for `OWN`; every call must leave zero live runtime allocations.
const OWN_CASES: &[(&str, i64)] = &[
    ("ownChain", 10_010_106),
    ("ownTree", 6_112),
    ("ownScalar", 410_420),
    ("ownLoop", 129),
];

const CONTAINERS: &str = "\
function maps() returns Int effects [alloc]\n  let m = mapNew<Int32, Int32>()\n  mapSet(m, 3, 30)\n  mapSet(m, 1, -10)\n  mapSet(m, 2, 20)\n  let removed = mapRemove(m, 1)\n  let again = mapRemove(m, 1)\n  let k0: Int32 = mapKeyAt(m, 0)\n  let v1: Int32 = mapValAt(m, 1)\n  let n = mapLength(m)\n  mapDrop(m)\n  assert(removed and again == false)\n  return (k0 as Int) * 1000 + (v1 as Int) * 10 + n\nend\n\
function sets() returns Int effects [alloc]\n  let s = setNew<UInt8>()\n  setInsert(s, 200)\n  setInsert(s, 7)\n  setInsert(s, 200)\n  let t = setClone(s)\n  let gone = setRemove(t, 200)\n  let g: UInt8 = setGetAt(s, 0)\n  let h: UInt8 = setGetAt(t, 0)\n  let n = setLength(s) * 10 + setLength(t)\n  let has = setContains(s, 7)\n  setDrop(s)\n  setDrop(t)\n  assert(gone and has)\n  return (g as Int) * 10000 + (h as Int) * 100 + n\nend\n\
function queues() returns Int effects [alloc]\n  let q = queueNew<Int16>()\n  queuePush(q, -5)\n  queuePush(q, 9)\n  let p1: Int16 = queuePop(q)\n  let p2: Int16 = queuePeek(q)\n  let n = queueLength(q)\n  queueDrop(q)\n  return (p1 as Int) * 100 + (p2 as Int) * 10 + n\nend\n\
function lists() returns Int effects [alloc]\n  let xs: List<Int32> = listNew()\n  listPush(xs, -7)\n  let ys = listClone(xs)\n  listSet(ys, 0, 8)\n  let x0: Int32 = listGet(xs, 0)\n  let y0: Int32 = listGet(ys, 0)\n  let fs = listNew<Float>()\n  listPush(fs, 2.5)\n  let f: Float = listGet(fs, 0)\n  let bs = listNew<Bool>()\n  listPush(bs, true)\n  let b: Bool = listGet(bs, 0)\n  listDrop(xs)\n  listDrop(ys)\n  listDrop(fs)\n  listDrop(bs)\n  assert(b and f > 2.0)\n  return (x0 as Int) * 100 + (y0 as Int)\nend\n\
function trapQueue() returns Int effects [alloc]\n  let q = queueNew<Int>()\n  return queuePop(q)\nend\n\
function trapKeyAt() returns Int effects [alloc]\n  let m = mapNew<Int, Int>()\n  mapSet(m, 1, 2)\n  return mapKeyAt(m, 1)\nend\n";

/// `(function, expected or None for a trap)` for `CONTAINERS`.
const CONTAINER_CASES: &[(&str, Option<i64>)] = &[
    ("maps", Some(3_202)),
    ("sets", Some(2_000_721)),
    ("queues", Some(-409)),
    ("lists", Some(-692)),
    ("trapQueue", None),
    ("trapKeyAt", None),
];

const VIEWS: &str = "\
function flagV(b: Bool) returns Int\n  if b\n    return 1\n  end\n  return 0\nend\n\
function sumSlice(s: Slice<Int32>) returns Int32\n  var acc: Int32 = 0\n  for i in 0..sliceLength(s)\n    acc = acc + sliceGet(s, i)\n  end\n  return acc\nend\n\
function arraySlices() returns Int\n  let arr: Array<Int32, 5> = [1, 2, 3, 4, 5]\n  let s = asSlice(arr)\n  let t = subSlice(s, 1, 4)\n  let u = subSlice(t, 1, 3)\n  return sliceLength(u) * 1000000 + (sumSlice(s) as Int) * 10000 + (sumSlice(t) as Int) * 100 + (sumSlice(u) as Int)\nend\n\
function viewList(xs: List<Int>) returns Int\n  let s = asSlice(xs)\n  let t = subSlice(s, 1, 3)\n  return sliceGet(t, 1) * 10 + sliceLength(t)\nend\n\
function listSlices() returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  listPush(xs, 5)\n  listPush(xs, 6)\n  listPush(xs, 7)\n  let r = viewList(xs)\n  listDrop(xs)\n  return r\nend\n\
function strViews() returns Int\n  let text = \"hello world\"\n  let other = \"world\"\n  let a = asStrSlice(text)\n  let w = strSubSlice(a, 6, 11)\n  let h = strSubSlice(a, 0, 5)\n  let o = asStrSlice(other)\n  let same = flagV(strSliceEquals(w, o))\n  let diff = flagV(h == w)\n  return strSliceLength(w) * 1000 + strSliceByteAt(w, 0) * 10 + same + diff\nend\n\
function trapSliceGet() returns Int\n  let arr = [1, 2, 3]\n  let s = asSlice(arr)\n  let i = 3\n  return sliceGet(s, i)\nend\n\
function trapSubSlice() returns Int\n  let arr = [1, 2, 3]\n  let s = asSlice(arr)\n  return sliceLength(subSlice(s, 2, 1))\nend\n\
function trapSubSliceEnd() returns Int\n  let arr = [1, 2, 3]\n  let s = asSlice(arr)\n  return sliceLength(subSlice(s, 0, 4))\nend\n\
function trapStrByte() returns Int\n  let text = \"abc\"\n  let a = strSubSlice(asStrSlice(text), 1, 2)\n  return strSliceByteAt(a, 1)\nend\n";

/// `(function, expected or None for a trap)` for `VIEWS`.
const VIEW_CASES: &[(&str, Option<i64>)] = &[
    ("arraySlices", Some(2_150_907)),
    ("listSlices", Some(72)),
    ("strViews", Some(6_191)),
    ("trapSliceGet", None),
    ("trapSubSlice", None),
    ("trapSubSliceEnd", None),
    ("trapStrByte", None),
];

/// Heap-free Phase 1.1.2 program every backend runs through `entry(k)`.
const PORTABLE: &str = "\
record Box<a>\n  v: a\nend\n\
record Pair<a, b>\n  l: a\n  r: b\nend\n\
choice Tree<a>\n  Leaf(v: a)\n  Empty\nend\n\
function wrap<a>(x: a) returns Box<a>\n  return Box(v: x)\nend\n\
function swap<a, b>(p: Pair<a, b>) returns Pair<b, a>\n  return Pair(l: p.r, r: p.l)\nend\n\
function depth<a>(t: Tree<a>) returns Int\n  match t\n    case Leaf(v)\n      return 1\n    case Empty\n      return 0\n  end\nend\n\
function generics() returns Int\n  let w = wrap(41)\n  let s = swap(Pair(l: 3, r: true))\n  let t: Tree<Int32> = Leaf(v: 9)\n  let e: Tree<Bool> = Empty\n  let b = wrap<Int16>(7)\n  return w.v * 1000 + s.r * 100 + depth(t) * 10 + depth(e) + b.v as Int\nend\n\
choice AppError\n  Config(code: Int)\n  Parse(code: Int)\nend\n\
function parse(x: Int) returns Result<Int, AppError>\n  if x < 0\n    return Err(Parse(code: x))\n  end\n  return Ok(x * 2)\nend\n\
function load(x: Int) returns Result<Int, AppError>\n  let v = try withContext(parse(x), Config(code: 7))\n  return Ok(v + 1)\nend\n\
function first(xs: Option<Int>) returns Option<Int>\n  let v = try xs\n  return Some(v + 1)\nend\n\
function code(r: Result<Int, AppError>) returns Int\n  match r\n    case Ok(v)\n      return v\n    case Err(e)\n      match e\n        case Config(code)\n          return 1000 + code\n        case Parse(code)\n          return 2000 + code\n      end\n  end\nend\n\
function options() returns Int\n  let empty: Option<Int> = None\n  let a: Option<Int32> = Some(4)\n  let ok = isSome(a) and isNone(empty) and isOk(parse(1)) and isErr(parse(-1))\n  let r = code(okOr(empty, Parse(code: 4))) + code(okOr(Some(8), Parse(code: 4)))\n  let u = unwrapOr(a, 3) as Int + unwrapOr(parse(-1), 5) + unwrapOr(first(empty), 0)\n  if ok\n    return r + u + code(load(5)) + code(load(-3))\n  end\n  return 0\nend\n\
record P\n  b: Int\n  a: Int\nend\n\
choice Shape\n  Dot\n  Circle(r: Int)\n  Square(s: Int)\nend\n\
record Pack\n  p: P\n  s: Shape\n  o: Option<Int>\n  grid: Array<Int16, 3>\n  flag: Bool\n  small: Int8\n  big: UInt64\n  neg: Int\nend\n\
function bit(c: Bool, k: Int) returns Int\n  if c\n    return k\n  end\n  return 0\nend\n\
function structural() returns Int\n  let n: Option<Int> = None\n  let ok: Result<Int, Int> = Ok(9)\n  let err: Result<Int, Int> = Err(0)\n  let low = bit(P(b: 1, a: 9) == P(a: 9, b: 1), 1) + bit(P(b: 1, a: 2) >= P(b: 1, a: 2), 2) + bit(Dot < Circle(r: 0), 4) + bit(Circle(r: 9) < Square(s: 1), 8)\n  let mid = bit(n < Some(0), 16) + bit(ok < err, 32) + bit(false < true, 64) + bit([1, 2] < [1, 3], 128)\n  return low + mid + bit(P(b: 2, a: 0) > P(b: 1, a: 9), 256) + bit(Circle(r: 3) != Circle(r: 4), 512) + bit(Some(3) == Some(3), 1024)\nend\n\
function half(h: UInt64, hi: Bool) returns Int\n  if hi\n    return (h >> 32) as Int\n  end\n  return (h & 4294967295) as Int\nend\n\
function pack() returns Pack\n  return Pack(p: P(b: 1, a: 9), s: Circle(r: 4), o: Some(-3), grid: [1, -2, 3], flag: true, small: -2, big: 4000000000, neg: -7)\nend\n\
function sumSlice(s: Slice<Int32>) returns Int32\n  var acc: Int32 = 0\n  for i in 0..sliceLength(s)\n    acc = acc + sliceGet(s, i)\n  end\n  return acc\nend\n\
function slices() returns Int\n  let arr: Array<Int32, 5> = [1, 2, 3, 4, 5]\n  let s = asSlice(arr)\n  let t = subSlice(s, 1, 4)\n  let u = subSlice(t, 1, 3)\n  return sliceLength(u) * 1000000 + (sumSlice(s) as Int) * 10000 + (sumSlice(t) as Int) * 100 + (sumSlice(u) as Int)\nend\n\
function sliceAt(i: Int) returns Int\n  let arr = [10, 20, 30]\n  return sliceGet(asSlice(arr), i)\nend\n\
function subLen(lo: Int, hi: Int) returns Int\n  let arr = [1, 2, 3]\n  return sliceLength(subSlice(asSlice(arr), lo, hi))\nend\n\
function entry(k: Int) returns Int\n  if k == 0\n    return generics()\n  end\n  if k == 1\n    return options()\n  end\n  if k == 2\n    return structural()\n  end\n  if k == 3 or k == 4\n    return half(hash(pack()), k == 3)\n  end\n  if k == 5 or k == 6\n    return half(hash(P(b: 1, a: 9)), k == 5)\n  end\n  if k == 7 or k == 8\n    return half(hash(Circle(r: 4)), k == 7)\n  end\n  if k == 9\n    return slices()\n  end\n  if k == 10\n    return sliceAt(2) * 100 + subLen(1, 3) * 10 + subLen(3, 3)\n  end\n  if k == 11\n    return sliceAt(3)\n  end\n  if k == 12\n    return sliceAt(-1)\n  end\n  if k == 13\n    return subLen(2, 1)\n  end\n  if k == 14\n    return subLen(0, 4)\n  end\n  return subLen(-1, 2)\nend\n";

/// `entry(k)` inputs of `PORTABLE`: 0..=10 return values, 11..=15 trap.
const PORTABLE_KS: std::ops::RangeInclusive<i64> = 0..=15;

/// High / low 32-bit halves of the structural hash of `P(b: 1, a: 9)` and `Circle(r: 4)`,
/// recomputed from the runtime mixing primitives (fields in order; variants mix their tag).
fn reference_hash_halves() -> [(i64, i64); 2] {
    use sal_codegen::runtime::{sal_rt_hash_init, sal_rt_hash_mix};
    let split = |h: i64| ((h.cast_unsigned() >> 32).cast_signed(), (h.cast_unsigned() & 0xffff_ffff).cast_signed());
    let init = sal_rt_hash_init();
    [split(sal_rt_hash_mix(sal_rt_hash_mix(init, 1), 9)), split(sal_rt_hash_mix(sal_rt_hash_mix(init, 1), 4))]
}

/// `entry(k)` on the JIT (the reference runtime), checked against the independent expectations.
fn portable_reference() -> Vec<(i64, Option<i64>)> {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(PORTABLE)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    let got: Vec<(i64, Option<i64>)> = PORTABLE_KS.map(|k| (k, compiled.call_i64("entry", &[k]).ok())).collect();
    let [(p_hi, p_lo), (c_hi, c_lo)] = reference_hash_halves();
    let fixed = [(0, 41_317), (1, 3_039), (2, 2_047), (5, p_hi), (6, p_lo), (7, c_hi), (8, c_lo), (9, 2_150_907), (10, 3_020)];
    for (k, want) in fixed {
        assert_eq!(got[usize::try_from(k).unwrap_or(0)].1, Some(want), "JIT entry({k})");
    }
    assert!(got[3].1.is_some() && got[4].1.is_some(), "JIT hash of `Pack`");
    assert!(got.iter().filter(|(k, _)| *k > 10).all(|(_, v)| v.is_none()), "JIT traps: {got:?}");
    got
}

#[test]
fn portable_program_matches_on_jit_aot_and_wasm() {
    let expected = portable_reference();
    let module = check_sal(PORTABLE);
    let runner = "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\nextern int64_t entry(int64_t);\nint main(int argc, char **argv) {\n  printf(\"%lld\\n\", (long long)entry(atoll(argv[1])));\n  return 0;\n}\n";
    let (_dir, exe) = compile_and_link_aot(&module, runner, "p112_portable_aot", None);
    for &(k, want) in &expected {
        let out = run_aot_case(&exe, &k.to_string());
        let got = out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_string());
        assert_eq!(got, want.map(|v| v.to_string()), "AOT entry({k})");
    }
    let artifact = compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM compile: {e}"));
    if !node_available() {
        return;
    }
    let mut script = String::new();
    for &(k, want) in &expected {
        let _ = match want {
            Some(v) => writeln!(script, "if (e.entry({k}n) !== {v}n) throw new Error('entry({k}) = ' + e.entry({k}n));"),
            None => writeln!(script, "mustTrap('entry({k})', () => e.entry({k}n));"),
        };
    }
    run_node_wasm(&artifact.bytes, &script);
}

/// The programs WASM used to reject with "heap runtime" (typed containers, `StrSlice` views and
/// `Slice<T>` views over a `List`) now lower to its linear-memory heap and agree with the JIT.
const WASM_HEAP: &str = "\
function setLen() returns Int effects [alloc]\n  let s = setNew<Int>()\n  setInsert(s, 1)\n  setInsert(s, 1)\n  setInsert(s, 2)\n  return setLength(s)\nend\n\
function viewText(a: StrSlice) returns Int\n  return strSliceLength(a)\nend\n\
function strView() returns Int effects [alloc]\n  let t = \"h\u{e9}llo\"\n  return viewText(asStrSlice(t))\nend\n\
function viewList(xs: List<Int>) returns Int\n  return sliceLength(asSlice(xs))\nend\n\
function listView() returns Int effects [alloc]\n  let xs = listNew<Int>()\n  listPush(xs, 4)\n  listPush(xs, 5)\n  return viewList(xs)\nend\n";

#[test]
fn wasm_lowers_heap_runtime_features_like_the_jit() {
    let module = check_sal(WASM_HEAP);
    let cases = [("setLen", 2), ("strView", 6), ("listView", 2)];
    {
        let _guard = lock_and_reset();
        let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
        for (name, want) in cases {
            assert_eq!(jit.call_i64(name, &[]).ok(), Some(want), "JIT {name}");
            assert_eq!(sal_rt_live_allocations(), 0, "JIT {name} leaked");
        }
    }
    let artifact = compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM compile: {e}"));
    if !node_available() {
        return;
    }
    let mut script = String::new();
    for (name, want) in cases {
        let _ = writeln!(script, "if (e.{name}() !== {want}n) throw new Error('{name}() = ' + e.{name}());");
    }
    run_node_wasm(&artifact.bytes, &script);
}

#[test]
fn jit_own_boxes_are_value_semantic_and_leak_free() {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(OWN)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    for &(name, expected) in OWN_CASES {
        let got = compiled.call_i64(name, &[]);
        assert_eq!(got.ok(), Some(expected), "JIT `{name}`");
        assert_eq!(sal_rt_live_allocations(), 0, "JIT `{name}` leaked");
    }
}

#[test]
fn jit_own_deep_chain_clones_and_drops_iteratively() {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(OWN)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    assert_eq!(compiled.call_i64("ownDeep", &[10_000]).ok(), Some(9_999));
    assert_eq!(sal_rt_live_allocations(), 0, "deep chain leaked");
}

#[test]
fn jit_typed_containers_and_views() {
    let _guard = lock_and_reset();
    let src = format!("{CONTAINERS}{VIEWS}");
    let compiled = compile_module_native(&check_sal(&src)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    // Traps abandon their frame's containers, so the trapping cases run after the leak checks.
    let mut cases: Vec<(&str, Option<i64>)> = CONTAINER_CASES.iter().chain(VIEW_CASES).copied().collect();
    cases.sort_by_key(|(_, expected)| expected.is_none());
    for (name, expected) in cases {
        let got = compiled.call_i64(name, &[]).ok();
        assert_eq!(got, expected, "JIT `{name}`");
        if expected.is_some() {
            assert_eq!(sal_rt_live_allocations(), 0, "JIT `{name}` leaked");
        }
    }
}

/// A C `main` calling `cases[argv[1]]`, printing its result and the live allocation count.
fn c_runner(cases: &[&str]) -> String {
    let mut c = String::from("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <signal.h>\n");
    c.push_str("static void on_trap(int sig) { _Exit(100 + sig); }\nextern int64_t sal_rt_live_allocations(void);\n");
    for name in cases {
        let _ = writeln!(c, "extern int64_t {name}(void);");
    }
    c.push_str("int main(int argc, char **argv) {\n  signal(SIGILL, on_trap); signal(SIGTRAP, on_trap); signal(SIGFPE, on_trap); signal(SIGSEGV, on_trap);\n  int64_t r = 0;\n  switch (atoi(argv[1])) {\n");
    for (idx, name) in cases.iter().enumerate() {
        let _ = writeln!(c, "    case {idx}: r = {name}(); break;");
    }
    c.push_str("    default: return 2;\n  }\n  printf(\"%lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations());\n  return 0;\n}\n");
    c
}

#[test]
fn aot_matches_jit_on_own_containers_and_views() {
    let rt_dir = TempDir::new("p112_rt");
    let archive = rt_dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).unwrap_or_else(|e| panic!("runtime staticlib: {e}"));
    let src = format!("{OWN}{CONTAINERS}{VIEWS}");
    let mut cases: Vec<(&str, Option<i64>)> = OWN_CASES.iter().map(|&(n, v)| (n, Some(v))).collect();
    cases.extend(CONTAINER_CASES.iter().chain(VIEW_CASES).copied());
    let names: Vec<&str> = cases.iter().map(|(n, _)| *n).collect();
    let (_dir, exe) = compile_and_link_aot(&check_sal(&src), &c_runner(&names), "p112_aot", Some((&archive, &flags)));
    for (idx, &(name, expected)) in cases.iter().enumerate() {
        let out = run_aot_case(&exe, &idx.to_string());
        let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
        match expected {
            Some(value) => assert_eq!(text, format!("{value} 0"), "AOT `{name}` ({})", out.status),
            None => assert!(!out.status.success(), "AOT `{name}` should trap, printed `{text}`"),
        }
    }
}

/// UTF-8 `String` equality, ordering, structural hash and byte access (monomorphized into
/// `stringEquals` / `stringLength` / `stringByteAt`) through `entry(k)`; `entry(4)` traps.
const TEXT: &str = "\
function flag(c: Bool, k: Int) returns Int\n  if c\n    return k\n  end\n  return 0\nend\n\
function half(h: UInt64, hi: Bool) returns Int\n  if hi\n    return (h >> 32) as Int\n  end\n  return (h & 4294967295) as Int\nend\n\
function entry(k: Int) returns Int\n  let a = \"abc\"\n  let b = \"abd\"\n  let e = \"\u{e9}\"\n  if k == 0\n    return flag(a == \"abc\", 1) + flag(a != b, 2) + flag(a < b, 4) + flag(\"ab\" < a, 8) + flag(b > a, 16) + flag(e > a, 32) + flag(a <= a, 64)\n  end\n  if k == 1 or k == 2\n    return half(hash(a), k == 1)\n  end\n  if k == 3\n    return stringLength(e) * 1000 + stringByteAt(e, 1)\n  end\n  return stringByteAt(a, 5)\nend\n";

/// `entry(k)` of `TEXT` on the JIT, checked against the runtime hash stream of `"abc"`
/// (its byte length, then each byte).
fn text_reference() -> Vec<(i64, Option<i64>)> {
    use sal_codegen::runtime::{sal_rt_hash_init, sal_rt_hash_mix};
    let h = [97, 98, 99].into_iter().fold(sal_rt_hash_mix(sal_rt_hash_init(), 3), |acc, b: i64| sal_rt_hash_mix(acc, b)).cast_unsigned();
    let want = [(0, Some(127)), (1, Some((h >> 32).cast_signed())), (2, Some((h & 0xffff_ffff).cast_signed())), (3, Some(2_169)), (4, None)];
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(TEXT)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    for (k, expected) in want {
        assert_eq!(compiled.call_i64("entry", &[k]).ok(), expected, "JIT TEXT entry({k})");
    }
    want.to_vec()
}

// @sace-calls run_hosted_emitted
/// `run_hosted_emitted` compared against `expected` (`None` = must trap).
fn assert_emitted(target: EmitTarget, src: &str, expected: &[(i64, Option<i64>)]) {
    let ks: Vec<i64> = expected.iter().map(|(k, _)| *k).collect();
    let Some(got) = run_hosted_emitted(target, &check_sal(src), "entry", false, "p112", &ks) else { return };
    assert_eq!(got.len(), expected.len(), "{target:?} printed {got:?}");
    for (&(k, want), got) in expected.iter().zip(got) {
        assert_eq!(got, want.map(|v| v.to_string()), "{target:?} entry({k})");
    }
}

#[test]
fn portable_program_matches_on_c11() {
    assert_emitted(EmitTarget::C, PORTABLE, &portable_reference());
}

#[test]
fn portable_program_matches_on_rust() {
    assert_emitted(EmitTarget::Rust, PORTABLE, &portable_reference());
}

#[test]
fn portable_program_matches_on_js() {
    assert_emitted(EmitTarget::Js, PORTABLE, &portable_reference());
}

#[test]
fn portable_program_matches_on_swift() {
    assert_emitted(EmitTarget::Swift, PORTABLE, &portable_reference());
}

#[test]
fn portable_program_matches_on_kotlin() {
    assert_emitted(EmitTarget::Kotlin, PORTABLE, &portable_reference());
}

#[test]
fn text_program_matches_on_rust_js_swift_and_kotlin() {
    let expected = text_reference();
    for target in [EmitTarget::Rust, EmitTarget::Js, EmitTarget::Swift, EmitTarget::Kotlin] {
        assert_emitted(target, TEXT, &expected);
    }
}

/// Swift's `Array ==` short-circuits on a shared buffer; SAL arrays compare element-wise, so
/// an array holding NaN is not equal to itself (and `assertEq` on it traps).
#[test]
fn swift_array_equality_is_element_wise_under_nan() {
    let src = "function entry(k: Int) returns Int\n  let z: Float = 0.0\n  let a: Array<Float, 1> = [z / z]\n  var r = 0\n  if a == a\n    r = r + 1\n  end\n  let f: Array<Float32, 1> = [0.5]\n  assertEq([0.5], f)\n  if [0.25] == f\n    r = r + 10\n  end\n  if k == 1\n    assertEq(a, a)\n  end\n  return r + 100\nend\n";
    assert_emitted(EmitTarget::Swift, src, &[(0, Some(100)), (1, None)]);
}

#[test]
fn wgsl_and_st_reject_hash_and_views_and_every_emitter_rejects_heap_features() {
    let module = check_sal(PORTABLE);
    for target in [EmitTarget::Wgsl, EmitTarget::St] {
        assert!(matches!(emit_module(&module, target), Err(EmitError::Unsupported { .. })), "{target:?} accepted PORTABLE");
    }
    let views = check_sal("function f() returns Int\n  let arr = [1, 2, 3]\n  return sliceLength(asSlice(arr))\nend\n");
    let own = check_sal(&format!("{OWN}function g() returns Int effects [alloc]\n  return ownScalar()\nend\n"));
    let containers = check_sal(CONTAINERS);
    for target in [EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Kotlin, EmitTarget::Js, EmitTarget::Wgsl, EmitTarget::St] {
        for (label, module) in [("Own", &own), ("containers", &containers)] {
            match emit_module(module, target) {
                Err(EmitError::Unsupported { construct, .. }) => assert!(construct.contains("heap runtime"), "{target:?} {label}: {construct}"),
                Ok(_) => panic!("{target:?} accepted {label}"),
            }
        }
        let views_ok = emit_module(&views, target).is_ok();
        assert_eq!(views_ok, !matches!(target, EmitTarget::Wgsl | EmitTarget::St), "{target:?} views");
    }
}
