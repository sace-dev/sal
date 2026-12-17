//! JIT <-> WebAssembly differential parity of `List<T>` on the WASM heap (`wasm/heap_list.rs`):
//! push growth past every doubling, bounds-trapping reads, the runtime's no-op out-of-bounds
//! `listSet`, copy-on-write clones (buffer `rc` 1 -> 2 -> 1, the original untouched), `SAL-7`
//! multi-word record elements, `List`-backed `Slice<T>` views, and `liveAllocations` returning
//! to 0 after the drops. Elements that own child handles run through the `SAL-7` `*_words`
//! entrypoints (`tests/wasm_heap_sal7.rs`); slices of them still fail closed.

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, node_available, run_node_wasm};
use sal_native::compile_module_wasm;
use sal_native::wasm::compile_heap_probe_module;

const LIST_SAL: &str = r"
extern function sal_rt_live_allocations() returns Int

function pushN(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  for i in 0..n
    listPush(xs, i * 3)
  end
  var total = 0
  for i in 0..listLength(xs)
    total = total + listGet(xs, i)
  end
  let len = listLength(xs)
  listDrop(xs)
  let live = sal_rt_live_allocations()
  return (total * 10000 + len) * 10 + live
end

function getAt(i: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 10)
  listPush(xs, 20)
  listPush(xs, 30)
  let v = listGet(xs, i)
  listDrop(xs)
  return v
end

function setAt(i: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  listPush(xs, 2)
  var flag = 0
  if listSet(xs, i, 99)
    flag = 1
  end
  let r = flag * 100000 + listGet(xs, 0) * 100 + listGet(xs, 1)
  listDrop(xs)
  return r
end

function cowCounts(k: Int) returns Int effects [alloc]
  let a: List<Int> = listNew()
  listPush(a, 10)
  listPush(a, 20)
  let rc1 = listRefCount(a)
  let live1 = sal_rt_live_allocations()
  let b = listClone(a)
  let rc2 = listRefCount(a) * 10 + listRefCount(b)
  let live2 = sal_rt_live_allocations()
  if k == 0
    listPush(b, 30)
  else
    listSet(b, 0, 99)
  end
  let rc3 = listRefCount(a) * 10 + listRefCount(b)
  let live3 = sal_rt_live_allocations()
  let vals = listGet(a, 0) * 100000 + listGet(b, 0) * 100 + listLength(a) * 10 + listLength(b)
  listDrop(a)
  listDrop(b)
  let live4 = sal_rt_live_allocations()
  return ((((((rc1 * 100 + rc2) * 100 + rc3) * 10 + live1) * 10 + live2) * 10 + live3) * 10 + live4) * 100000000 + vals
end

function dropShared() returns Int effects [alloc]
  let a: List<Int> = listNew()
  listPush(a, 5)
  let b = listClone(a)
  listDrop(a)
  let rc = listRefCount(b)
  listPush(b, 6)
  let live = sal_rt_live_allocations()
  let r = rc * 1000 + live * 100 + listLength(b) * 10 + listGet(b, 1)
  listDrop(b)
  return r * 10 + sal_rt_live_allocations()
end

function untyped() returns Int effects [alloc]
  let a = listNew()
  listPush(a, 10)
  listPush(a, 20)
  let b = listClone(a)
  listSet(b, 0, 99)
  let live = sal_rt_live_allocations()
  let r = listGet(a, 0) * 1000 + listGet(b, 0) + live * 1000000
  listDrop(a)
  listDrop(b)
  return r * 10 + sal_rt_live_allocations()
end
";

const RECORD_SAL: &str = r"
extern function sal_rt_live_allocations() returns Int

record Rec
  a: Int
  b: Int
  c: Int
end

record Mix
  x: Int32
  y: Int
  f: Bool
end

function recs(n: Int, i: Int) returns Int effects [alloc]
  let xs: List<Rec> = listNew()
  for k in 0..n
    listPush(xs, Rec(a: k, b: k * 2, c: k * 3))
  end
  listSet(xs, 1, Rec(a: 7, b: 8, c: 9))
  let ys = listClone(xs)
  listPush(ys, Rec(a: 100, b: 200, c: 300))
  listSet(ys, 0, Rec(a: -1, b: -2, c: -3))
  let r = listGet(xs, i)
  let f = listGet(xs, 0)
  let g = listGet(ys, 0)
  let lens = listLength(xs) * 100 + listLength(ys)
  let rcs = listRefCount(xs) * 10 + listRefCount(ys)
  listDrop(ys)
  listDrop(xs)
  let live = sal_rt_live_allocations()
  return (r.a * 1000 + r.b * 100 + r.c) * 100000000 + lens * 100000 + rcs * 1000 + live * 100 + (f.c - g.c)
end

function mixes(n: Int) returns Int effects [alloc]
  let xs: List<Mix> = listNew()
  for k in 0..n
    listPush(xs, Mix(x: (k - 3) as Int32, y: k * 1000, f: k / 2 * 2 == k))
  end
  var total = 0
  for k in 0..listLength(xs)
    let m = listGet(xs, k)
    total = total + (m.x as Int) + m.y
    if m.f
      total = total + 7
    end
  end
  listDrop(xs)
  return total * 10 + sal_rt_live_allocations()
end
";

const SLICE_SAL: &str = r"
record Rec
  a: Int
  b: Int
  c: Int
end

function sumSlice(s: Slice<Int>) returns Int
  var total = 0
  for i in 0..sliceLength(s)
    total = total + sliceGet(s, i)
  end
  return total
end

function arrSlice(a: Int, b: Int) returns Int
  let arr = [1, 2, 3, 4, 5]
  let t = subSlice(asSlice(arr), a, b)
  return sumSlice(t) * 100 + sliceLength(t)
end

function listSum(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  for i in 0..n
    listPush(xs, i + 1)
  end
  let r = sumSlice(asSlice(xs))
  return r
end

function listSlice(a: Int, b: Int) returns Int effects [alloc]
  let xs: List<Int32> = listNew()
  for i in 0..6
    listPush(xs, (i * i) as Int32)
  end
  let t = subSlice(asSlice(xs), a, b)
  var total = 0
  for i in 0..sliceLength(t)
    total = total + sliceGet(t, i) as Int
  end
  return total * 10 + sliceLength(t)
end

function listSliceAt(i: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 4)
  listPush(xs, 5)
  listPush(xs, 6)
  let v = sliceGet(subSlice(subSlice(asSlice(xs), 1, 3), 1, 2), i)
  return v
end

function recSlice(i: Int) returns Int effects [alloc]
  let xs: List<Rec> = listNew()
  for k in 0..4
    listPush(xs, Rec(a: k, b: k + 10, c: k + 20))
  end
  let s = subSlice(asSlice(xs), 1, 3)
  let r = sliceGet(s, i)
  let n = sliceLength(s)
  return n * 1000000 + r.a * 10000 + r.b * 100 + r.c
end
";

#[test]
fn list_push_growth_get_and_set_match_jit() {
    let pair = JitWasmPair::new(LIST_SAL);
    for n in [0_i64, 1, 3, 4, 5, 8, 9, 16, 17, 64, 65, 200] {
        let total: i64 = (0..n).map(|i| i * 3).sum();
        assert_eq!(pair.assert_i64_eq("pushN", &[n]), (total * 10_000 + n) * 10, "pushN({n})");
    }
    for (i, want) in [(0, 10), (1, 20), (2, 30)] {
        assert_eq!(pair.assert_i64_eq("getAt", &[i]), want);
    }
    for i in [-1, 3, 4, i64::MIN, i64::MAX] {
        pair.assert_trap("getAt", &[i]);
    }
    assert_eq!(pair.assert_i64_eq("setAt", &[0]), 100_000 + 9_900 + 2);
    assert_eq!(pair.assert_i64_eq("setAt", &[1]), 100_000 + 100 + 99);
    for i in [-1, 2, i64::MIN] {
        assert_eq!(pair.assert_i64_eq("setAt", &[i]), 102, "out-of-bounds listSet({i}) is a no-op");
    }
}

#[test]
fn list_cow_clones_isolate_and_live_allocations_return_to_zero() {
    let pair = JitWasmPair::new(LIST_SAL);
    // rc 1 -> 2 -> 1 / 1, one buffer while shared, two after the split, none after the drops.
    assert_eq!(pair.assert_i64_eq("cowCounts", &[0]), 122_111_120 * 100_000_000 + 1_001_023);
    assert_eq!(pair.assert_i64_eq("cowCounts", &[1]), 122_111_120 * 100_000_000 + 1_009_922);
    assert_eq!(pair.assert_i64_eq("dropShared", &[]), 11_260);
    // A bare `listNew()` is an untyped `Int` handle of a single-word `List<Int>`.
    assert_eq!(pair.assert_i64_eq("untyped", &[]), 20_100_990);
}

#[test]
fn multi_word_record_lists_match_jit() {
    let pair = JitWasmPair::new(RECORD_SAL);
    assert_eq!(pair.assert_i64_eq("recs", &[4, 1]), 780_940_511_003);
    for (n, i) in [(2, 0), (4, 3), (5, 4), (9, 8), (70, 69), (70, 33)] {
        pair.assert_i64_eq("recs", &[n, i]);
    }
    for (n, i) in [(4, 4), (4, -1), (2, 2), (70, 70)] {
        pair.assert_trap("recs", &[n, i]);
    }
    for n in [0, 1, 4, 5, 33] {
        let want: i64 = (0..n).map(|k| (k - 3) + k * 1000 + if k % 2 == 0 { 7 } else { 0 }).sum();
        assert_eq!(pair.assert_i64_eq("mixes", &[n]), want * 10, "mixes({n})");
    }
}

#[test]
fn list_backed_slices_match_jit() {
    let pair = JitWasmPair::new(SLICE_SAL);
    assert_eq!(pair.assert_i64_eq("arrSlice", &[1, 4]), 903);
    pair.assert_trap("arrSlice", &[3, 2]);
    for n in [0, 1, 5, 40] {
        assert_eq!(pair.assert_i64_eq("listSum", &[n]), n * (n + 1) / 2);
    }
    assert_eq!(pair.assert_i64_eq("listSlice", &[1, 4]), (1 + 4 + 9) * 10 + 3);
    assert_eq!(pair.assert_i64_eq("listSlice", &[0, 6]), 55 * 10 + 6);
    assert_eq!(pair.assert_i64_eq("listSlice", &[3, 3]), 0);
    for (a, b) in [(-1, 2), (4, 3), (2, 7)] {
        pair.assert_trap("listSlice", &[a, b]);
    }
    assert_eq!(pair.assert_i64_eq("listSliceAt", &[0]), 6);
    for i in [-1, 1] {
        pair.assert_trap("listSliceAt", &[i]);
    }
    assert_eq!(pair.assert_i64_eq("recSlice", &[0]), 2_011_121);
    assert_eq!(pair.assert_i64_eq("recSlice", &[1]), 2_021_222);
    for i in [-1, 2] {
        pair.assert_trap("recSlice", &[i]);
    }
}

#[test]
fn slices_of_handle_owning_lists_fail_closed() {
    let src = "function nested() returns Int effects [alloc]\n  let xs: List<List<Int>> = listNew()\n  let s = asSlice(xs)\n  return sliceLength(s)\nend\n";
    let err = compile_module_wasm(&check_sal(src)).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(err.contains("hold heap handles"), "{err}");
}

/// Audit 2/2 HIGH-1 / LOW: the plain `List` helpers accept only `tag::LIST` handles (a
/// handle-owning `tag::WORDS_LIST` keyed buffer forged into them traps instead of being written
/// through as in-place slots), and a multi-word element byte count outside `0..=aux * 8` traps
/// before any copy or zeroing.
const FORGE_SCRIPT: &str = r"
const NEW = e.__sal_list_new, PUSH = e.__sal_list_push, SET = e.__sal_list_set, AT = e.__sal_list_elem_ptr;
const LEN = e.__sal_list_len, PW = e.__sal_list_push_words, SW = e.__sal_list_set_words;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const w = e.sal_rt_list_new_words(2n);
if (w === 0n) throw new Error('handle-owning list not created');
mustTrap('listPush on a words list', () => PUSH(w, 1n));
mustTrap('listGet on a words list', () => AT(w, 0n));
mustTrap('listSet on a words list', () => SET(w, 0n, 1n));
mustTrap('listLength on a words list', () => LEN(w));
mustTrap('multi-word push on a words list', () => PW(w, 0, 16));
mustTrap('multi-word set on a words list', () => SW(w, 0n, 0, 16));
eq('words list untouched', e.sal_rt_words_len(w), 0n);
const l = NEW(3, 2);
eq('in-slot push', PW(l, 0, 16), 1n);
mustTrap('push of 17 bytes into 2-word slots', () => PW(l, 0, 17));
mustTrap('push of -1 bytes', () => PW(l, 0, -1));
mustTrap('set of 24 bytes into 2-word slots', () => SW(l, 0n, 0, 24));
mustTrap('set of -8 bytes', () => SW(l, 0n, 0, -8));
eq('rejected pushes never grew the list', LEN(l), 1n);
eq('in-slot set', SW(l, 0n, 0, 8), 1n);
const one = NEW(3, 1);
eq('single-word push', PUSH(one, 7n), 1n);
eq('single-word get', new DataView(e.memory.buffer).getBigInt64(AT(one, 0n), true), 7n);
";

#[test]
fn forged_words_list_handles_and_oversized_elements_trap() {
    let helpers = [
        "__sal_list_new", "__sal_list_push", "__sal_list_set", "__sal_list_elem_ptr", "__sal_list_len",
        "__sal_list_push_words", "__sal_list_set_words", "sal_rt_list_new_words", "sal_rt_words_len",
    ];
    let bytes = compile_heap_probe_module(&helpers, 8).unwrap_or_else(|e| panic!("list forge probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, FORGE_SCRIPT);
    }
}
