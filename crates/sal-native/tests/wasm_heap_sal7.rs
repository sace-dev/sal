//! WASM Heap Wave 3.2: `SAL-7` multi-word and handle-element containers on the WebAssembly 1.0
//! heap, differentially pinned against the Cranelift JIT (`common::wasm_parity`).
//!
//! Covers `List<String>`, nested `List<List<Int>>` (copy-on-write isolation, borrowed child
//! aliases, `listSet` releasing the displaced child), lists of records / choices that hold
//! strings or child lists, multi-word `Map` / `Set` keys and values, and `Map` values that are
//! `List` / `Queue` children (queues and pools live in `wasm_heap_sal7_seq.rs`). Each module also builds one `List<Int>` so the WASM
//! `liveAllocations` includes the linear-memory heap, and every case ends with its live count:
//! children must return to zero on both backends. `Map<String, V>` / `Set<String>` are rejected
//! by `SAL-MIR` lowering itself (keys compare canonical words), identically on both backends.

mod common;

use common::check_sal;
use common::wasm_parity::JitWasmPair;
use sal_native::{compile_module_native, compile_module_wasm};

/// Shared declarations: the heap-counting probe and the record / choice element types.
const DECLS: &str = r"
extern function sal_rt_live_allocations() returns Int

record Entry
  key: String
  val: Int
end

record P
  a: Int
  b: Int
end

record Mix
  x: Int32
  f: Bool
  y: Int
end

record Holder
  xs: List<Int>
  n: Int
end

choice Bag
  NoItems
  Items(xs: List<Int>)
end

function live() returns Int effects [alloc]
  let t: List<Int> = listNew()
  listDrop(t)
  return sal_rt_live_allocations()
end
";

const LIST_SAL: &str = r#"
function strs(n: Int, i: Int) returns Int effects [alloc]
  let xs: List<String> = listNew()
  for k in 0..n
    listPush(xs, "ab")
  end
  let ys = listClone(xs)
  listSet(ys, 0, "wxyz")
  let r = stringLength(listGet(xs, i)) * 10 + stringLength(listGet(ys, 0))
  let rc = listRefCount(xs)
  listDrop(ys)
  listDrop(xs)
  return r * 1000 + rc * 100 + live()
end

function nested(n: Int) returns Int effects [alloc]
  let xs: List<List<Int>> = listNew()
  let a: List<Int> = listNew()
  listPush(a, n)
  for k in 0..3
    listPush(xs, a)
  end
  let rcA = listRefCount(a)
  let ys = listClone(xs)
  let b: List<Int> = listNew()
  listPush(b, 7)
  listPush(b, 8)
  listSet(ys, 1, b)
  let shared = listRefCount(xs) * 10 + listRefCount(ys)
  let lens = listLength(listGet(xs, 1)) * 10 + listLength(listGet(ys, 1))
  let inner = listGet(ys, 0)
  listPush(inner, 5)
  let seen = listLength(listGet(xs, 0)) * 10 + listLength(a)
  listDrop(b)
  listDrop(a)
  let midLive = live()
  listDrop(ys)
  listDrop(xs)
  return rcA * 100000000 + shared * 1000000 + lens * 10000 + seen * 100 + midLive * 10 + live()
end

function nestedGet(i: Int) returns Int effects [alloc]
  let xs: List<List<Int>> = listNew()
  let a: List<Int> = listNew()
  listPush(a, 4)
  listPush(xs, a)
  listDrop(a)
  let r = listGet(listGet(xs, i), 0)
  listDrop(xs)
  return r * 10 + live()
end

function nestedSetOob(i: Int) returns Int effects [alloc]
  let xs: List<List<Int>> = listNew()
  let a: List<Int> = listNew()
  listPush(xs, a)
  let ys = listClone(xs)
  var r = 0
  if listSet(ys, i, a)
    r = 1
  end
  let rc = listRefCount(xs)
  listDrop(a)
  listDrop(ys)
  listDrop(xs)
  return r * 100 + rc * 10 + live()
end
"#;

/// Lists of records and choices holding strings or child lists.
const RECORD_LIST_SAL: &str = r#"
function entries(n: Int) returns Int effects [alloc]
  let xs: List<Entry> = listNew()
  for k in 0..n
    listPush(xs, Entry(key: "key", val: k))
  end
  listSet(xs, 0, Entry(key: "longer", val: 99))
  let ys = listClone(xs)
  listPush(ys, Entry(key: "z", val: -1))
  let e = listGet(xs, 0)
  let f = listGet(ys, n)
  let total = stringLength(e.key) * 1000 + e.val * 10 + f.val
  listDrop(ys)
  listDrop(xs)
  return total * 100 + live()
end

function holders(n: Int) returns Int effects [alloc]
  let xs: List<Holder> = listNew()
  let a: List<Int> = listNew()
  listPush(a, 3)
  for k in 0..n
    listPush(xs, Holder(xs: a, n: k))
  end
  let rc = listRefCount(a)
  let h = listGet(xs, n - 1)
  let r = listLength(h.xs) * 1000 + h.n * 10
  listSet(xs, 0, Holder(xs: a, n: 50))
  listDrop(xs)
  let after = listRefCount(a)
  listDrop(a)
  return r * 100000 + rc * 1000 + after * 10 + live()
end

function bags(n: Int) returns Int effects [alloc]
  let xs: List<Bag> = listNew()
  let a: List<Int> = listNew()
  listPush(a, 1)
  listPush(a, 2)
  for k in 0..n
    if k % 2 == 0
      listPush(xs, Items(xs: a))
    else
      listPush(xs, NoItems)
    end
  end
  let rc = listRefCount(a)
  var total = 0
  for k in 0..listLength(xs)
    match listGet(xs, k)
      case NoItems
        total = total + 1
      case Items(ys)
        total = total + listLength(ys) * 10
    end
  end
  listDrop(xs)
  let after = listRefCount(a)
  listDrop(a)
  return total * 10000 + rc * 100 + after * 10 + live()
end

function mixes(n: Int) returns Int effects [alloc]
  let xs: List<Mix> = listNew()
  for k in 0..n
    listPush(xs, Mix(x: (k - 2) as Int32, f: k % 3 == 0, y: k * 100))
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
  return total * 10 + live()
end
"#;

const KEYED_SAL: &str = r"
function mapRec(n: Int, k: Int) returns Int effects [alloc]
  let m: Map<Int, P> = mapNew()
  for i in 0..n
    mapSet(m, i, P(a: i, b: i * i))
  end
  mapSet(m, 1, P(a: 70, b: 80))
  let c = mapClone(m)
  mapSet(c, 2, P(a: -5, b: -6))
  mapRemove(c, 0)
  let p = mapGet(m, k)
  let q = mapValAt(c, 0)
  let rcs = mapRefCount(m) * 10 + mapRefCount(c)
  let lens = mapLength(m) * 100 + mapLength(c)
  var has = 0
  if mapHas(c, 0)
    has = 1
  end
  mapDrop(c)
  mapDrop(m)
  return ((p.a * 100 + p.b) * 1000 + q.a) * 100000000 + lens * 10000 + rcs * 100 + has * 10 + live()
end

function mapKey(k: Int) returns Int effects [alloc]
  let m: Map<P, Int> = mapNew()
  mapSet(m, P(a: 1, b: 2), 10)
  mapSet(m, P(a: 2, b: 1), 20)
  mapSet(m, P(a: 1, b: 2), 30)
  let key = mapKeyAt(m, 1)
  let r = mapGet(m, P(a: k, b: 3 - k)) * 1000 + key.a * 100 + key.b * 10 + mapLength(m)
  mapDrop(m)
  return r * 10 + live()
end

function mapLists(n: Int) returns Int effects [alloc]
  let m: Map<Int, List<Int>> = mapNew()
  let a: List<Int> = listNew()
  listPush(a, n)
  mapSet(m, 1, a)
  mapSet(m, 2, a)
  let rc = listRefCount(a)
  let c = mapClone(m)
  mapRemove(c, 1)
  let inner = mapGet(c, 2)
  listPush(inner, 9)
  let seen = listLength(mapGet(m, 2)) * 10 + listLength(a)
  mapSet(m, 1, inner)
  mapDrop(c)
  mapDrop(m)
  let after = listRefCount(a)
  listDrop(a)
  return rc * 100000 + seen * 1000 + after * 10 + live()
end

function mapQueues(n: Int) returns Int effects [alloc]
  let m: Map<Int, Queue<Int>> = mapNew()
  let q: Queue<Int> = queueNew()
  queuePush(q, n)
  mapSet(m, 1, q)
  let rc = queueRefCount(q)
  let inner = mapGet(m, 1)
  queuePush(inner, 2)
  let lens = queueLength(mapGet(m, 1)) * 10 + queueLength(q)
  mapDrop(m)
  let after = queueRefCount(q)
  queueDrop(q)
  return rc * 10000 + lens * 100 + after * 10 + live()
end

function setRec(n: Int) returns Int effects [alloc]
  let s: Set<P> = setNew()
  for i in 0..n
    setInsert(s, P(a: i % 3, b: 1))
  end
  let c = setClone(s)
  setRemove(c, P(a: 0, b: 1))
  var has = 0
  if setContains(s, P(a: 0, b: 1))
    has = has + 1
  end
  if setContains(c, P(a: 0, b: 1))
    has = has + 10
  end
  let first = setGetAt(c, 0)
  let r = setLength(s) * 1000 + setLength(c) * 100 + has + first.a * 100000
  setDrop(c)
  setDrop(s)
  return r * 10 + live()
end

function mapMissing(k: Int) returns Int effects [alloc]
  let m: Map<Int, P> = mapNew()
  mapSet(m, 1, P(a: 1, b: 2))
  let p = mapGet(m, k)
  return p.a
end
";

/// `DECLS` plus the module bodies.
fn module(bodies: &[&str]) -> String {
    format!("{DECLS}{}", bodies.concat())
}

#[test]
fn lists_of_strings_records_and_children_match_jit() {
    let pair = JitWasmPair::new(&module(&[LIST_SAL, RECORD_LIST_SAL]));
    assert_eq!(pair.assert_i64_eq("strs", &[3, 1]), 24_100);
    pair.assert_trap("strs", &[3, 3]);
    // rc 4, shared buffers until the split, a borrowed alias mutates the shared child.
    // Four aliases of `a`, a private split after `listSet`, a borrowed alias that splits on its
    // own write (`xs` and `a` keep length 1), and the JIT's live count pinned exactly.
    assert_eq!(pair.assert_i64_eq("nested", &[6]), 411_121_151);
    for n in [0, 1, 9] {
        pair.assert_i64_eq("nested", &[n]);
    }
    assert_eq!(pair.assert_i64_eq("nestedGet", &[0]), 40);
    for i in [-1, 1, i64::MIN] {
        pair.assert_trap("nestedGet", &[i]);
    }
    assert_eq!(pair.assert_i64_eq("nestedSetOob", &[0]), 110);
    for i in [-1, 1, 7] {
        assert_eq!(pair.assert_i64_eq("nestedSetOob", &[i]), 20, "out-of-bounds listSet({i}) never splits");
    }
    for n in [1, 2, 5, 40] {
        pair.assert_i64_eq("entries", &[n]);
    }
    for n in [1, 2, 7] {
        pair.assert_i64_eq("holders", &[n]);
    }
    for n in [0, 1, 4, 9] {
        pair.assert_i64_eq("bags", &[n]);
    }
    for n in [0, 3, 10] {
        pair.assert_i64_eq("mixes", &[n]);
    }
}

#[test]
fn multi_word_maps_sets_and_container_values_match_jit() {
    let pair = JitWasmPair::new(&module(&[KEYED_SAL]));
    for (n, k) in [(3, 1), (3, 2), (8, 7), (40, 39)] {
        pair.assert_i64_eq("mapRec", &[n, k]);
    }
    pair.assert_trap("mapRec", &[3, 3]);
    for k in [1, 2] {
        pair.assert_i64_eq("mapKey", &[k]);
    }
    pair.assert_trap("mapKey", &[0]);
    assert_eq!(pair.assert_i64_eq("mapLists", &[4]), 311_011, "map values own list children");
    pair.assert_i64_eq("mapQueues", &[4]);
    for n in [3, 10] {
        pair.assert_i64_eq("setRec", &[n]);
    }
    // One element: the clone's removal empties it, so `setGetAt(c, 0)` traps on both.
    pair.assert_trap("setRec", &[1]);
    assert_eq!(pair.assert_i64_eq("mapMissing", &[1]), 1);
    pair.assert_trap("mapMissing", &[2]);
}

#[test]
fn string_keyed_maps_and_sets_are_rejected_identically() {
    for (ty, ctor) in [("Map<String, Int>", "mapNew"), ("Map<String, String>", "mapNew"), ("Set<String>", "setNew")] {
        let src = format!("function f() returns Int effects [alloc]\n  let m: {ty} = {ctor}()\n  return 0\nend\n");
        let module = check_sal(&src);
        let jit = compile_module_native(&module).err().map(|e| e.to_string()).unwrap_or_default();
        let wasm = compile_module_wasm(&module).err().map(|e| e.to_string()).unwrap_or_default();
        let reason = "map keys and set elements must be integers";
        assert!(jit.contains(reason) && wasm.contains(reason), "{ty}: JIT `{jit}` / WASM `{wasm}`");
    }
}

/// Audit 2/2 MEDIUM: `sal-core` accepts `Secret<String>` container elements / values, but their
/// runtime-managed storage cannot be scrubbed, so WASM lowering rejects the function (no
/// unscrubbed copy can outlive it); `Secret<Bytes>` elements and secret set elements / map keys
/// never pass the checker.
#[test]
fn secret_strings_inside_containers_fail_closed() {
    for (ty, ctor, op) in [
        ("List<Secret<String>>", "listNew", "listPush(c, k)"),
        ("Map<Int, Secret<String>>", "mapNew", "mapSet(c, 1, k)"),
        ("Queue<Secret<String>>", "queueNew", "queuePush(c, k)"),
    ] {
        let src = format!(
            "function f(n: Int) returns Int effects [alloc]\n  let c: {ty} = {ctor}()\n  let k: Secret<String> = secret(stringConcat(\"Zq9-\", \"T0k3n\"))\n  {op}\n  return n\nend\n"
        );
        let wasm = compile_module_wasm(&check_sal(&src)).err().map(|e| e.to_string()).unwrap_or_default();
        assert!(wasm.contains("cannot be scrubbed"), "{ty}: WASM `{wasm}`");
    }
    for ty in ["List<Secret<Bytes>>", "Set<Secret<String>>", "Map<Secret<Int>, Int>"] {
        let src = format!("function f(c: {ty}) returns Int effects none\n  return 0\nend\n");
        let module = sal_core::parse_module(&src).unwrap_or_else(|e| panic!("parse {ty}: {e}"));
        assert!(sal_core::check_module(&module).is_err(), "{ty} must be rejected by the checker");
    }
}
