//! WASM Heap Wave 3.2: `SAL-7` multi-word `Queue` / `Pool` elements on the WebAssembly 1.0 heap,
//! differentially pinned against the Cranelift JIT (`common::wasm_parity`).
//!
//! Covers `Queue<String>` / `Queue<Record>` / `Queue<List<Int>>` (a pop moves the child alias
//! out) and `Pool<String>` / `Pool<Record>` / `Pool<List<Int>>` (free and drop release
//! children). Every case ends with its live count: children must return to zero on both
//! backends. Lists, maps and sets live in `wasm_heap_sal7.rs`.

mod common;

use common::wasm_parity::JitWasmPair;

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

/// Multi-word queues: strings, records and child lists, each ending with `live()`.
const QUEUE_SAL: &str = r#"
function qStrings(n: Int) returns Int effects [alloc]
  let q: Queue<String> = queueNew()
  for k in 0..n
    queuePush(q, "abc")
  end
  queuePush(q, "z")
  let a = queuePop(q)
  let r = stringLength(a) * 100 + queueLength(q)
  queueDrop(q)
  return r * 10 + live()
end

function qRecs(n: Int) returns Int effects [alloc]
  let q: Queue<P> = queueNew()
  for k in 0..n
    queuePush(q, P(a: k, b: k * 2))
  end
  let c = queueClone(q)
  let x = queuePop(c)
  let y = queuePeek(q)
  let rcs = queueRefCount(q) * 10 + queueRefCount(c)
  var total = 0
  while queueLength(c) > 0
    let p = queuePop(c)
    total = total + p.a * p.b
  end
  let lens = queueLength(q) * 100 + queueLength(c)
  queueDrop(c)
  queueDrop(q)
  return ((x.a + 1) * 1000 + y.b) * 10000000 + total * 10000 + lens * 100 + rcs * 10 + live()
end

function qLists(n: Int) returns Int effects [alloc]
  let q: Queue<List<Int>> = queueNew()
  let a: List<Int> = listNew()
  listPush(a, n)
  queuePush(q, a)
  queuePush(q, a)
  let rc = listRefCount(a)
  let popped = queuePop(q)
  let still = listRefCount(a)
  listDrop(popped)
  let front = queuePeek(q)
  let len = listLength(front)
  queueDrop(q)
  let after = listRefCount(a)
  listDrop(a)
  return rc * 100000 + still * 10000 + len * 1000 + after * 10 + live()
end

function qEmpty(n: Int) returns Int effects [alloc]
  let q: Queue<P> = queueNew()
  for k in 0..n
    queuePush(q, P(a: k, b: k))
  end
  let c = queueClone(q)
  var total = 0
  for k in 0..n + 1
    let p = queuePop(c)
    total = total + p.a
  end
  return total
end
"#;

/// Multi-word pools: strings, records and child lists, including stale and bounded ids.
const POOL_SAL: &str = r#"
function pStrings(n: Int) returns Int effects [alloc]
  let p: Pool<String> = poolNew()
  let i = poolAlloc(p, "abc")
  let j = poolAlloc(p, "de")
  poolSet(p, i, "wxyz")
  poolFree(p, j)
  let r = stringLength(poolGet(p, i)) * 100 + poolLength(p) * 10
  poolDrop(p)
  return r + live()
end

function pRecs(n: Int) returns Int effects [alloc]
  let p: Pool<P> = poolNew()
  let i = poolAlloc(p, P(a: n, b: 2))
  let j = poolAlloc(p, P(a: 4, b: 5))
  var r = 0
  if poolSet(p, i, P(a: 9, b: 8))
    r = r + 1
  end
  let x = poolGet(p, i)
  let y = poolGet(p, j)
  if poolFree(p, j)
    r = r + 2
  end
  if poolFree(p, j)
    r = r + 4
  end
  if poolIsLive(p, j)
    r = r + 8
  end
  if poolSet(p, j, P(a: 1, b: 1))
    r = r + 16
  end
  let k = poolAlloc(p, P(a: 6, b: 6))
  let z = poolGet(p, k)
  r = r + x.a * 100000 + x.b * 10000 + y.a * 1000 + z.b * 100 + poolLength(p) * 10000000 + poolCapacity(p) * 100000000
  poolDrop(p)
  return r * 10 + live()
end

function pLists(n: Int) returns Int effects [alloc]
  let p: Pool<List<Int>> = poolNew()
  let a: List<Int> = listNew()
  listPush(a, n)
  let i = poolAlloc(p, a)
  let j = poolAlloc(p, a)
  let k = poolAlloc(p, a)
  let rc = listRefCount(a)
  poolFree(p, j)
  let b: List<Int> = listNew()
  poolSet(p, k, b)
  listDrop(b)
  let mid = listRefCount(a)
  let inner = poolGet(p, i)
  listPush(inner, 1)
  let len = listLength(poolGet(p, i)) * 10 + listLength(a)
  poolDrop(p)
  let after = listRefCount(a)
  listDrop(a)
  return rc * 1000000 + mid * 100000 + len * 1000 + after * 10 + live()
end

function pBounded(cap: Int) returns Int effects [alloc]
  let p: Pool<P> = poolNewBounded(cap)
  var ok = 0
  for k in 0..cap + 2
    let id = poolAlloc(p, P(a: k, b: k))
    if poolIsLive(p, id)
      ok = ok + 1
    end
  end
  let r = ok * 100 + poolCapacity(p) * 10 + poolLength(p)
  poolDrop(p)
  return r * 10 + live()
end

function pStale(n: Int) returns Int effects [alloc]
  let p: Pool<P> = poolNew()
  let i = poolAlloc(p, P(a: n, b: n))
  poolFree(p, i)
  let x = poolGet(p, i)
  return x.a
end
"#;

/// `DECLS` plus the module bodies.
fn module(bodies: &[&str]) -> String {
    format!("{DECLS}{}", bodies.concat())
}

#[test]
fn multi_word_queues_and_pools_match_jit() {
    let pair = JitWasmPair::new(&module(&[QUEUE_SAL, POOL_SAL]));
    for n in [0, 1, 6] {
        pair.assert_i64_eq("qStrings", &[n]);
    }
    for n in [1, 2, 5, 33] {
        pair.assert_i64_eq("qRecs", &[n]);
    }
    pair.assert_trap("qRecs", &[0]);
    pair.assert_i64_eq("qLists", &[5]);
    pair.assert_trap("qEmpty", &[3]);
    pair.assert_trap("qEmpty", &[0]);
    pair.assert_i64_eq("pStrings", &[0]);
    for n in [0, 7] {
        pair.assert_i64_eq("pRecs", &[n]);
    }
    pair.assert_i64_eq("pLists", &[3]);
    for cap in [0, 1, 3] {
        pair.assert_i64_eq("pBounded", &[cap]);
    }
    pair.assert_trap("pBounded", &[-1]);
    pair.assert_trap("pStale", &[1]);
}
