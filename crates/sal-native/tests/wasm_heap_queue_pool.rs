//! WASM Heap Wave 2.6: `Queue<T>` (copy-on-write FIFO ring) and `Pool<T>` (bounded generational
//! slab) on the WebAssembly 1.0 linear-memory heap, differentially pinned against the Cranelift
//! JIT (`common::wasm_parity`) and probed helper by helper in Node.js (`liveAllocations == 0`,
//! exact packed `Id`s, direct-ownership ops). `SAL-7` multi-word elements run through the
//! `*_words` entrypoints (`tests/wasm_heap_sal7.rs` covers them in depth).

mod common;

use common::wasm_parity::JitWasmPair;
use common::{node_available, run_node_wasm};
use sal_native::wasm::compile_heap_probe_module;

const QUEUE_SAL: &str = "\
function qFifo(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let q: Queue<Int> = queueNew()\n  var acc = 0\n\
  for i in 0..n\n    queuePush(q, i * 3 + 1)\n    if i % 3 == 2\n      acc = (acc * 31 + queuePop(q)) % 1000000007\n    end\n  end\n\
  let left = queueLength(q)\n\
  while queueLength(q) > 0\n    acc = (acc * 31 + queuePop(q)) % 1000000007\n  end\n\
  queueDrop(q)\n  return acc * 1000 + left\nend\n\
function qPeek(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let q: Queue<Int> = queueNew()\n  queuePush(q, a)\n  queuePush(q, a + 1)\n  let f = queuePeek(q)\n  let g = queuePeek(q)\n\
  return f * 100 + g * 10 + queueLength(q)\nend\n\
function qDrained(n: Int, extra: Int) returns Int\n  effects [alloc]\ndo\n\
  let q: Queue<Int> = queueNew()\n  for i in 0..n\n    queuePush(q, i)\n  end\n  var acc = 0\n\
  for i in 0..n + extra\n    acc = acc + queuePop(q)\n  end\n  return acc\nend\n\
function qPeekDrained(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let q: Queue<Int> = queueNew()\n  for i in 0..n\n    queuePush(q, i)\n  end\n  for i in 0..n\n    queuePop(q)\n  end\n\
  return queuePeek(q)\nend\n\
function qCow(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let q: Queue<Int> = queueNew()\n  queuePush(q, a)\n  queuePush(q, a + 1)\n  let c = queueClone(q)\n\
  let rc2 = queueRefCount(q) * 10 + queueRefCount(c)\n  queuePush(c, a + 2)\n\
  let rc1 = queueRefCount(q) * 10 + queueRefCount(c)\n  let x = queuePop(q)\n\
  let lens = queueLength(q) * 10 + queueLength(c)\n  let y = queuePop(c)\n  let z = queuePop(c)\n  let w = queuePop(c)\n\
  return rc2 * 100000000 + rc1 * 1000000 + lens * 10000 + x * 1000 + y * 100 + z * 10 + w\nend\n\
function qSharedEmpty() returns Int\n  effects [alloc]\ndo\n\
  let q: Queue<Int> = queueNew()\n  let c = queueClone(q)\n  return queuePop(c)\nend\n";

const POOL_SAL: &str = "\
function pBasic(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNew()\n  let i1 = poolAlloc(p, a)\n  let i2 = poolAlloc(p, a * 2)\n  var r = 0\n\
  if poolSet(p, i1, a + 5)\n    r = r + 1\n  end\n  let v1 = poolGet(p, i1)\n\
  if poolFree(p, i1)\n    r = r + 2\n  end\n  let i3 = poolAlloc(p, 9)\n\
  if poolIsLive(p, i1)\n    r = r + 4\n  end\n  if poolIsLive(p, i3)\n    r = r + 8\n  end\n\
  if poolSet(p, i1, 1)\n    r = r + 16\n  end\n  if poolFree(p, i1)\n    r = r + 32\n  end\n\
  r = r + poolLength(p) * 100 + poolCapacity(p) * 1000 + v1 * 1000000000\n\
  r = r + poolGet(p, i2) * 100000000000 + poolGet(p, i3) * 1000000000000\n\
  poolDrop(p)\n  return r\nend\n\
function pStaleGet(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNew()\n  let i1 = poolAlloc(p, a)\n  poolFree(p, i1)\n  let i2 = poolAlloc(p, a + 1)\n\
  return poolGet(p, i2) + poolGet(p, i1)\nend\n\
function pBounded(cap: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNewBounded(cap)\n  let first = poolAlloc(p, 100)\n  var last = first\n\
  for i in 0..cap + 2\n    last = poolAlloc(p, i)\n  end\n  var r = poolLength(p) * 1000 + poolCapacity(p) * 10\n\
  if poolIsLive(p, last)\n    r = r + 1\n  end\n\
  if poolFree(p, first)\n    let again = poolAlloc(p, 7)\n    if poolIsLive(p, again)\n      r = r + poolGet(p, again) * 100000\n    end\n  end\n\
  return r\nend\n\
function pCapacity(cap: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNewBounded(cap)\n  return poolCapacity(p)\nend\n\
function pForeign(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNew()\n  let q: Pool<Int> = poolNew()\n  let x = poolAlloc(p, a)\n  var r = 0\n\
  if poolIsLive(q, x)\n    r = r + 10\n  end\n  if poolIsLive(p, x)\n    r = r + 1\n  end\n  return r\nend\n\
function pForeignGet(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNew()\n  let q: Pool<Int> = poolNew()\n  let x = poolAlloc(p, a)\n  return poolGet(q, x)\nend\n\
function pChurn(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNew()\n  var acc = 0\n\
  for i in 0..n\n    let id = poolAlloc(p, i * 7)\n    acc = acc + poolGet(p, id)\n    if i % 2 == 0\n      poolFree(p, id)\n    end\n  end\n\
  return acc * 1000 + poolLength(p)\nend\n\
function pDropped() returns Int\n  effects [alloc]\ndo\n\
  let p: Pool<Int> = poolNew()\n  poolDrop(p)\n  return poolLength(p)\nend\n";

#[test]
fn queue_fifo_wraps_grows_and_traps_like_jit() {
    let pair = JitWasmPair::new(QUEUE_SAL);
    for n in [0, 1, 2, 3, 4, 5, 8, 9, 37, 100, 300] {
        pair.assert_i64_eq("qFifo", &[n]);
    }
    assert_eq!(pair.assert_i64_eq("qPeek", &[4]), 4 * 100 + 4 * 10 + 2);
    assert_eq!(pair.assert_i64_eq("qDrained", &[10, 0]), 45);
    pair.assert_trap("qDrained", &[10, 1]);
    pair.assert_trap("qDrained", &[0, 1]);
    pair.assert_trap("qPeekDrained", &[0]);
    pair.assert_trap("qPeekDrained", &[9]);
    pair.assert_trap("qSharedEmpty", &[]);
}

#[test]
fn queue_clone_is_copy_on_write_like_jit() {
    let pair = JitWasmPair::new(QUEUE_SAL);
    // rc 2/2 shared, 1/1 after `c` detaches, lengths 1 / 3, pops a | a, a + 1, a + 2.
    assert_eq!(pair.assert_i64_eq("qCow", &[5]), 22 * 100_000_000 + 11 * 1_000_000 + 13 * 10_000 + 5_567);
    pair.assert_i64_eq("qCow", &[1]);
}

#[test]
fn pool_generations_reuse_and_stale_ids_like_jit() {
    let pair = JitWasmPair::new(POOL_SAL);
    // flags set + free + live(i3) = 11, len 2, default capacity 65536, v1 8, i2 6, i3 9.
    assert_eq!(pair.assert_i64_eq("pBasic", &[3]), 9_000_000_000_000 + 600_000_000_000 + 8_000_000_000 + 65_536_000 + 200 + 11);
    pair.assert_trap("pStaleGet", &[1]);
    assert_eq!(pair.assert_i64_eq("pForeign", &[3]), 1);
    pair.assert_trap("pForeignGet", &[3]);
    pair.assert_trap("pDropped", &[]);
    for n in [0, 1, 5, 64, 257] {
        pair.assert_i64_eq("pChurn", &[n]);
    }
}

#[test]
fn bounded_pool_capacity_limit_like_jit() {
    let pair = JitWasmPair::new(POOL_SAL);
    // cap 2: 2 live, capacity 20, the last alloc failed (not live), freeing `first` makes room.
    assert_eq!(pair.assert_i64_eq("pBounded", &[2]), 2_000 + 20 + 700_000);
    assert_eq!(pair.assert_i64_eq("pBounded", &[0]), 0);
    for cap in [1, 3, 9] {
        pair.assert_i64_eq("pBounded", &[cap]);
    }
    assert_eq!(pair.assert_i64_eq("pCapacity", &[1 << 40]), 1 << 40);
    pair.assert_trap("pCapacity", &[-1]);
}

#[test]
fn multi_word_queue_and_pool_elements_match_jit() {
    let decls = "record Rec\n  a: Int\n  b: Int32\nend\n";
    for body in [
        "function f() returns Int effects [alloc]\n  let p: Pool<Rec> = poolNew()\n  let id = poolAlloc(p, Rec(a: 1, b: 2))\n  return poolGet(p, id).a\nend\n",
        "function f() returns Int effects [alloc]\n  let q: Queue<Rec> = queueNew()\n  queuePush(q, Rec(a: 1, b: 2))\n  return queuePop(q).a\nend\n",
    ] {
        assert_eq!(JitWasmPair::new(&format!("{decls}{body}")).assert_i64_eq("f", &[]), 1, "{body}");
    }
}

const QUEUE_SCRIPT: &str = r"
const QN = e.sal_rt_queue_new, QP = e.sal_rt_queue_push, QPOP = e.sal_rt_queue_pop, PK = e.sal_rt_queue_peek;
const QC = e.sal_rt_queue_clone, QD = e.sal_rt_queue_drop, QRC = e.sal_rt_queue_rc, QL = e.sal_rt_queue_len;
const PUU = e.sal_rt_queue_push_unique, POU = e.sal_rt_queue_pop_unique, QDD = e.sal_rt_queue_drop_direct;
const LA = e.__sal_rt_live_allocations;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const q = QN();
for (let i = 0n; i < 10n; i++) eq('push', QP(q, i * 7n), i + 1n);
for (let i = 0n; i < 4n; i++) eq('pop', QPOP(q), i * 7n);
for (let i = 10n; i < 20n; i++) QP(q, i * 7n);
eq('wrapped len', QL(q), 16n);
const c = QC(q);
eq('rc q', QRC(q), 2n);
eq('rc c', QRC(c), 2n);
eq('live 1 shared ring', LA(), 1n);
mustTrap('push_unique shared', () => PUU(q, 1n));
mustTrap('pop_unique shared', () => POU(c));
mustTrap('drop_direct shared', () => QDD(c));
eq('peek shared', PK(c), 28n);
eq('push detaches', QP(c, 999n), 17n);
eq('rc q after detach', QRC(q), 1n);
eq('rc c after detach', QRC(c), 1n);
eq('live 2 rings after detach', LA(), 2n);
for (let i = 4n; i < 20n; i++) eq('q order', QPOP(q), i * 7n);
mustTrap('empty pop', () => QPOP(q));
mustTrap('empty peek', () => PK(q));
eq('c untouched', QL(c), 17n);
eq('null len', QL(0n), 0n);
eq('null push', QP(0n, 1n), 0n);
eq('null drop', QD(0n), 0n);
eq('null rc', QRC(0n), 0n);
eq('null clone', QC(0n), 0n);
mustTrap('null pop', () => QPOP(0n));
mustTrap('null peek', () => PK(0n));
eq('drop q', QD(q), 1n);
mustTrap('stale push', () => QP(q, 1n));
mustTrap('stale drop', () => QD(q));
eq('pop_unique', POU(c), 28n);
eq('push_unique', PUU(c, 5n), 17n);
eq('drop_direct', QDD(c), 1n);
eq('live 0', LA(), 0n);
const s = QN();
const s2 = QC(s);
mustTrap('shared empty pop', () => QPOP(s2));
eq('trap never splits', QRC(s), 2n);
eq('drop s', QD(s), 1n);
eq('alias drop keeps the ring', LA(), 1n);
eq('alias survives', QRC(s2), 1n);
eq('drop s2', QD(s2), 1n);
eq('live 0 again', LA(), 0n);
";

const POOL_SCRIPT: &str = r"
const PN = e.sal_rt_pool_new, PB = e.sal_rt_pool_new_bounded, PA = e.sal_rt_pool_alloc, PG = e.sal_rt_pool_get;
const PS = e.sal_rt_pool_set, PF = e.sal_rt_pool_free, PL = e.sal_rt_pool_is_live, PLEN = e.sal_rt_pool_len;
const PC = e.sal_rt_pool_capacity, PD = e.sal_rt_pool_drop, LA = e.__sal_rt_live_allocations;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const p = PB(3n);
const a = PA(p, 10n);
eq('generation 4096, slot 0', a, 4096n << 24n);
const b = PA(p, 20n);
eq('generation 4097, slot 1', b, (4097n << 24n) | 1n);
eq('get a', PG(p, a), 10n);
eq('set b', PS(p, b, 21n), 1n);
eq('get b', PG(p, b), 21n);
eq('free a', PF(p, a), 1n);
eq('stale not live', PL(p, a), 0n);
mustTrap('stale get', () => PG(p, a));
eq('stale set', PS(p, a, 1n), 0n);
eq('stale free', PF(p, a), 0n);
const c = PA(p, 30n);
eq('slot 0 reused under a new generation', c, 4098n << 24n);
eq('reused get', PG(p, c), 30n);
const d = PA(p, 40n);
eq('fresh slot 2', d & 0xFFFFFFn, 2n);
eq('bounded pool full', PA(p, 50n), -1n);
eq('len 3', PLEN(p), 3n);
eq('capacity 3', PC(p), 3n);
eq('negative id', PL(p, -5n), 0n);
eq('out of range id', PL(p, 7n), 0n);
const q = PN();
eq('default capacity', PC(q), 65536n);
eq('foreign id', PL(q, c), 0n);
mustTrap('foreign get', () => PG(q, c));
for (let i = 0n; i < 100n; i++) eq('grown get', PG(q, PA(q, i)), i);
eq('q len', PLEN(q), 100n);
mustTrap('negative capacity', () => PB(-1n));
const z = PB(0n);
eq('zero capacity', PA(z, 1n), -1n);
eq('null alloc', PA(0n, 1n), -1n);
eq('null len', PLEN(0n), 0n);
eq('null set', PS(0n, a, 1n), 0n);
eq('null drop', PD(0n), 0n);
mustTrap('null get', () => PG(0n, a));
eq('live 3 pools', LA(), 3n);
eq('drop p', PD(p), 1n);
eq('drop q', PD(q), 1n);
eq('drop z', PD(z), 1n);
mustTrap('stale pool alloc', () => PA(p, 1n));
mustTrap('stale pool drop', () => PD(p));
eq('live 0', LA(), 0n);
";

#[test]
fn queue_helpers_ring_cow_direct_ops_and_live_count() {
    let helpers = [
        "sal_rt_queue_new", "sal_rt_queue_push", "sal_rt_queue_pop", "sal_rt_queue_peek", "sal_rt_queue_clone",
        "sal_rt_queue_drop", "sal_rt_queue_rc", "sal_rt_queue_len", "sal_rt_queue_push_unique", "sal_rt_queue_pop_unique",
        "sal_rt_queue_drop_direct", "__sal_rt_live_allocations",
    ];
    let bytes = compile_heap_probe_module(&helpers, 8).unwrap_or_else(|e| panic!("queue probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, QUEUE_SCRIPT);
    }
}

#[test]
fn pool_helpers_pack_ids_reject_stale_and_free_everything() {
    let helpers = [
        "sal_rt_pool_new", "sal_rt_pool_new_bounded", "sal_rt_pool_alloc", "sal_rt_pool_get", "sal_rt_pool_set",
        "sal_rt_pool_free", "sal_rt_pool_is_live", "sal_rt_pool_len", "sal_rt_pool_capacity", "sal_rt_pool_drop",
        "__sal_rt_live_allocations",
    ];
    let bytes = compile_heap_probe_module(&helpers, 8).unwrap_or_else(|e| panic!("pool probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, POOL_SCRIPT);
    }
}

/// Audit 2/2 LOW: `liveAllocations` counts queue rings, not aliases, on both backends: a clone
/// shares the one ring, a copy-on-write push adds the second, an alias drop frees nothing.
const QUEUE_LIVE_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function qLive(a: Int) returns Int\n  effects [alloc]\ndo\n  let base = sal_rt_live_allocations()\n\
  let q: Queue<Int> = queueNew()\n  queuePush(q, a)\n  let c = queueClone(q)\n\
  let shared = sal_rt_live_allocations() - base\n  queuePush(c, a + 1)\n\
  let split = sal_rt_live_allocations() - base\n  queueDrop(c)\n\
  let after = sal_rt_live_allocations() - base\n  let d = queueClone(q)\n  queueDrop(q)\n\
  let alias = sal_rt_live_allocations() - base\n\
  return shared * 1000 + split * 100 + after * 10 + alias + queueLength(d) * 10000\nend\n";

#[test]
fn queue_live_allocations_count_rings_like_jit() {
    assert_eq!(JitWasmPair::new(QUEUE_LIVE_SAL).assert_i64_eq("qLive", &[3]), 11_211);
}

/// Audit 2/2 HIGH-2: the inner pool of a multi-word pool (its box pointers) is unreachable from
/// the user-facing `sal_rt_pool_*` helpers: a forged handle naming it traps on every one of them,
/// and the words pool still reads its value back.
const INNER_POOL_SCRIPT: &str = r"
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const dv = () => new DataView(e.memory.buffer);
const w = e.sal_rt_pool_new_words(1n, -1n);
const buf = e.__sal_heap_alloc(16);
dv().setBigInt64(buf, 4242n, true);
const id = e.sal_rt_pool_alloc_words(w, buf, 0);
const inner = w - 1n;
if (e.__sal_handle_live(inner, -2) === 0) throw new Error('the forged handle must name the live inner pool');
mustTrap('read a box pointer', () => e.sal_rt_pool_get(inner, id));
mustTrap('overwrite a box pointer', () => e.sal_rt_pool_set(inner, id, 8n));
mustTrap('free an inner slot', () => e.sal_rt_pool_free(inner, id));
mustTrap('probe an inner slot', () => e.sal_rt_pool_is_live(inner, id));
mustTrap('alloc in the inner pool', () => e.sal_rt_pool_alloc(inner, 1n));
mustTrap('inner len', () => e.sal_rt_pool_len(inner));
mustTrap('inner capacity', () => e.sal_rt_pool_capacity(inner));
mustTrap('drop the inner pool', () => e.sal_rt_pool_drop(inner));
dv().setBigInt64(buf, 0n, true);
eq('words get', e.sal_rt_pool_get_words(w, id, buf), 1n);
eq('box intact', dv().getBigInt64(buf, true), 4242n);
const p = e.sal_rt_pool_new();
eq('user pools still work', e.sal_rt_pool_get(p, e.sal_rt_pool_alloc(p, 5n)), 5n);
eq('drop user pool', e.sal_rt_pool_drop(p), 1n);
eq('drop words pool', e.sal_rt_words_drop(w), 1n);
eq('live 0', e.__sal_rt_live_allocations(), 0n);
";

#[test]
fn words_pool_inner_pool_is_unreachable_from_user_pool_helpers() {
    let helpers = [
        "sal_rt_pool_new_words", "sal_rt_pool_alloc_words", "sal_rt_pool_get_words", "sal_rt_words_drop", "sal_rt_pool_new",
        "sal_rt_pool_alloc", "sal_rt_pool_get", "sal_rt_pool_set", "sal_rt_pool_free", "sal_rt_pool_is_live", "sal_rt_pool_len",
        "sal_rt_pool_capacity", "sal_rt_pool_drop", "__sal_heap_alloc", "__sal_handle_live", "__sal_rt_live_allocations",
    ];
    let bytes = compile_heap_probe_module(&helpers, 8).unwrap_or_else(|e| panic!("inner pool probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, INNER_POOL_SCRIPT);
    }
}
