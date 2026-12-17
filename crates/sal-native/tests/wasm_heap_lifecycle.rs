//! WASM Heap Wave 3.1: the unified, tag-dispatched scope-exit release (`sal_rt_handle_release`)
//! on the WebAssembly 1.0 linear-memory heap, `Secret<String>` zeroization, and `Decimal` + heap
//! `sal_rt_live_allocations` reconciliation, pinned against the Cranelift JIT (`common::wasm_parity`).
//!
//! No `FAMILIES_SAL` fixture calls an explicit `*Drop`: every handle is released by the native
//! scope-exit pass, so a family whose release were still a no-op would leak and fail
//! `liveAfter == 0`. The ABA fixtures pin generational handles (Wave 3.3B): a scope release of an
//! explicitly dropped handle whose slot was reused must not free the slot's new owner.

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, encode_hex, lock_and_reset, node_available, run_node_stdin, run_node_wasm};
use sal_native::compile_module_wasm;
use sal_native::runtime::sal_rt_live_strings;
use sal_native::wasm::compile_heap_probe_module;

/// One function per family; each `clone*` drops the original at an inner scope exit while the
/// clone stays live, then appends to and reads back the clone (copy-on-write isolation).
const FAMILIES_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function cloneList(n: Int) returns Int\n  effects [alloc]\ndo\n  var keep: List<Int> = listNew()\n  if n >= 0\n\
    let l1: List<Int> = listNew()\n    for i in 0..n\n      listPush(l1, i * 3 + 1)\n    end\n\
    keep = listClone(l1)\n    listPush(l1, 1000)\n  end\n  listPush(keep, 7)\n  var acc = listLength(keep) * 100000\n\
  for i in 0..listLength(keep)\n    acc = acc + listGet(keep, i)\n  end\n  return acc\nend\n\
function aliasList(n: Int) returns Int\n  effects [alloc]\ndo\n  let l1: List<Int> = listNew()\n\
  for i in 0..n\n    listPush(l1, i)\n  end\n  let l2 = l1\n  listPush(l2, 5)\n  return listLength(l1) * 1000 + listLength(l2)\nend\n\
function cloneMap(n: Int) returns Int\n  effects [alloc]\ndo\n  var keep: Map<Int, Int> = mapNew()\n  if n >= 0\n\
    let m1: Map<Int, Int> = mapNew()\n    for i in 0..n\n      mapSet(m1, i, i * 2)\n    end\n\
    keep = mapClone(m1)\n    mapSet(m1, 0, 99)\n  end\n  mapSet(keep, n, 5)\n  var acc = mapLength(keep) * 100000\n\
  for i in 0..n\n    acc = acc + mapGet(keep, i)\n  end\n  return acc\nend\n\
function cloneSet(n: Int) returns Int\n  effects [alloc]\ndo\n  var keep: Set<Int> = setNew()\n  if n >= 0\n\
    let s1: Set<Int> = setNew()\n    for i in 0..n\n      setInsert(s1, i * 5)\n    end\n\
    keep = setClone(s1)\n    setInsert(s1, 7777)\n  end\n  setInsert(keep, 1)\n  return setLength(keep)\nend\n\
function cloneQueue(n: Int) returns Int\n  effects [alloc]\ndo\n  var keep: Queue<Int> = queueNew()\n  if n >= 0\n\
    let q1: Queue<Int> = queueNew()\n    for i in 0..n\n      queuePush(q1, i + 10)\n    end\n\
    keep = queueClone(q1)\n    queuePush(q1, 500)\n  end\n  queuePush(keep, 3)\n  var acc = queueLength(keep) * 100000\n\
  while queueLength(keep) > 0\n    acc = acc + queuePop(keep)\n  end\n  return acc\nend\n\
function holdPool(n: Int) returns Int\n  effects [alloc]\ndo\n  let p: Pool<Int> = poolNew()\n  var acc = 0\n\
  for i in 0..n\n    let id = poolAlloc(p, i * 4)\n    acc = acc + poolGet(p, id)\n  end\n  return acc + poolLength(p)\nend\n\
function holdOwn(n: Int) returns Int\n  effects [alloc]\ndo\n  let o = own(n * 3)\n  let _ = o\n  return n\nend\n\
function holdBytes(n: Int) returns Int\n  effects [alloc]\ndo\n  var b: Bytes = bytesNew()\n\
  for i in 0..n\n    let len = bytesPush(b, (i % 256) as UInt8)\n  end\n  let c = b\n  return bytesLength(c)\nend\n\
function liveAfter(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let a = cloneList(n) + aliasList(n) + cloneMap(n) + cloneSet(n)\n\
  let b = cloneQueue(n) + holdPool(n) + holdOwn(n) + holdBytes(n)\n  return sal_rt_live_allocations()\nend\n";

#[test]
fn scope_exits_release_every_family_without_explicit_drops() {
    let pair = JitWasmPair::new(FAMILIES_SAL);
    for n in [0, 1, 5, 40] {
        for f in ["cloneList", "aliasList", "cloneMap", "cloneSet", "cloneQueue", "holdPool", "holdOwn", "holdBytes"] {
            pair.assert_i64_eq(f, &[n]);
        }
        assert_eq!(pair.assert_i64_eq("liveAfter", &[n]), 0, "leaked handles after liveAfter({n})");
    }
    // The clone survives its source's release uncorrupted: 5 elements + 7, sum 3 * 10 + 5 + 7.
    assert_eq!(pair.assert_i64_eq("cloneList", &[5]), 6 * 100_000 + 35 + 7);
    assert_eq!(pair.assert_i64_eq("cloneQueue", &[2]), 3 * 100_000 + 10 + 11 + 3);
}

/// `String`s count in `$live_strings`; literals stay interned (the JIT keeps them too).
const STR_SAL: &str = "\
function strClone(n: Int) returns Int\n  effects [alloc]\ndo\n  var keep = \"\"\n  if n >= 0\n\
    let s1 = stringConcat(\"ab\", \"cd\")\n    keep = s1\n  end\n  let t = stringConcat(keep, \"x\")\n  return stringLength(t) + n\nend\n\
function strLoop(n: Int) returns Int\n  effects [alloc]\ndo\n  var acc = \"\"\n\
  for i in 0..n\n    acc = stringConcat(acc, \"z\")\n  end\n  return stringLength(acc)\nend\n";

/// `$live_strings` of a fresh WASM instance after `fn_name(args)`, or `None` without Node.js.
fn wasm_live_strings(src: &str, fn_name: &str, args: &[i64]) -> Option<i64> {
    if !node_available() {
        return None;
    }
    let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("WASM: {e}"));
    let call_args = args.iter().map(|a| format!("{a}n")).collect::<Vec<_>>().join(", ");
    let js = format!(
        "const fs = require('fs');\n\
         const bytes = Uint8Array.from(Buffer.from(fs.readFileSync(0, 'utf8').trim(), 'hex'));\n\
         WebAssembly.instantiate(bytes, {{}}).then(({{ instance }}) => {{\n\
           const e = instance.exports;\n\
           e[{fn_name:?}]({call_args});\n\
           console.log('LIVE ' + e.__sal_rt_live_strings());\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let out = run_node_stdin(&js, &encode_hex(&art.bytes), "WASM live strings");
    let line = out.lines().find_map(|l| l.strip_prefix("LIVE ")).unwrap_or_else(|| panic!("no LIVE line: {out}"));
    Some(line.trim().parse().unwrap_or_else(|e| panic!("bad LIVE {line}: {e}")))
}

#[test]
fn string_scope_exits_keep_live_strings_at_jit_level() {
    let pair = JitWasmPair::new(STR_SAL);
    for (name, n) in [("strClone", 0), ("strClone", 3), ("strLoop", 0), ("strLoop", 25)] {
        pair.assert_i64_eq(name, &[n]);
        let jit = {
            let _guard = lock_and_reset();
            pair.jit.call_i64(name, &[n]).unwrap_or_else(|e| panic!("JIT {name}: {e}"));
            sal_rt_live_strings()
        };
        if let Some(wasm) = wasm_live_strings(STR_SAL, name, &[n]) {
            assert_eq!(wasm, jit, "live strings after {name}({n})");
        }
    }
}

/// A dynamic `Secret<String>` (only ever on the heap: its literal halves are not adjacent in
/// `rodata`) and a plain positive control.
const SECRET_SAL: &str = "\
function holdSecret(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let k: Secret<String> = secret(stringConcat(\"Zq9-\", \"s3cr3t-T0k3n\"))\n  return n\nend\n\
function holdPlain(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let k = stringConcat(\"Zq9-\", \"pl41n-T0k3n\")\n  return n + stringLength(k) * 0\nend\n";

const SECRET_SCRIPT: &str = r"
const find = (s) => Buffer.from(e.memory.buffer).indexOf(Buffer.from(s, 'utf8'));
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
eq('secret result', e.holdSecret(4n), 4n);
eq('secret bytes zeroed', find('Zq9-s3cr3t-T0k3n'), -1);
eq('live strings: interned literals only', e.__sal_rt_live_strings(), 2n);
eq('plain result', e.holdPlain(4n), 4n);
if (find('Zq9-pl41n-T0k3n') < 0) throw new Error('positive control: freed plain bytes must stay readable');
";

#[test]
fn secret_string_drops_zero_their_heap_bytes() {
    let pair = JitWasmPair::new(SECRET_SAL);
    assert_eq!(pair.assert_i64_eq("holdSecret", &[4]), 4);
    assert_eq!(pair.assert_i64_eq("holdPlain", &[4]), 4);
    let art = compile_module_wasm(&check_sal(SECRET_SAL)).unwrap_or_else(|e| panic!("WASM: {e}"));
    if node_available() {
        run_node_wasm(&art.bytes, SECRET_SCRIPT);
    }
    let export = "function keyLen(k: Secret<String>) returns Int\n  effects none\ndo\n  return 0\nend\n";
    let art = compile_module_wasm(&check_sal(export)).unwrap_or_else(|e| panic!("WASM: {e}"));
    assert!(!art.js_loader.contains("__sal_js_str"), "a Secret<String> export stays withheld from JS");
}

/// `Decimal` host imports and linear-memory containers in one module; a `Decimal` overflow still
/// traps (the host flag is checked after every `Decimal` import, heap helpers trap in place).
const MIXED_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function mixed(n: Int) returns Int\n  effects [alloc]\ndo\n  let l: List<Int> = listNew()\n  let m: Map<Int, Int> = mapNew()\n\
  var total: Decimal = 0.0\n  for i in 0..n\n    listPush(l, i)\n    mapSet(m, i, i * 2)\n    total = total + (i as Decimal) * 0.5\n  end\n\
  let s = stringConcat(\"n=\", \"x\")\n\
  return (total * 2.0) as Int + listLength(l) * 1000 + mapLength(m) * 1000000 + stringLength(s) * 1000000000\nend\n\
function mixedLive(n: Int) returns Int\n  effects [alloc]\ndo\n  let l: List<Int> = listNew()\n  listPush(l, n)\n\
  let d: Decimal = n as Decimal\n  let e: Decimal = d + 1.5\n  return sal_rt_live_allocations() + (e as Int) * 0\nend\n\
function mixedAfter(n: Int) returns Int\n  effects [alloc]\ndo\n  let r = mixed(n)\n  return sal_rt_live_allocations()\nend\n\
function decOverflow(n: Int) returns Int\n  effects [alloc]\ndo\n  let l: List<Int> = listNew()\n  listPush(l, n)\n\
  let a: Decimal = 1000000000000000000\n  return (a * a) as Int + listLength(l)\nend\n";

#[test]
fn decimal_and_heap_counters_reconcile_like_jit() {
    let pair = JitWasmPair::new(MIXED_SAL);
    for n in [0, 1, 7, 30] {
        pair.assert_i64_eq("mixed", &[n]);
        pair.assert_i64_eq("mixedLive", &[n]);
        assert_eq!(pair.assert_i64_eq("mixedAfter", &[n]), 0, "leaks after mixed({n})");
    }
    assert_eq!(pair.assert_i64_eq("mixed", &[4]), 6 + 4_000 + 4_000_000 + 3_000_000_000);
    pair.assert_trap("decOverflow", &[1]);
}

/// Defined-function count of a WebAssembly binary (Section 3).
fn defined_fns(bytes: &[u8]) -> u32 {
    let uleb = |pos: &mut usize| {
        let (mut out, mut shift) = (0u32, 0u32);
        loop {
            let b = bytes[*pos];
            *pos += 1;
            out |= u32::from(b & 0x7F) << shift;
            if b & 0x80 == 0 {
                return out;
            }
            shift += 7;
        }
    };
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = usize::try_from(uleb(&mut pos)).unwrap_or(usize::MAX);
        if id == 3 {
            return uleb(&mut pos);
        }
        pos += len;
    }
    0
}

/// The release links only the drops of families the module already holds: with the `String`
/// family alone it adds exactly one function over `HandleRelease`, and a `Pool` pulls its drop.
#[test]
fn release_dispatch_is_lazy_per_family() {
    let probe = |helpers: &[&str]| defined_fns(&compile_heap_probe_module(helpers, 4).unwrap_or_else(|e| panic!("probe {helpers:?}: {e}")));
    let base = probe(&["__sal_handle_release", "sal_rt_str_concat"]);
    assert_eq!(probe(&["sal_rt_handle_release", "sal_rt_str_concat"]), base + 1, "String-only release pulls no other family");
    let pool = probe(&["__sal_handle_release", "sal_rt_str_concat", "sal_rt_pool_new"]);
    assert!(probe(&["sal_rt_handle_release", "sal_rt_str_concat", "sal_rt_pool_new"]) >= pool + 2, "a Pool module links pool drop");
}

const RELEASE_SCRIPT: &str = r"
const R = e.sal_rt_handle_release, N = e.sal_rt_pool_new, A = e.sal_rt_pool_alloc, LA = e.__sal_rt_live_allocations;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
eq('null', R(0n, 0n), 0n);
eq('negative', R(-3n, 0n), 0n);
eq('out of range', R(999n, 0n), 0n);
const p = N();
A(p, 5n);
eq('one pool live', LA(), 1n);
eq('keep', R(p, p), 0n);
eq('released', R(p, 0n), 1n);
eq('pool freed', LA(), 0n);
eq('stale is silent', R(p, 0n), 0n);
";

#[test]
fn release_keeps_native_no_op_semantics_probe() {
    let helpers = ["sal_rt_handle_release", "sal_rt_pool_new", "sal_rt_pool_alloc", "__sal_rt_live_allocations"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("release probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, RELEASE_SCRIPT);
    }
}

/// ABA: `a` is dropped explicitly, `keep = listNew()` reuses its slot (LIFO), and the scope exit
/// of the `if` still releases `a`: with bare slot ids that freed `keep`.
const ABA_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function abaList(n: Int) returns Int\n  effects [alloc]\ndo\n  var keep: List<Int> = listNew()\n  if n >= 0\n\
    let a: List<Int> = listNew()\n    listPush(a, 1)\n    listDrop(a)\n    keep = listNew()\n  end\n\
  for i in 0..n\n    listPush(keep, i + 1)\n  end\n  var acc = listLength(keep) * 1000\n\
  for i in 0..listLength(keep)\n    acc = acc + listGet(keep, i)\n  end\n  return acc\nend\n\
function abaLive(n: Int) returns Int\n  effects [alloc]\ndo\n  let r = abaList(n)\n  return sal_rt_live_allocations()\nend\n";

#[test]
fn explicit_drop_then_slot_reuse_survives_stale_scope_release() {
    let pair = JitWasmPair::new(ABA_SAL);
    for n in [0, 1, 6] {
        assert_eq!(pair.assert_i64_eq("abaList", &[n]), n * 1000 + n * (n + 1) / 2, "abaList({n})");
        assert_eq!(pair.assert_i64_eq("abaLive", &[n]), 0, "leaks after abaList({n})");
    }
}

const ABA_SCRIPT: &str = r"
const R = e.sal_rt_handle_release, NEW = e.__sal_list_new, DROP = e.__sal_list_drop, PUSH = e.__sal_list_push;
const LEN = e.__sal_list_len, AT = e.__sal_list_elem_ptr, LA = e.__sal_rt_live_allocations;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const low = (h) => h & 0xFFFFFFFFn, gen = (h) => BigInt.asUintN(64, h) >> 32n;
const h1 = NEW(3, 1);
eq('h1 push', PUSH(h1, 11n), 1n);
eq('fresh generation', gen(h1), 1n);
eq('explicit drop', DROP(h1), 1n);
const h2 = NEW(3, 1);
eq('h2 reuses the slot', low(h2), low(h1));
eq('h2 is the next generation', gen(h2), gen(h1) + 1n);
if (h1 === h2) throw new Error('ABA: the reused handle equals the stale one');
eq('h2 push', PUSH(h2, 22n), 1n);
eq('stale scope release is a silent no-op', R(h1, 0n), 0n);
eq('h2 still live', LA(), 1n);
eq('h2 length intact', LEN(h2), 1n);
eq('h2 element intact', new DataView(e.memory.buffer).getBigInt64(AT(h2, 0n), true), 22n);
mustTrap('stale listGet', () => AT(h1, 0n));
mustTrap('stale listLength', () => LEN(h1));
mustTrap('stale listPush', () => PUSH(h1, 1n));
mustTrap('stale listDrop', () => DROP(h1));
eq('h2 released', R(h2, 0n), 1n);
eq('nothing leaked', LA(), 0n);
eq('double release is silent', R(h2, 0n), 0n);
";

#[test]
fn stale_generation_release_and_access_probe() {
    let helpers = ["sal_rt_handle_release", "__sal_list_new", "__sal_list_drop", "__sal_list_push", "__sal_list_len", "__sal_list_elem_ptr", "__sal_rt_live_allocations"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("ABA probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, ABA_SCRIPT);
    }
}
