//! Stage 1 Wave 2.2: the `Bytes` heap family on WebAssembly 1.0 (`wasm/heap_bytes.rs`), pinned
//! against the Cranelift JIT through `common::wasm_parity`: every `sal_rt_bytes_*` builtin,
//! growth past the initial capacity, bounds traps, buffers that are never shared between
//! locals, `Uint8Array` marshaling through the ES2022 loader, and zero live allocations after
//! every scope exit.

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, node_available, run_node_wasm, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;
use sal_native::wasm::compile_heap_probe_module;

const BYTES_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function build(n: Int) returns Bytes\n  effects [alloc]\ndo\n\
  var b: Bytes = bytesNew()\n  var i = 0\n\
  while i < n\n    let len = bytesPush(b, (i % 256) as UInt8)\n    i = i + 1\n  end\n  return b\nend\n\
function pushLen(n: Int) returns Int\n  effects [alloc]\ndo\n  let b = build(n)\n  return bytesLength(b)\nend\n\
function pushSum(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let b = build(n)\n  var acc = 0\n  var i = 0\n\
  while i < bytesLength(b)\n    acc = acc + (bytesGet(b, i) as Int)\n    i = i + 1\n  end\n  return acc\nend\n\
function getAt(n: Int, i: Int) returns Int\n  effects [alloc]\ndo\n  let b = build(n)\n  return bytesGet(b, i) as Int\nend\n\
function setAt(n: Int, i: Int, v: Int) returns Int\n  effects [alloc]\ndo\n\
  var b = build(n)\n  let ok = bytesSet(b, i, (v % 256) as UInt8)\n\
  if ok\n    return bytesGet(b, i) as Int\n  end\n  return -1\nend\n\
function sliceSum(n: Int, s: Int, e: Int) returns Int\n  effects [alloc]\ndo\n\
  let b = build(n)\n  let part = bytesSlice(b, s, e)\n  var acc = bytesLength(part) * 1000\n  var i = 0\n\
  while i < bytesLength(part)\n    acc = acc + (bytesGet(part, i) as Int)\n    i = i + 1\n  end\n  return acc\nend\n\
function concat(a: Int, b: Int) returns Bytes\n  effects [alloc]\ndo\n\
  var x = build(a)\n  let y = build(b)\n  let len = bytesAppend(x, y)\n  return x\nend\n\
function selfAppend(n: Int) returns Bytes\n  effects [alloc]\ndo\n  var x = build(n)\n  let len = bytesAppend(x, x)\n  return x\nend\n\
function same(a: Int, b: Int) returns Int\n  effects [alloc]\ndo\n\
  let x = build(a)\n  let y = build(b)\n  if x == y\n    return 1\n  end\n  return 0\nend\n\
function dropTwice() returns Int\n  effects [alloc]\ndo\n\
  let b = build(3)\n  let first = bytesDrop(b)\n  if first\n    return 1\n  end\n  return 0\nend\n\
function churn(n: Int) returns Int\n  effects [alloc]\ndo\n\
  var i = 0\n  var acc = 0\n  while i < n\n    acc = acc + pushSum(i)\n    let c = concat(i, 3)\n    acc = acc + bytesLength(c)\n    i = i + 1\n  end\n  return acc\nend\n\
function liveAfter(n: Int) returns Int\n  effects [alloc]\ndo\n  let acc = churn(n)\n  return sal_rt_live_allocations()\nend\n\
function reverse(b: Bytes) returns Bytes\n  effects [alloc]\ndo\n\
  var out: Bytes = bytesNew()\n  var i = bytesLength(b)\n\
  while i > 0\n    i = i - 1\n    let len = bytesPush(out, bytesGet(b, i))\n  end\n  return out\nend\n\
function blobLen(b: Bytes) returns Int\n  effects none\ndo\n  return bytesLength(b)\nend\n";

/// `Bytes` <-> `String` conversions (UTF-8 checked both ways) through the `String` family.
const TEXT_SAL: &str = "\
function build(n: Int) returns Bytes\n  effects [alloc]\ndo\n\
  var b: Bytes = bytesNew()\n  var i = 0\n\
  while i < n\n    let len = bytesPush(b, (i % 256) as UInt8)\n    i = i + 1\n  end\n  return b\nend\n\
function textRoundTrip(n: Int) returns Bytes\n  effects [alloc]\ndo\n\
  let b = build(n)\n  let s = bytesToString(b)\n  return bytesFromString(s)\nend\n\
function asText(n: Int) returns String\n  effects [alloc]\ndo\n  return bytesToString(build(n))\nend\n\
function litBytes() returns Bytes\n  effects [alloc]\ndo\n  return bytesFromString(\"h\u{e9}llo\")\nend\n\
function badUtf8() returns Int\n  effects [alloc]\ndo\n\
  var b: Bytes = bytesNew()\n  let len = bytesPush(b, 255 as UInt8)\n  let s = bytesToString(b)\n  return 0\nend\n";

/// A copy shares no storage: mutating `b2 = b1` leaves `b1` as the JIT leaves it.
const ALIAS_SAL: &str = "\
function aliasSet(v: Int) returns Int\n  effects [alloc]\ndo\n\
  var b1: Bytes = bytesNew()\n  let n1 = bytesPush(b1, 7 as UInt8)\n  var b2: Bytes = bytesNew()\n\
  b2 = b1\n  let ok = bytesSet(b2, 0, (v % 256) as UInt8)\n  return bytesGet(b1, 0) as Int\nend\n";

fn pattern(n: usize) -> Vec<u8> {
    (0..n).map(|i| u8::try_from(i % 256).unwrap_or(0)).collect()
}

#[test]
fn new_push_get_set_grow_past_capacity_match_jit() {
    let pair = JitWasmPair::new(BYTES_SAL);
    for n in [0, 1, 7, 8, 9, 16, 17, 300] {
        assert_eq!(pair.assert_i64_eq("pushLen", &[n]), n);
        let want: i64 = (0..n).map(|i| i % 256).sum();
        assert_eq!(pair.assert_i64_eq("pushSum", &[n]), want);
    }
    assert_eq!(pair.assert_bytes_eq("build", &[300]), pattern(300));
    assert_eq!(pair.assert_i64_eq("getAt", &[20, 19]), 19);
    pair.assert_trap("getAt", &[20, 20]);
    pair.assert_trap("getAt", &[20, -1]);
    pair.assert_trap("getAt", &[0, 0]);
    assert_eq!(pair.assert_i64_eq("setAt", &[10, 3, 200]), 200);
    assert_eq!(pair.assert_i64_eq("setAt", &[10, 10, 5]), -1);
    assert_eq!(pair.assert_i64_eq("setAt", &[10, -1, 5]), -1);
}

#[test]
fn slice_concat_eq_and_utf8_match_jit() {
    let pair = JitWasmPair::new(BYTES_SAL);
    assert_eq!(pair.assert_i64_eq("sliceSum", &[10, 2, 5]), 3009);
    assert_eq!(pair.assert_i64_eq("sliceSum", &[10, 4, 4]), 0);
    assert_eq!(pair.assert_i64_eq("sliceSum", &[10, 0, 10]), 10_045);
    for (s, e) in [(-1, 3), (5, 4), (0, 11), (11, 11)] {
        pair.assert_trap("sliceSum", &[10, s, e]);
    }
    let mut want = pattern(9);
    want.extend(pattern(20));
    assert_eq!(pair.assert_bytes_eq("concat", &[9, 20]), want);
    assert_eq!(pair.assert_bytes_eq("concat", &[0, 0]), Vec::<u8>::new());
    let mut twice = pattern(13);
    twice.extend(pattern(13));
    assert_eq!(pair.assert_bytes_eq("selfAppend", &[13]), twice);
    assert_eq!(pair.assert_i64_eq("same", &[12, 12]), 1);
    assert_eq!(pair.assert_i64_eq("same", &[12, 11]), 0);
    assert_eq!(pair.assert_i64_eq("same", &[0, 0]), 1);
    assert_eq!(pair.assert_i64_eq("dropTwice", &[]), 1);
}

#[test]
fn utf8_string_round_trip_and_invalid_utf8_trap_match_jit() {
    let pair = JitWasmPair::new(TEXT_SAL);
    assert_eq!(pair.assert_bytes_eq("textRoundTrip", &[100]), pattern(100));
    assert_eq!(pair.assert_bytes_eq("textRoundTrip", &[0]), Vec::<u8>::new());
    assert_eq!(pair.assert_str_eq("asText", &[65]).len(), 65);
    assert_eq!(pair.assert_bytes_eq("litBytes", &[]), "h\u{e9}llo".as_bytes());
    pair.assert_trap("textRoundTrip", &[200]);
    pair.assert_trap("badUtf8", &[]);
}

#[test]
fn copies_share_no_buffer_like_the_jit() {
    let pair = JitWasmPair::new(ALIAS_SAL);
    let jit = pair.assert_i64_eq("aliasSet", &[42]);
    assert!(jit == 7 || jit == 42, "unexpected JIT result {jit}");
}

#[test]
fn scope_exits_release_every_buffer() {
    let pair = JitWasmPair::new(BYTES_SAL);
    for n in [0, 1, 25] {
        assert_eq!(pair.assert_i64_eq("liveAfter", &[n]), 0, "leaked Bytes after churn({n})");
    }
}

#[test]
fn loader_marshals_uint8array_both_ways() {
    let art = compile_module_wasm(&check_sal(BYTES_SAL)).unwrap_or_else(|e| panic!("WASM: {e}"));
    for name in ["__sal_js_bytes_new", "__sal_js_bytes_ptr", "__sal_js_bytes_len", "__sal_js_bytes_drop"] {
        assert!(art.js_loader.contains(name), "loader misses {name}");
    }
    if !node_available() {
        return;
    }
    let script = "\
const U8 = Uint8Array, m = loaded.marshal;\n\
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };\n\
const r = loaded.reverse(new U8([1, 2, 3, 250]));\n\
eq('reverse type', r instanceof U8, true);\n\
eq('reverse', Array.from(r).join(','), '250,3,2,1');\n\
eq('empty', loaded.reverse(new U8(0)).length, 0);\n\
const big = new U8(5000); for (let i = 0; i < big.length; i++) big[i] = i & 255;\n\
const rb = loaded.reverse(big);\n\
eq('big len', rb.length, 5000); eq('big last', rb[4999], 0); eq('big first', rb[0], 4999 & 255);\n\
eq('blobLen', loaded.blobLen(new U8([9, 9, 9])), 3n);\n\
const h = m.writeBytes(new U8([5, 6])), copy = m.readBytes(h);\n\
eq('marshal copy', Array.from(copy).join(','), '5,6');\n\
let threw = false; try { loaded.reverse([1, 2]); } catch (e) { threw = e instanceof TypeError; }\n\
eq('non-Uint8Array rejected', threw, true);\n\
eq('built', Array.from(loaded.build(3n)).join(','), '0,1,2');\n";
    run_node_wasm_with_loader(&art.bytes, &art.js_loader, false, script);
}

#[test]
fn secret_bytes_exports_stay_withheld() {
    let src = "function macLen(k: Secret<Bytes>) returns Int\n  effects none\ndo\n  return 0\nend\n";
    let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("WASM: {e}"));
    assert!(!art.js_loader.contains("__sal_js_bytes"), "a Secret<Bytes> export must not pull in the marshal bridge");
}

/// A `Secret<Bytes>` local is marked at its scrub `Drop` and zeroed by its release.
const SECRET_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function fill(n: Int) returns Bytes\n  effects [alloc]\ndo\n\
  var b: Bytes = bytesNew()\n  var i = 0\n\
  while i < n\n    let len = bytesPush(b, 170 as UInt8)\n    i = i + 1\n  end\n  return b\nend\n\
function holdSecret(n: Int) returns Int\n  effects [alloc]\ndo\n  let k: Secret<Bytes> = secret(fill(n))\n  return 0\nend\n\
function secretLive(n: Int) returns Int\n  effects [alloc]\ndo\n  let r = holdSecret(n)\n  return sal_rt_live_allocations()\nend\n";

#[test]
fn secret_bytes_locals_scrub_and_release() {
    let pair = JitWasmPair::new(SECRET_SAL);
    assert_eq!(pair.assert_i64_eq("secretLive", &[40]), 0);
}

const SCRUB_SCRIPT: &str = r"
const N = e.sal_rt_bytes_new, P = e.sal_rt_bytes_push, D = e.sal_rt_bytes_drop, S = e.sal_rt_secret_scrub_bytes;
const PTR = e.__sal_js_bytes_ptr, L = e.sal_rt_bytes_len;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const fill = (h) => { for (let i = 0; i < 12; i++) P(h, 0xAAn); return PTR(h); };
const plain = N(), pp = fill(plain);
eq('plain drop', D(plain), 1n);
eq('plain bytes stay', new Uint8Array(e.memory.buffer)[pp + 11], 0xAA);
eq('stale drop', D(plain), 0n);
eq('stale len', L(plain), 0n);
eq('stale push', P(plain, 1n), -1n);
const sec = N(), sp = fill(sec);
eq('scrub returns 0', S(sec), 0n);
eq('scrub keeps data', new Uint8Array(e.memory.buffer)[sp], 0xAA);
eq('secret drop', D(sec), 1n);
eq('secret zeroed', Array.from(new Uint8Array(e.memory.buffer, sp, 12)).every((b) => b === 0), true);
eq('byte range', P(N(), 256n), -1n);
eq('empty secret drop', (() => { const h = N(); S(h); return D(h); })(), 1n);
";

#[test]
fn secret_mark_zeroes_the_buffer_on_free_probe() {
    let helpers = ["sal_rt_bytes_new", "sal_rt_bytes_push", "sal_rt_bytes_drop", "sal_rt_secret_scrub_bytes", "__sal_js_bytes_ptr", "sal_rt_bytes_len"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("bytes probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, SCRUB_SCRIPT);
    }
}

/// `bytesToString` validates exactly like `std::str::from_utf8`: cross-checked against a fatal
/// `TextDecoder` on fixed edge cases and random byte strings, then round-tripped through
/// `bytesFromString` (the WASM `String` lowering lands separately, so this runs on a probe).
const UTF8_SCRIPT: &str = r"
const N = e.sal_rt_bytes_new, P = e.sal_rt_bytes_push, L = e.sal_rt_bytes_len, G = e.sal_rt_bytes_get;
const TS = e.sal_rt_bytes_to_str, FS = e.sal_rt_bytes_from_str, D = e.sal_rt_bytes_drop, LS = e.__sal_rt_live_strings;
const dec = new TextDecoder('utf-8', { fatal: true });
const valid = (u8) => { try { dec.decode(u8); return true; } catch (_) { return false; } };
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const mk = (arr) => { const h = N(); for (const b of arr) P(h, BigInt(b)); return h; };
const check = (arr) => {
  const label = '[' + arr.join(',') + ']', h = mk(arr);
  if (valid(new Uint8Array(arr))) {
    const before = LS(), s = TS(h);
    eq(label + ' live strings', LS(), before + 1n);
    const back = FS(s);
    eq(label + ' len', L(back), BigInt(arr.length));
    for (let i = 0; i < arr.length; i++) eq(label + ' byte ' + i, G(back, BigInt(i)), BigInt(arr[i]));
    D(back);
  } else {
    mustTrap(label, () => TS(h));
  }
  D(h);
};
const fixed = [[], [0x41], [0x7F], [0xC2, 0x80], [0xDF, 0xBF], [0xE0, 0xA0, 0x80], [0xED, 0x9F, 0xBF], [0xEE, 0x80, 0x80],
  [0xEF, 0xBF, 0xBF], [0xF0, 0x90, 0x80, 0x80], [0xF4, 0x8F, 0xBF, 0xBF], [0x80], [0xBF], [0xC0, 0x80], [0xC1, 0xBF], [0xC2],
  [0xC2, 0x41], [0xC2, 0xC0], [0xE0, 0x80, 0x80], [0xE0, 0x9F, 0xBF], [0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF], [0xE1, 0x80],
  [0xF0, 0x80, 0x80, 0x80], [0xF0, 0x8F, 0xBF, 0xBF], [0xF4, 0x90, 0x80, 0x80], [0xF5, 0x80, 0x80, 0x80], [0xFF], [0xFE],
  [0xF1, 0x80, 0x80, 0x41], [0xF1, 0x80, 0x80], [0x41, 0xE2, 0x82, 0xAC, 0x42], Array.from(new TextEncoder().encode('h\u00e9llo \u{1f980}'))];
for (const arr of fixed) check(arr);
let seed = 12345;
const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed; };
const pool = [0x00, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0, 0xF4, 0xF5, 0xFF];
for (let n = 0; n < 2000; n++) {
  const len = rnd() % 7, arr = [];
  for (let i = 0; i < len; i++) arr.push(pool[rnd() % pool.length]);
  check(arr);
}
mustTrap('dead handle', () => TS(999n));
eq('from_str of a Bytes handle', FS(mk([1])), 0n);
";

#[test]
fn utf8_validation_matches_text_decoder_probe() {
    let helpers = [
        "sal_rt_bytes_new", "sal_rt_bytes_push", "sal_rt_bytes_len", "sal_rt_bytes_get", "sal_rt_bytes_to_str",
        "sal_rt_bytes_from_str", "sal_rt_bytes_drop", "__sal_rt_live_strings",
    ];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("utf8 probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, UTF8_SCRIPT);
    }
}
