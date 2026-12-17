//! Blind audit 1/2 regressions for the WebAssembly linear-memory heap core: realloc scrubbing,
//! the trap-time `Secret` heap scrub, tag-checked loader drops, overflow-safe `StrSlice` views,
//! retired `u32::MAX` handle slots, the `HeapCheck` upper bound, and immortal releases.

mod common;

use common::{check_sal, node_available, run_node_wasm};
use sal_native::compile_module_wasm;
use sal_native::wasm::compile_heap_probe_module;

/// `fill(n)` pushes `n` bytes of `0xA5` (growing 8 -> 16 -> 32 -> 64 -> 128 for `n = 100`).
const FILL_SAL: &str = "\
function fill(n: Int) returns Bytes\n  effects [alloc]\ndo\n\
  var b: Bytes = bytesNew()\n  var i = 0\n\
  while i < n\n    let len = bytesPush(b, 165 as UInt8)\n    i = i + 1\n  end\n  return b\nend\n";

/// A `Secret<Bytes>` that dies normally, one that is live when the call traps, and a plain
/// control that traps with the same bytes live.
const SECRET_SAL: &str = "\
function holdSecret(n: Int) returns Int\n  effects [alloc]\ndo\n  let k: Secret<Bytes> = secret(fill(n))\n  return 0\nend\n\
function trapWithSecret(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let k: Secret<Bytes> = secret(fill(n))\n  let probe: Bytes = bytesNew()\n  return bytesGet(probe, n) as Int\nend\n\
function trapWithPlain(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let k = fill(n)\n  let probe: Bytes = bytesNew()\n  return bytesGet(probe, n) as Int\nend\n";

/// Same as [`SECRET_SAL`]'s first function without `Secret`.
const PLAIN_SAL: &str = "function holdSecret(n: Int) returns Int\n  effects [alloc]\ndo\n  let k = fill(n)\n  return 0\nend\n";

/// JS helper: the longest run of `0xA5` bytes anywhere in linear memory.
const RUN_JS: &str = "\
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };\n\
const run = () => { const m = new Uint8Array(e.memory.buffer); let best = 0, cur = 0;\n\
  for (let i = 0; i < m.length; i++) { cur = m[i] === 0xA5 ? cur + 1 : 0; if (cur > best) best = cur; } return best; };\n";

/// Leading vector count of section `id` (0 when absent).
fn section_count(bytes: &[u8], id: u8) -> u32 {
    let mut pos = 8;
    while pos < bytes.len() {
        let sid = bytes[pos];
        pos += 1;
        let len = uleb(bytes, &mut pos) as usize;
        if sid == id {
            let mut at = pos;
            return uleb(bytes, &mut at);
        }
        pos += len;
    }
    0
}

fn uleb(bytes: &[u8], pos: &mut usize) -> u32 {
    let (mut val, mut shift) = (0u32, 0u32);
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return val;
        }
        shift += 7;
    }
}

#[test]
fn growing_secret_bytes_leaves_no_plaintext_in_linear_memory() {
    let art = compile_module_wasm(&check_sal(&format!("{FILL_SAL}{SECRET_SAL}"))).unwrap_or_else(|e| panic!("WASM: {e}"));
    if !node_available() {
        return;
    }
    let script = format!("{RUN_JS}eq('holdSecret', e.holdSecret(100n), 0n);\neq('no 0xA5 run after the drop', run(), 0);\n");
    run_node_wasm(&art.bytes, &script);
}

#[test]
fn a_trap_scrubs_live_secret_heap_buffers_but_not_plain_ones() {
    let art = compile_module_wasm(&check_sal(&format!("{FILL_SAL}{SECRET_SAL}"))).unwrap_or_else(|e| panic!("WASM: {e}"));
    if !node_available() {
        return;
    }
    let script = format!(
        "{RUN_JS}mustTrap('secret trap', () => e.trapWithSecret(100n));\neq('secret scrubbed at the trap', run(), 0);\n\
         mustTrap('plain trap', () => e.trapWithPlain(100n));\neq('plain bytes stay (the scan sees them)', run() >= 100, true);\n"
    );
    run_node_wasm(&art.bytes, &script);
}

#[test]
fn only_secret_heap_modules_link_the_trap_scrub() {
    let secret = compile_module_wasm(&check_sal(&format!("{FILL_SAL}{}", SECRET_SAL.split("function trapWithSecret").next().unwrap_or_default())))
        .unwrap_or_else(|e| panic!("WASM: {e}"));
    let plain = compile_module_wasm(&check_sal(&format!("{FILL_SAL}{PLAIN_SAL}"))).unwrap_or_else(|e| panic!("WASM: {e}"));
    // `sal_rt_secret_scrub_bytes` (the mark) and `__sal_heap_scrub_secrets` (the trap walk).
    assert_eq!(section_count(&secret.bytes, 3), section_count(&plain.bytes, 3) + 2, "secret module adds the mark and the walk");
    assert_eq!(section_count(&plain.bytes, 6), 10, "plain heap module: $sp, $top + 8 heap globals, nothing else");
}

const SCRUB_SCRIPT: &str = r"
const A = e.__sal_heap_alloc, N = e.__sal_handle_new, SL = e.__sal_handle_slot, S = e.__sal_heap_scrub_secrets;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const mk = (tag, aux) => { const p = A(24); new Uint8Array(e.memory.buffer).fill(0xA5, p, p + 24); return [N(tag, p, 24, 24, aux), p]; };
const zeroed = (p) => new Uint8Array(e.memory.buffer, p, 24).every((b) => b === 0);
const [, sStr] = mk(1, 1), [, sBytes] = mk(2, 1), [, sOwn] = mk(8, 1);
const [, pBytes] = mk(2, 0), [, list] = mk(3, 1), [lit, sLit] = mk(1, 1);
new DataView(e.memory.buffer).setUint32(SL(lit, 1) + 4, 0x40000000, true);
S();
eq('secret String zeroed', zeroed(sStr), true);
eq('secret Bytes zeroed', zeroed(sBytes), true);
eq('secret Own zeroed', zeroed(sOwn), true);
eq('plain Bytes kept', zeroed(pBytes), false);
eq('List aux bit is not a secret mark', zeroed(list), false);
eq('immortal literal kept', zeroed(sLit), false);
const [, late] = mk(2, 1);
mustTrap('negative alloc', () => A(-1));
eq('$trap_wipe ran the heap scrub', zeroed(late), true);
";

#[test]
fn heap_secret_scrub_walk_and_trap_hook_probe() {
    let helpers = ["__sal_heap_scrub_secrets", "__sal_heap_alloc", "__sal_handle_new", "__sal_handle_slot"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("scrub probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, SCRUB_SCRIPT);
    }
}

const JS_DROP_SCRIPT: &str = r"
const SN = e.__sal_js_str_new, BN = e.__sal_js_bytes_new, SD = e.__sal_js_str_drop, BD = e.__sal_js_bytes_drop;
const RC = e.__sal_handle_rc, N = e.__sal_handle_new;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const s = SN(4), b = BN(4), own = N(8, 0, 0, 0, 0);
BD(s);
eq('bytes drop of a String is a no-op', RC(s, 1), 1n);
SD(b);
eq('str drop of a Bytes is a no-op', RC(b, 2), 1n);
SD(own);
BD(own);
eq('loader drops never free an Own', RC(own, 8), 1n);
BD(999n);
SD(0n);
SD(s);
mustTrap('String freed by its own drop', () => RC(s, 1));
BD(b);
mustTrap('Bytes freed by its own drop', () => RC(b, 2));
";

#[test]
fn loader_drops_are_tag_checked_probe() {
    let helpers = ["__sal_js_str_new", "__sal_js_bytes_new", "__sal_js_str_drop", "__sal_js_bytes_drop", "__sal_handle_rc", "__sal_handle_new"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("js drop probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, JS_DROP_SCRIPT);
    }
}

const BOUNDS_SCRIPT: &str = r"
const SA = e.__sal_str_alloc, VE = e.__sal_str_view_eq, A = e.__sal_heap_alloc, C = e.__sal_heap_check;
const RC = e.__sal_handle_rc, REL = e.__sal_handle_release, SL = e.__sal_handle_slot;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const a = SA(4);
eq('in-bounds view', VE(a, 1n, 3n, a, 1n, 3n), 1n);
eq('whole string', VE(a, 0n, 4n, a, 0n, 4n), 1n);
mustTrap('end past len', () => VE(a, 2n, 3n, a, 0n, 3n));
mustTrap('start + len overflows i64', () => VE(a, 0x7FFFFFFFFFFFFFFFn, 1n, a, 0n, 1n));
mustTrap('negative len', () => VE(a, 0n, -1n, a, 0n, -1n));
mustTrap('negative start', () => VE(a, -1n, 1n, a, 0n, 1n));
const p = A(64);
eq('live block size', C(p), 64);
const dv = new DataView(e.memory.buffer);
dv.setUint32(p + 8, 0x7FFFFFF8, true);
dv.setUint32(p + 12, 0x5A1A110D, true);
mustTrap('forged header past $heap_bump', () => C(p + 16));
dv.setUint32(p + 8, 8, true);
eq('forged in-range header still passes the bound', C(p + 16), 8);
const lit = SA(2), at = SL(lit, 1);
dv.setUint32(at + 4, 0x40000000, true);
eq('immortal release is a no-op', REL(lit, 0n), 0n);
eq('immortal rc untouched', RC(lit, 1), 0x40000000n);
";

#[test]
fn view_bounds_heap_check_and_immortal_release_probe() {
    let helpers = ["__sal_str_alloc", "__sal_str_view_eq", "__sal_heap_alloc", "__sal_heap_check", "__sal_handle_rc", "__sal_handle_release", "__sal_handle_slot"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("bounds probe: {e}"));
    if node_available() {
        run_node_wasm(&bytes, BOUNDS_SCRIPT);
    }
}
