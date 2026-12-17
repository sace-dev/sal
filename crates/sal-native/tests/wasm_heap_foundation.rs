//! Stage 1 Wave 1A: the lazily emitted WebAssembly linear-memory heap (allocator, COW handle
//! table, sticky runtime flags) and the zero-alloc invariant of modules that never use it.

mod common;

use common::{check_sal, node_available, run_node_wasm};
use sal_native::compile_module_wasm;
use sal_native::wasm::compile_heap_probe_module;

/// `(id, payload)` of every section.
fn sections(bytes: &[u8]) -> Vec<(u8, &[u8])> {
    let mut out = Vec::new();
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = uleb(bytes, &mut pos) as usize;
        out.push((id, &bytes[pos..pos + len]));
        pos += len;
    }
    out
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

/// Leading vector count of section `id` (0 when absent).
fn section_count(bytes: &[u8], id: u8) -> u32 {
    sections(bytes).into_iter().find(|(s, _)| *s == id).map_or(0, |(_, p)| uleb(p, &mut 0))
}

fn initial_pages(bytes: &[u8]) -> u32 {
    let (_, p) = sections(bytes).into_iter().find(|(s, _)| *s == 5).expect("memory section");
    assert_eq!(p[1], 0x00, "min-only memory limits");
    uleb(p, &mut 2)
}

/// FNV-1a 64 of the module bytes.
fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3))
}

const ZERO_ALLOC: [(&str, &str); 3] = [
    ("scalar", "function addOne(x: Int) returns Int\n  return x + 1\nend\n"),
    ("rodata", "function lut(i: Int32) returns Int32\n  requires i >= 0 and i < 4\n  let table: Array<Int32, 4> = [10, 20, 30, 40]\n  return arrayGet(table, i)\nend\n"),
    ("checked", "function mul3(a: Int32, b: Int32) returns Int32\n  return a * b + 3\nend\n"),
];

/// `(len, fnv)` of each [`ZERO_ALLOC`] module, captured on `main` before the heap existed.
const BASELINE: [(usize, u64); 3] = [(314, 0xf44e_8d2e_09ea_e5ce), (372, 0x8032_96ed_bfda_591a), (346, 0xf1a9_3d5c_fca9_1ca6)];

#[test]
fn zero_alloc_modules_are_byte_identical_and_heap_free() {
    for ((label, src), (len, hash)) in ZERO_ALLOC.iter().zip(BASELINE) {
        let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert_eq!(section_count(&art.bytes, 6), 2, "{label}: only $sp and $top globals");
        assert!(!art.js_loader.contains("4294967295"), "{label}: no heap guard in the loader");
        assert_eq!((art.bytes.len(), fnv(&art.bytes)), (len, hash), "{label}: zero-alloc bytes changed");
    }
}

#[test]
fn heap_helpers_resolve_transitively_with_heap_globals() {
    let empty = compile_heap_probe_module(&[], 4).expect("empty probe");
    assert_eq!(section_count(&empty, 6), 2, "no helper, no heap global");
    assert_eq!(section_count(&empty, 3), 6, "frame helpers only");
    let realloc = compile_heap_probe_module(&["__sal_heap_realloc"], 4).expect("realloc probe");
    assert_eq!(section_count(&realloc, 6), 10, "$sp, $top + 8 heap globals");
    // realloc -> alloc, check, memcopy, zero_free -> free; alloc -> take_free, bump_alloc, zero.
    assert_eq!(section_count(&realloc, 3), 6 + 9, "frame helpers + 9 heap helpers");
    assert_eq!(section_count(&realloc, 7), 2, "memory + the requested helper");
    assert_eq!(initial_pages(&realloc), 2, "heap_base 65_536 + 4 KiB slack");
    assert!(compile_heap_probe_module(&["__sal_nope"], 4).is_err());
    assert!(compile_heap_probe_module(&["__sal_heap_alloc"], 1).is_err());
}

const ALLOC_SCRIPT: &str = r"
const A = e.__sal_heap_alloc, R = e.__sal_heap_realloc, F = e.__sal_heap_free;
const mem = () => new Uint8Array(e.memory.buffer);
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
// The first allocation carves the 64-byte class-head table at `heap_base + 8`.
const p = A(10);
eq('first block (16-byte class)', p, 65616);
let m = mem();
for (let i = 0; i < 10; i++) m[p + i] = i + 1;
const q = R(p, 40);
eq('realloc moves (64-byte class)', q, 65640);
m = mem();
for (let i = 0; i < 10; i++) eq('preserved ' + i, m[q + i], i + 1);
for (let i = 10; i < 40; i++) eq('zeroed ' + i, m[q + i], 0);
const r = A(16);
eq('reuses freed block', r, p);
for (let i = 0; i < 16; i++) eq('reuse zeroed ' + i, mem()[r + i], 0);
F(r);
F(q);
mustTrap('double free', () => F(q));
mustTrap('interior pointer', () => F(q + 8));
mustTrap('below heap', () => F(8));
mustTrap('beyond bump', () => F(200000));
eq('same class reuses', A(33), q);
F(q);
const s = A(8);
eq('no split: an empty class bumps', s, 65712);
const t = A(24);
eq('32-byte class bumps', t, 65728);
m = mem();
for (let i = 0; i < 8; i++) m[t + i] = i + 1;
e.__sal_heap_memcopy(t + 2, t, 6);
eq('memmove', Array.from(mem().slice(t, t + 8)).join(','), '1,2,1,2,3,4,5,6');
eq('memeq same', e.__sal_heap_memeq(t, t, 8), 1);
eq('memeq diff', e.__sal_heap_memeq(t, t + 1, 4), 0);
eq('initial pages', e.memory.buffer.byteLength, 2 * 65536);
const big = A(100000);
eq('large request bumps (exact size)', big, 65768);
eq('grew to 3 pages', e.memory.buffer.byteLength, 3 * 65536);
eq('grown bytes zero', mem()[big + 99999], 0);
mustTrap('oom past max pages', () => A(200000));
mustTrap('negative size', () => A(-1));
mustTrap('oversized', () => A(0x7fff0001));
eq('fills to max pages', A(262144 - 165768 - 8) > 0, true);
eq('4 pages', e.memory.buffer.byteLength, 4 * 65536);
eq('free list after traps', A(16), r);
mustTrap('oom at max pages', () => A(8));
e.__sal_heap_zero_free(t);
eq('zero_free scrubs', Array.from(mem().slice(t, t + 8)).join(','), '0,0,0,0,0,0,0,0');
";

#[test]
fn heap_alloc_realloc_free_grow_and_oom_trap_live() {
    let helpers = ["__sal_heap_alloc", "__sal_heap_realloc", "__sal_heap_free", "__sal_heap_zero_free", "__sal_heap_memcopy", "__sal_heap_memeq"];
    let bytes = compile_heap_probe_module(&helpers, 4).expect("alloc probe");
    if node_available() {
        run_node_wasm(&bytes, ALLOC_SCRIPT);
    }
}

const HANDLE_SCRIPT: &str = r"
const A = e.__sal_heap_alloc, N = e.__sal_handle_new, I = e.__sal_handle_inc, RC = e.__sal_handle_rc;
const REL = e.__sal_handle_release, LA = e.__sal_rt_live_allocations, LS = e.__sal_rt_live_strings;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const G = (gen, idx) => BigInt.asIntN(64, (BigInt(gen) << 32n) | BigInt(idx));
const buf = A(32);
const h = N(3, buf, 0, 32, 0);
eq('first handle is (gen 1, slot 1)', h, G(1, 1));
eq('live after new', LA(), 1n);
eq('inc returns h', I(h, 3), h);
eq('rc 2', RC(h, 3), 2n);
eq('rc any tag', RC(h, -1), 2n);
mustTrap('wrong tag', () => RC(h, 2));
mustTrap('null handle', () => RC(0n, 3));
mustTrap('out of range', () => RC(99n, 3));
mustTrap('negative handle', () => RC(-1n, 3));
eq('release to 1', REL(h, 0n), 1n);
eq('rc 1', RC(h, 3), 1n);
eq('keep is a no-op', REL(h, h), 0n);
eq('release frees', REL(h, 0n), 1n);
eq('live back to 0', LA(), 0n);
mustTrap('stale inc', () => I(h, 3));
mustTrap('stale rc', () => RC(h, -1));
eq('stale release no-op', REL(h, 0n), 0n);
eq('null release no-op', REL(0n, 0n), 0n);
eq('backing block freed', A(32), buf);
const s = N(1, 0, 0, 0, 0);
eq('LIFO slot reuse bumps the generation', s, G(2, 1));
eq('ABA: stale release spares the new owner', REL(h, 0n), 0n);
eq('ABA: new owner rc intact', RC(s, 1), 1n);
mustTrap('ABA: stale rc after reuse', () => RC(h, -1));
mustTrap('ABA: stale inc after reuse', () => I(h, 1));
mustTrap('ABA: stale free_slot after reuse', () => e.__sal_handle_free_slot(h));
mustTrap('generation 0 is never live', () => RC(G(0, 1), -1));
eq('string counted apart', LS(), 1n);
eq('allocs unchanged', LA(), 0n);
const hs = [];
for (let i = 0; i < 40; i++) hs.push(N(2, A(8), 0, 8, 0));
eq('table grew', hs[39], G(1, 41));
eq('40 live', LA(), 40n);
for (const x of hs) eq('release ' + x, REL(x, 0n), 1n);
eq('all released', LA(), 0n);
eq('string release', REL(s, 0n), 1n);
eq('strings 0', LS(), 0n);
mustTrap('tag 0', () => N(0, 0, 0, 0, 0));
mustTrap('tag 14', () => N(14, 0, 0, 0, 0));
mustTrap('foreign ptr', () => N(2, 12345, 0, 0, 0));
const f = N(8, A(16), 0, 16, 0);
const fAt = e.__sal_handle_slot(f, 8);
eq('own live', LA(), 1n);
e.__sal_handle_free_slot(f);
eq('free_slot', LA(), 0n);
mustTrap('free_slot twice', () => e.__sal_handle_free_slot(f));
new DataView(e.memory.buffer).setUint32(fAt + 24, 0xFFFFFFFE, true);
const top = N(8, 0, 0, 0, 0);
eq('generation u32::MAX (negative i64 handle)', top, G(0xFFFFFFFF, f & 0xFFFFFFFFn));
eq('max-generation handle is live', RC(top, 8), 1n);
e.__sal_handle_free_slot(top);
const dv = new DataView(e.memory.buffer);
eq('retired slot keeps generation u32::MAX', dv.getUint32(fAt + 24, true), 0xFFFFFFFF);
eq('retired slot is FREE', dv.getUint32(fAt, true), 0);
const next = N(8, 0, 0, 0, 0);
eq('a retired slot is never reused (no wrap to generation 1)', (next & 0xFFFFFFFFn) !== (f & 0xFFFFFFFFn), true);
mustTrap('retired handle stays dead', () => RC(top, -1));
eq('retired release no-op', REL(top, 0n), 0n);
e.__sal_handle_free_slot(next);
eq('nothing live', LA(), 0n);
eq('no error', e.__sal_rt_has_arith_error(), 0n);
eq('set_trap', e.__sal_rt_set_trap(5n), 0n);
eq('sticky 5', e.__sal_rt_has_arith_error(), 5n);
e.__sal_rt_set_arith_error();
eq('first wins', e.__sal_rt_take_arith_error(), 5n);
eq('taken', e.__sal_rt_has_arith_error(), 0n);
e.__sal_rt_set_trap(99n);
eq('unknown code is overflow', e.__sal_rt_take_arith_error(), 1n);
e.__sal_rt_set_arith_error();
eq('arith error is overflow', e.__sal_rt_take_arith_error(), 1n);
";

#[test]
fn handle_table_rc_release_stale_and_wrong_tag_traps_live() {
    let helpers = [
        "__sal_heap_alloc", "__sal_handle_new", "__sal_handle_inc", "__sal_handle_rc", "__sal_handle_release",
        "__sal_handle_free_slot", "__sal_handle_slot", "__sal_rt_live_allocations", "__sal_rt_live_strings", "__sal_rt_has_arith_error",
        "__sal_rt_set_arith_error", "__sal_rt_set_trap", "__sal_rt_take_arith_error",
    ];
    let bytes = compile_heap_probe_module(&helpers, 4).expect("handle probe");
    if node_available() {
        run_node_wasm(&bytes, HANDLE_SCRIPT);
    }
}
