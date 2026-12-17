//! WASM Heap Wave 2.3: `Own<T>` boxes on the WebAssembly linear-memory heap. The helper-level
//! probes pin every `sal_rt_own_*` entry point (iterative drop / clone of deep trees, child
//! ownership transfer, stale-handle traps, `Secret<T>` zeroing of freed blocks in linear
//! memory); `own_parity` runs SAL `Own<T>` programs differentially against the Cranelift JIT.

mod common;

#[path = "wasm_heap_own/own_parity.rs"]
mod own_parity;

#[allow(dead_code, unused_imports, reason = "the Own corpus shares its file with every p112 program")]
#[path = "p112_mir_llvm_sal/mod.rs"]
mod sal;

use common::{node_available, run_node_wasm};
use sal_native::wasm::compile_heap_probe_module;

const HELPERS: [&str; 9] = [
    "__sal_rt_own_new", "__sal_rt_own_mark_child", "__sal_rt_own_get_word", "__sal_rt_own_set_word",
    "__sal_rt_own_take_child", "__sal_rt_own_clone", "__sal_rt_own_drop", "__sal_rt_own_scrub",
    "__sal_rt_live_allocations",
];

/// Shared prelude: helper aliases, `eq`, a `node(value, next)` list builder and a linear-memory
/// scan for one `i64` word.
const PRELUDE: &str = r"
const N = e.__sal_rt_own_new, M = e.__sal_rt_own_mark_child, G = e.__sal_rt_own_get_word;
const S = e.__sal_rt_own_set_word, T = e.__sal_rt_own_take_child, C = e.__sal_rt_own_clone;
const D = e.__sal_rt_own_drop, SC = e.__sal_rt_own_scrub, LA = e.__sal_rt_live_allocations;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const node = (v, next) => { const h = N(2n); S(h, 0n, v); M(h, 1n); S(h, 1n, next); return h; };
const find = (v) => {
  const dv = new DataView(e.memory.buffer);
  for (let a = 65536; a + 8 <= e.memory.buffer.byteLength; a += 8) if (dv.getBigInt64(a, true) === v) return a;
  return -1;
};
const word = (a) => new DataView(e.memory.buffer).getBigInt64(a, true);
";

const TREE_SCRIPT: &str = r"
eq('negative count', N(-1n), 0n);
eq('oversized count', N((1n << 20n) + 1n), 0n);
eq('nothing live', LA(), 0n);
const empty = N(0n);
mustTrap('empty box has no word 0', () => G(empty, 0n));
eq('drop empty', D(empty), 1n);
const c3 = node(3n, 0n), c2 = node(2n, c3), c1 = node(1n, c2);
eq('3 live', LA(), 3n);
eq('value', G(c1, 0n), 1n);
eq('link', G(c1, 1n), c2);
mustTrap('word past the end', () => G(c1, 2n));
mustTrap('negative word', () => G(c1, -1n));
mustTrap('mark past the end', () => M(c1, 2n));
mustTrap('null handle', () => G(0n, 0n));
const k1 = C(c1);
eq('clone copies 3 nodes', LA(), 6n);
const k2 = G(k1, 1n), k3 = G(k2, 1n);
eq('fresh child handles', [k2 !== c2, k3 !== c3, G(k3, 1n)].join(), 'true,true,0');
eq('copied values', [G(k1, 0n), G(k2, 0n), G(k3, 0n)].join(), '1,2,3');
S(k2, 0n, 20n);
eq('source isolated from the clone', G(c2, 0n), 2n);
const t = T(c1, 1n);
eq('take moves the child out', t, c2);
eq('slot nulled', G(c1, 1n), 0n);
mustTrap('take from an unmarked slot', () => T(c1, 0n));
eq('take of a null child', T(c1, 1n), 0n);
eq('drop the head only', D(c1), 1n);
eq('taken subtree survives', [LA(), G(t, 0n), G(G(t, 1n), 0n)].join(), '5,2,3');
eq('drop the taken subtree', D(t), 1n);
eq('drop the clone', D(k1), 1n);
eq('every node freed', LA(), 0n);
mustTrap('double drop', () => D(t));
mustTrap('use after free', () => G(k2, 0n));
eq('null drop is a no-op', D(0n), 0n);
const r = node(1n, node(2n, node(3n, 0n)));
S(r, 1n, 0n);
eq('overwriting a child slot frees the displaced subtree', LA(), 1n);
const fresh = node(9n, 0n);
S(r, 1n, fresh);
eq('store a fresh child', G(G(r, 1n), 0n), 9n);
mustTrap('self cycle', () => S(r, 1n, r));
eq('drop', D(r), 1n);
eq('tree freed', LA(), 0n);
let head = 0n;
for (let i = 0; i < 50000; i++) head = node(BigInt(i), head);
const deep = C(head);
eq('deep clone', LA(), 100000n);
eq('deep drop', D(head) + D(deep), 2n);
eq('deep trees freed without recursion', LA(), 0n);
const a = N(2n), b = N(1n);
M(a, 0n); M(a, 1n); S(a, 0n, b); S(a, 1n, b);
mustTrap('clone of an aliased child', () => C(a));
";

#[test]
fn own_boxes_build_clone_take_and_drop_trees_iteratively() {
    let bytes = compile_heap_probe_module(&HELPERS, 1024).expect("own probe");
    if node_available() {
        run_node_wasm(&bytes, &format!("{PRELUDE}{TREE_SCRIPT}"));
    }
}

const SECRET_SCRIPT: &str = r"
const plainMagic = 0x0123456789ABCDEFn, secretMagic = 0x5EC12E7_5EC12E7n, linkMagic = 0x7AB1E5n;
const p = N(1n);
S(p, 0n, plainMagic);
const pa = find(plainMagic);
eq('plain word stored', pa > 0, true);
D(p);
eq('a plain box keeps its bytes after the free', word(pa), plainMagic);
const s = N(3n);
SC(s);
SC(0n); SC(999n);
S(s, 0n, secretMagic);
S(s, 1n, linkMagic);
M(s, 2n);
S(s, 2n, node(secretMagic + 1n, 0n));
const sa = find(secretMagic), la = find(linkMagic);
eq('secret words stored', sa > 0 && la > 0, true);
const copy = C(s);
eq('the clone is secret too', [LA(), G(copy, 0n)].join(), '4,' + secretMagic);
D(s);
eq('freed secret payload zeroed', [word(sa), word(la)].join(), '0,0');
eq('child of a secret box freed', LA(), 2n);
const ca = find(secretMagic);
D(copy);
eq('freed secret clone zeroed', word(ca), 0n);
const late = N(2n);
S(late, 0n, linkMagic);
M(late, 1n);
S(late, 1n, node(7n, 0n));
const lta = find(linkMagic);
SC(late);
eq('scrub zeroes payload words now', word(lta), 0n);
eq('child link kept for the drop', G(G(late, 1n), 0n), 7n);
D(late);
eq('all freed', LA(), 0n);
";

#[test]
fn secret_own_boxes_are_zeroed_in_linear_memory_when_freed() {
    let bytes = compile_heap_probe_module(&HELPERS, 16).expect("own secret probe");
    if node_available() {
        run_node_wasm(&bytes, &format!("{PRELUDE}{SECRET_SCRIPT}"));
    }
}
