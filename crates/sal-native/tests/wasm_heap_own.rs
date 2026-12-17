//! WASM Heap Wave 2.3 / Wave 3A: copy-on-write `Own<T>` boxes on the WebAssembly linear-memory
//! heap. The helper-level probes pin every `sal_rt_own_*` entry point (`O(1)` clones, the
//! `rc == 1` guard on in-place writes, single-node `make_unique` path copies, iterative release
//! of deep shared trees, child ownership transfer, stale-handle traps, `Secret<T>` zeroing of
//! freed blocks in linear memory); `own_parity` runs SAL `Own<T>` programs differentially against
//! the Cranelift JIT.

mod common;

#[path = "wasm_heap_own/own_parity.rs"]
mod own_parity;

#[allow(dead_code, unused_imports, reason = "the Own corpus shares its file with every p112 program")]
#[path = "p112_mir_llvm_sal/mod.rs"]
mod sal;

use common::{node_available, run_node_wasm};
use sal_native::wasm::compile_heap_probe_module;

const HELPERS: [&str; 10] = [
    "__sal_rt_own_new", "__sal_rt_own_mark_child", "__sal_rt_own_get_word", "__sal_rt_own_set_word",
    "__sal_rt_own_take_child", "__sal_rt_own_clone", "__sal_rt_own_drop", "__sal_rt_own_scrub",
    "__sal_rt_own_make_unique", "__sal_rt_live_allocations",
];

/// Shared prelude: helper aliases, `eq`, a `node(value, next)` list builder and linear-memory
/// scans for one `i64` word.
const PRELUDE: &str = r"
const N = e.__sal_rt_own_new, M = e.__sal_rt_own_mark_child, G = e.__sal_rt_own_get_word;
const S = e.__sal_rt_own_set_word, T = e.__sal_rt_own_take_child, C = e.__sal_rt_own_clone;
const D = e.__sal_rt_own_drop, SC = e.__sal_rt_own_scrub, LA = e.__sal_rt_live_allocations;
const U = e.__sal_rt_own_make_unique;
const eq = (label, got, want) => { if (got !== want) throw new Error(label + ': got ' + got + ', want ' + want); };
const node = (v, next) => { const h = N(2n); S(h, 0n, v); M(h, 1n); S(h, 1n, next); return h; };
const findAll = (v) => {
  const dv = new DataView(e.memory.buffer), hits = [];
  for (let a = 65536; a + 8 <= e.memory.buffer.byteLength; a += 8) if (dv.getBigInt64(a, true) === v) hits.push(a);
  return hits;
};
const find = (v) => findAll(v)[0] ?? -1;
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
eq('O(1) clone: the same box, nothing allocated', [k1 === c1, LA()].join(), 'true,3');
mustTrap('a shared box is never written in place', () => S(k1, 0n, 9n));
mustTrap('nor detached', () => T(k1, 1n));
mustTrap('nor re-marked', () => M(k1, 1n));
const u = U(k1);
eq('make_unique copies one node', [u !== c1, LA(), G(u, 0n), G(u, 1n)].join(), 'true,4,1,' + c2);
S(u, 0n, 10n);
eq('the source is isolated from the edit', [G(c1, 0n), G(u, 0n)].join(), '1,10');
eq('make_unique of an unshared box is the box', U(u), u);
mustTrap('the shared child is not writable', () => S(c2, 0n, 20n));
const t = T(c1, 1n);
eq('take moves the child out', t, c2);
eq('slot nulled', G(c1, 1n), 0n);
mustTrap('take from an unmarked slot', () => T(c1, 0n));
eq('take of a null child', T(c1, 1n), 0n);
eq('drop the head only', D(c1), 1n);
eq('taken subtree survives', [LA(), G(t, 0n), G(G(t, 1n), 0n)].join(), '3,2,3');
eq('drop the taken reference', D(t), 1n);
eq('still shared by the copy', [LA(), G(G(u, 1n), 0n)].join(), '3,2');
eq('drop the copy', D(u), 1n);
eq('every node freed', LA(), 0n);
mustTrap('double drop', () => D(t));
mustTrap('use after free', () => G(c2, 0n));
eq('null drop is a no-op', D(0n), 0n);
mustTrap('clone of null', () => C(0n));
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
const snaps = [];
for (let i = 0; i < 1000; i++) snaps.push(C(head));
eq('1000 O(1) clones of a 50k-node list allocate nothing', LA(), 50000n);
const edited = U(snaps.pop());
S(edited, 0n, -1n);
eq('one edit copies one node', [LA(), G(head, 0n), G(edited, 0n)].join(), '50001,49999,-1');
for (const s of snaps) D(s);
eq('dropping 999 snapshots frees nothing', LA(), 50001n);
eq('deep drop', D(head) + D(edited), 2n);
eq('deep shared trees freed without recursion', LA(), 0n);
const a = N(2n), b = N(1n);
M(a, 0n); M(a, 1n); S(a, 0n, b); S(a, 1n, b);
eq('a forged diamond frees each box once', [D(a), LA()].join(), '1,0');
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
eq('the clone shares the box', [copy === s, LA()].join(), 'true,2');
SC(copy);
eq('scrubbing a shared box defers the zeroing', [word(sa), G(s, 0n)].join(), secretMagic + ',' + secretMagic);
const priv = U(copy);
const pa2 = findAll(secretMagic).find((at) => at !== sa) ?? -1;
eq('the private copy holds the payload', [LA(), pa2 > 0].join(), '3,true');
D(s);
eq('the final release zeroes the shared block', [word(sa), word(la)].join(), '0,0');
eq('its child survives in the copy', [LA(), G(G(priv, 2n), 0n)].join(), '2,' + (secretMagic + 1n));
D(priv);
eq('the private copy kept the secret mark', word(pa2), 0n);
eq('all freed', LA(), 0n);
const late = N(2n);
S(late, 0n, linkMagic);
M(late, 1n);
S(late, 1n, node(7n, 0n));
const lta = find(linkMagic);
SC(late);
eq('scrub only marks an unshared box', [word(lta), G(late, 0n), G(G(late, 1n), 0n)].join(), linkMagic + ',' + linkMagic + ',7');
D(late);
eq('its final release zeroes the block in linear memory', [word(lta), LA()].join(), '0,0');
const nestMagic = 0x5EC0DE5EC0DEn;
const inner = N(1n);
S(inner, 0n, nestMagic);
const outer = N(1n);
M(outer, 0n);
S(outer, 0n, inner);
const twin = C(outer), ia = find(nestMagic);
SC(outer); SC(G(outer, 0n));
eq('Neon P0: scrubbing a shared outer box and its rc == 1 child keeps the alias readable', G(G(twin, 0n), 0n), nestMagic);
D(outer);
eq('the twin still reads the inner payload', [word(ia), G(G(twin, 0n), 0n)].join(), nestMagic + ',' + nestMagic);
D(twin);
eq('the last release zeroes the inner block', [word(ia), LA()].join(), '0,0');
const cp = N(1n), cc = N(1n), cloneMagic = 0xC10E5EC7n;
M(cp, 0n);
S(cc, 0n, cloneMagic);
SC(cc);
S(cp, 0n, cc);
const ca = find(cloneMagic);
eq('store a clone of the child over itself', S(cp, 0n, C(G(cp, 0n))), 1n);
eq('one reference released, none leaked', [LA(), G(G(cp, 0n), 0n)].join(), '2,' + cloneMagic);
eq('the child is unshared again', U(G(cp, 0n)), G(cp, 0n));
D(cp);
eq('no leaked box and the secret child zeroed', [LA(), word(ca)].join(), '0,0');
const dp = N(1n), dc = N(1n);
M(dp, 0n);
S(dp, 0n, dc);
mustTrap('storing an unowned duplicate of the child fails closed', () => S(dp, 0n, G(dp, 0n)));
";

#[test]
fn secret_own_boxes_are_zeroed_in_linear_memory_when_freed() {
    let bytes = compile_heap_probe_module(&HELPERS, 16).expect("own secret probe");
    if node_available() {
        run_node_wasm(&bytes, &format!("{PRELUDE}{SECRET_SCRIPT}"));
    }
}
