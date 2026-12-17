//! Copy-on-write `Own<T>` boxes on the WebAssembly linear-memory heap, semantically identical to
//! `runtime::own` (Wave 3A).
//!
//! A box is a [`tag::OWN`] handle whose slot holds `rc` (its counted references: handles in
//! locals and child links), `ptr` (one heap block), `len` (payload words), `cap` (the intrusive
//! link of a release list, `0` when idle) and `aux` flags ([`SECRET`], [`PENDING`]). The block
//! holds `len` little-endian `i64` words followed by a `ceil(len / 8)`-byte child mask: bit `i`
//! marks word `i` as a child `Own` link, one counted reference of the child.
//!
//! A clone is `O(1)` (`rc += 1`, the same handle). In-place writes (`set_word`, `mark_child`,
//! `take_child`) trap unless `rc == 1`; `make_unique` gives a shared box's holder a private copy
//! of that one node (its child links retained). A drop never recurses (an `O(1)` WebAssembly call
//! stack for any depth): `OwnCollect` releases one reference and threads every box whose `rc`
//! reaches `0` onto one list through the slots' `cap` words (marking each `PENDING`, so a forged
//! duplicate link is never released twice), then `OwnFreeList` frees them. A box marked by
//! `sal_rt_own_scrub` (`Secret<T>` payloads) has its whole block zeroed (`__sal_heap_zero_free`)
//! only when its slot is freed, or by the trap-time `__sal_heap_scrub_secrets`.

use super::heap_alloc::{HEAP_ALLOC, HEAP_FREE_FN, HEAP_ZERO_FREE};
use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT};
use super::heap_mem::HEAP_MEMCOPY;
use super::heap_release::HANDLE_LIVE;
use super::{HTAB_PTR, HeapEnv, HeapHelperSpec, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// `(word_count: i64) -> i64`: a zeroed box, or `0` for a count outside `0..=MAX_OWN_WORDS`.
pub(crate) const OWN_NEW: &str = "__sal_rt_own_new";

/// `(a, b: i64) -> i64`: the runtime builtin `sal_rt_own_same` (`plan::own_eq`), routed by name.
pub(crate) const OWN_SAME: &str = crate::plan::own_eq::OWN_SAME;

/// `(h, word: i64) -> i64`: marks `word` as a child slot; `1`.
pub(crate) const OWN_MARK_CHILD: &str = "__sal_rt_own_mark_child";

/// `(h, word: i64) -> i64`: payload word `word`.
pub(crate) const OWN_GET_WORD: &str = "__sal_rt_own_get_word";

/// `(h, word, val: i64) -> i64`: stores `val` (freeing a displaced child subtree); `1`.
pub(crate) const OWN_SET_WORD: &str = "__sal_rt_own_set_word";

/// `(h, word: i64) -> i64`: moves the child out of marked slot `word` (nulling it).
pub(crate) const OWN_TAKE_CHILD: &str = "__sal_rt_own_take_child";

/// `(h: i64) -> i64`: an `O(1)` copy-on-write clone (`rc += 1`, returns `h`).
pub(crate) const OWN_CLONE: &str = "__sal_rt_own_clone";

/// `(h: i64) -> i64`: a handle to an unshared box with the contents of `h`, which it consumes:
/// `h` itself when `rc == 1`, else a private copy of that one node (child links retained).
pub(crate) const OWN_MAKE_UNIQUE: &str = "__sal_rt_own_make_unique";

/// `(h: i64) -> i64`: releases one reference to `h` (`1`), freeing every box whose last
/// reference goes; `0` for null; traps on a stale handle.
pub(crate) const OWN_DROP: &str = "__sal_rt_own_drop";

/// `(h: i64)`: marks `h` secret (nothing else); its block is zeroed by its final release.
pub(crate) const OWN_SCRUB: &str = "__sal_rt_own_scrub";

/// `(h, word: i64) -> i32`: address of payload word `word`; traps on a bad handle or index.
const OWN_WORD_ADDR: &str = "__sal_own_word_addr";

/// `(h: i64) -> i32`: slot address of `h` when it is a live box, else `0` (never traps).
const OWN_PROBE: &str = "__sal_own_probe";

/// `(h: i64) -> i32`: `PENDING` bit of `h` when it is a live box, else `0`.
const OWN_IS_PENDING: &str = "__sal_own_is_pending";

/// `(root: i64) -> i64`: releases one reference to live `root`; when its `rc` reaches `0`, threads
/// it and every box whose last reference it held onto the `cap` list starting at `root` (marking
/// each `PENDING`) and returns `root`, else `0` (dead and pending child links are skipped).
const OWN_COLLECT: &str = "__sal_own_collect";

/// `(head: i64)`: frees every box of the `cap` list at `head` (zeroing secret blocks first).
const OWN_FREE_LIST: &str = "__sal_own_free_list";

/// Upper bound on payload words per box (`runtime::own::MAX_OWN_WORDS`).
const MAX_OWN_WORDS: i64 = 1 << 20;

/// `aux` bit: zero the block when it is freed.
pub(crate) const SECRET: i32 = 1;

/// `aux` bit: on the node list of a running drop / clone.
const PENDING: i32 = 2;

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls new_body
// @sace-calls mark_body
// @sace-calls get_body
// @sace-calls set_body
// @sace-calls take_body
// @sace-calls clone_body
// @sace-calls make_unique_body
// @sace-calls drop_body
// @sace-calls scrub_body
// @sace-calls word_addr_body
// @sace-calls probe_body
// @sace-calls is_pending_body
// @sace-calls collect_body
// @sace-calls free_list_body
// @sace-calls same_body
/// The `Own<T>` family.
pub(crate) const OWN_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: OWN_NEW, params: &[I64], results: &[I64], locals: &[(1, I32)], build: new_body },
    HeapHelperSpec { name: OWN_MARK_CHILD, params: &[I64, I64], results: &[I64], locals: &[(5, I32)], build: mark_body },
    HeapHelperSpec { name: OWN_GET_WORD, params: &[I64, I64], results: &[I64], locals: &[], build: get_body },
    HeapHelperSpec { name: OWN_SET_WORD, params: &[I64, I64, I64], results: &[I64], locals: &[(5, I32), (1, I64)], build: set_body },
    HeapHelperSpec { name: OWN_TAKE_CHILD, params: &[I64, I64], results: &[I64], locals: &[(5, I32), (1, I64)], build: take_body },
    HeapHelperSpec { name: OWN_CLONE, params: &[I64], results: &[I64], locals: &[], build: clone_body },
    HeapHelperSpec { name: OWN_MAKE_UNIQUE, params: &[I64], results: &[I64], locals: &[(5, I32), (2, I64)], build: make_unique_body },
    HeapHelperSpec { name: OWN_DROP, params: &[I64], results: &[I64], locals: &[], build: drop_body },
    HeapHelperSpec { name: OWN_SCRUB, params: &[I64], results: &[], locals: &[(1, I32)], build: scrub_body },
    HeapHelperSpec { name: OWN_WORD_ADDR, params: &[I64, I64], results: &[I32], locals: &[(1, I32)], build: word_addr_body },
    HeapHelperSpec { name: OWN_PROBE, params: &[I64], results: &[I32], locals: &[], build: probe_body },
    HeapHelperSpec { name: OWN_IS_PENDING, params: &[I64], results: &[I32], locals: &[(1, I32)], build: is_pending_body },
    HeapHelperSpec { name: OWN_COLLECT, params: &[I64], results: &[I64], locals: &[(2, I64), (4, I32), (1, I64), (2, I32)], build: collect_body },
    HeapHelperSpec { name: OWN_FREE_LIST, params: &[I64], results: &[], locals: &[(1, I32), (1, I64)], build: free_list_body },
    HeapHelperSpec { name: OWN_SAME, params: &[I64, I64], results: &[I64], locals: &[], build: same_body },
];

/// `sal_rt_own_same` (params 0 `a`, 1 `b`): `1` when `a == b` names a live box (one handle per
/// box: a clone returns the same handle), else `0`; never traps.
// @sace-calls probe_body
fn same_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.op(0x51); // i64.eq
    c.local_get(0);
    c.call_internal(OWN_PROBE);
    c.op(0x45); // i32.eqz
    c.op(0x45); // i32.eqz: probe != 0
    c.op(0x71); // i32.and
    c.op(0xAD); // i64.extend_i32_u
}

/// Pushes the slot address of the `i64` handle in local `h` (unchecked).
fn slot_of(c: &mut CodeBuf, h: u32) {
    c.global_get(HTAB_PTR);
    c.local_get(h);
    c.op(0xA7); // i32.wrap_i64
    c.i32_const(1);
    c.op(0x6B);
    c.i32_const(slot::BYTES);
    c.op(0x6C);
    c.op(0x6A);
}

/// Pushes the `i32` slot field `at` of the slot address in local `s`.
fn field(c: &mut CodeBuf, s: u32, at: u32) {
    c.local_get(s);
    c.load_val(I32, at);
}

/// Pushes the `u32` slot field `at` of local `s` as an `i64` (a handle link).
fn field_i64(c: &mut CodeBuf, s: u32, at: u32) {
    field(c, s, at);
    c.op(0xAD); // i64.extend_i32_u
}

/// `aux(s) = (aux(s) & and) | or` for the slot address in local `s`.
fn set_aux(c: &mut CodeBuf, s: u32, and: i32, or: i32) {
    c.local_get(s);
    field(c, s, slot::AUX);
    c.i32_const(and);
    c.op(0x71);
    c.i32_const(or);
    c.op(0x72);
    c.store_val(I32, slot::AUX);
}

/// Stores `0` into the `i32` slot field `at` of local `s`.
fn clear_field(c: &mut CodeBuf, s: u32, at: u32) {
    c.local_get(s);
    c.i32_const(0);
    c.store_val(I32, at);
}

/// Pushes the block bytes of a `len`-word box (`i32` local): `len * 8 + ceil(len / 8)`.
fn box_bytes(c: &mut CodeBuf, len: u32) {
    c.local_get(len);
    c.i32_const(3);
    c.op(0x74); // i32.shl
    c.local_get(len);
    c.i32_const(7);
    c.op(0x6A);
    c.i32_const(3);
    c.op(0x76); // i32.shr_u
    c.op(0x6A);
}

/// Pushes the address of the child-mask byte of word `i` (`i32` locals `ptr`, `len`, `i`).
fn mask_byte(c: &mut CodeBuf, ptr: u32, len: u32, i: u32) {
    c.local_get(ptr);
    c.local_get(len);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
    c.local_get(i);
    c.i32_const(3);
    c.op(0x76);
    c.op(0x6A);
}

// @sace-calls mask_byte
/// Pushes `1` when word `i` of the box block (`ptr`, `len`) is a marked child slot.
fn is_child(c: &mut CodeBuf, ptr: u32, len: u32, i: u32) {
    mask_byte(c, ptr, len, i);
    c.wasm_load_mem(I32, 1, 0);
    c.local_get(i);
    c.i32_const(7);
    c.op(0x71);
    c.op(0x76);
    c.i32_const(1);
    c.op(0x71);
}

/// Pushes the address of word `i` (`i32` local) of the block in local `ptr`.
fn word_at(c: &mut CodeBuf, ptr: u32, i: u32) {
    c.local_get(ptr);
    c.local_get(i);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
}

/// `for i in 0..len` (`i32` locals) around `body`.
fn for_words(c: &mut CodeBuf, len: u32, i: u32, body: impl FnOnce(&mut CodeBuf)) {
    c.i32_const(0);
    c.local_set(i);
    c.block_void();
    c.loop_void();
    c.local_get(i);
    c.local_get(len);
    c.op(0x4F); // i32.ge_u
    c.br_if(1);
    body(c);
    c.local_get(i);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(i);
    c.br(0);
    c.end();
    c.end();
}

// @sace-calls is_child
// @sace-calls word_at
/// Runs `body` with the non-null child handle of word `i` in `i64` local `w` (marked slots only).
fn if_child_link(c: &mut CodeBuf, ptr: u32, len: u32, i: u32, w: u32, body: impl FnOnce(&mut CodeBuf)) {
    is_child(c, ptr, len, i);
    c.if_void();
    word_at(c, ptr, i);
    c.load_val(I64, 0);
    c.local_set(w);
    c.local_get(w);
    c.op(0x50); // i64.eqz
    c.op(0x45);
    c.if_void();
    body(c);
    c.end();
    c.end();
}

/// Loads `ptr` / `len` of the slot address in local `s` into locals `ptr` / `len`.
fn load_box(c: &mut CodeBuf, s: u32, ptr: u32, len: u32) {
    field(c, s, slot::PTR);
    c.local_set(ptr);
    field(c, s, slot::LEN);
    c.local_set(len);
}

// @sace-calls box_bytes
/// `sal_rt_own_new` (param 0 `n`; local 1 `ptr`).
fn new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i64_const(MAX_OWN_WORDS);
    c.op(0x56); // i64.gt_u: also rejects negative counts
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(0);
    c.op(0xA7);
    c.local_set(1);
    box_bytes(c, 1);
    c.call_internal(HEAP_ALLOC);
    c.local_set(1);
    c.i32_const(tag::OWN);
    c.local_get(1);
    c.local_get(0);
    c.op(0xA7);
    c.i32_const(0);
    c.i32_const(0);
    c.call_internal(HANDLE_NEW);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// `OwnWordAddr` (params 0 `h`, 1 `word`; local 2 `slot`).
fn word_addr_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::OWN);
    c.call_internal(HANDLE_SLOT);
    c.local_set(2);
    c.local_get(1);
    field_i64(c, 2, slot::LEN);
    c.op(0x5A); // i64.ge_u: also rejects negative indices
    trap_if_top(c, env.exit());
    field(c, 2, slot::PTR);
    c.local_get(1);
    c.op(0xA7);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
}

/// `OwnProbe` (param 0 `h`): `HandleLive` for an `Own` box (generation-checked).
fn probe_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(1 << tag::OWN);
    c.call_internal(HANDLE_LIVE);
}

/// `OwnIsPending` (param 0 `h`; local 1 `slot`).
fn is_pending_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(OWN_PROBE);
    c.local_set(1);
    c.local_get(1);
    c.op(0x45);
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
    field(c, 1, slot::AUX);
    c.i32_const(PENDING);
    c.op(0x71);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// Traps unless the box at the slot address in local `s` is unshared (`rc == 1`): a shared box
/// is never written in place.
fn trap_unless_unique(c: &mut CodeBuf, s: u32, env: &HeapEnv) {
    field(c, s, slot::RC);
    c.i32_const(1);
    c.op(0x47); // i32.ne
    trap_if_top(c, env.exit());
}

// @sace-calls slot_of
// @sace-calls trap_unless_unique
// @sace-calls load_box
// @sace-calls mask_byte
/// `sal_rt_own_mark_child` (params 0 `h`, 1 `word`; locals 2 `slot`, 3 `ptr`, 4 `len`, 5 `i`, 6 `at`).
fn mark_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(OWN_WORD_ADDR);
    c.drop_();
    slot_of(c, 0);
    c.local_set(2);
    trap_unless_unique(c, 2, env);
    load_box(c, 2, 3, 4);
    c.local_get(1);
    c.op(0xA7);
    c.local_set(5);
    mask_byte(c, 3, 4, 5);
    c.local_set(6);
    c.local_get(6);
    c.local_get(6);
    c.wasm_load_mem(I32, 1, 0);
    c.i32_const(1);
    c.local_get(5);
    c.i32_const(7);
    c.op(0x71);
    c.op(0x74);
    c.op(0x72);
    c.wasm_store_mem(I32, 1, 0);
    c.i64_const(1);
}

/// `sal_rt_own_get_word` (params 0 `h`, 1 `word`).
fn get_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(OWN_WORD_ADDR);
    c.load_val(I64, 0);
}

#[path = "heap_own_tree.rs"]
mod tree;

use tree::{clone_body, collect_body, drop_body, free_list_body, make_unique_body, scrub_body, set_body, take_body};
