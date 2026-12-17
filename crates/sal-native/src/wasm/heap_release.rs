//! The unified scope-exit release `sal_rt_handle_release(h, keep)` (`own_pass::release`) and the
//! `Secret<String>` mark `sal_rt_secret_scrub_str` over the linear-memory heap.
//!
//! The release dispatches on the handle's slot tag to its family's drop, exactly like the native
//! `words_pool::release_any`: `String` / `Bytes` through `HandleRelease` (a pinned literal is
//! never freed; a secret-marked buffer is zeroed by `HandleFreeSlot`), `List` through
//! `ListDrop`, every keyed-engine buffer (`Map` / `Set`, multi-word `Map` / `Set` / `Queue` and
//! handle-owning `List`) through `KcDrop`, `Queue` / `Pool` / `Own` through their `*_drop`, and a
//! multi-word `Pool` through `sal_rt_words_drop`. Every drop
//! is copy-on-write safe (a shared buffer only loses one alias). A null, `keep`, out-of-range,
//! freed or stale-generation handle is a silent no-op (`0`).
//!
//! [`HANDLE_LIVE`] is the one generation-checked handle lookup every family's range check uses.
//!
//! [`HEAP_SCRUB_SECRETS`] is the trap-time scrub `$trap_wipe` runs first in a heap module that
//! holds a `Secret`: it zeroes the block of every live secret-marked `String` / `Bytes` / `Own`.
//!
//! Laziness: the body is specialised on [`super::HeapEnv::live_tags`], the tags whose family
//! helpers [`super::HeapRegistry::resolve`] already pulled in ([`live_tags`]), so a
//! `String`-only module never links `Map` / `Pool` / `Own` drop code.

use super::heap_bytes::SECRET_AUX;
use super::heap_handles::{HANDLE_RELEASE, slot_addr};
use super::heap_list::LIST_DROP;
use super::heap_map_core::{KC_NEW, OVERFLOW};
use super::heap_map_life::KC_DROP;
use super::heap_mem::HEAP_ZERO;
use super::heap_own::{OWN_DROP, SECRET};
use super::heap_str::{IMMORTAL_RC, RT_RELEASE};
use super::heap_words_common::M_KC_ALL;
use super::{FAMILIES, HTAB_CAP, HTAB_PTR, HeapEnv, HeapHelperSpec, heap_bytes, heap_list, heap_own, heap_pool, heap_queue, heap_str, heap_words_pool, slot, tag};
use crate::wasm::encode::{CodeBuf, ValType};
use sal_mir::mir::MirModule;

/// `(h: i64, tag_mask: i32) -> i32`: the slot address of handle `h` when its index is in
/// `1..=$htab_cap`, the slot's `gen` equals `h >> 32` and `1 << tag` is in `tag_mask` (never
/// [`tag::FREE`]); else `0`. Never traps.
pub(crate) const HANDLE_LIVE: &str = "__sal_handle_live";

/// `(index: i32) -> i64`: the current handle `(gen << 32) | index` of slot `index`, or `0` for
/// index `0`; rebuilds a live handle parked as a `u32` slot-word link (`Own` node lists). Unchecked.
pub(crate) const HANDLE_OF_INDEX: &str = "__sal_handle_of_index";

/// `()`: zeroes the whole block of every live `String` / `Bytes` slot marked [`SECRET_AUX`] and
/// every live `Own` slot marked `SECRET` (an immortal literal is skipped). Never traps, so the
/// trap path can call it.
pub(crate) const HEAP_SCRUB_SECRETS: &str = "__sal_heap_scrub_secrets";

/// [`HANDLE_LIVE`] mask of every live tag.
pub(crate) const ANY_LIVE: i32 = -2;

/// `sal_rt_secret_scrub_str(h) -> i64`: marks a live `String` secret (zeroed when it is freed).
pub(crate) const RT_SCRUB_STR: &str = "sal_rt_secret_scrub_str";

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls release_body
// @sace-calls scrub_str_body
// @sace-calls live_body
// @sace-calls of_index_body
// @sace-calls scrub_secrets_body
/// The release / `Secret<String>` / handle-lookup family.
pub(crate) const RELEASE_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: RT_RELEASE, params: &[I64, I64], results: &[I64], locals: &[(1, I32)], build: release_body },
    HeapHelperSpec { name: RT_SCRUB_STR, params: &[I64], results: &[I64], locals: &[(1, I32)], build: scrub_str_body },
    HeapHelperSpec { name: HANDLE_LIVE, params: &[I64, I32], results: &[I32], locals: &[(1, I32)], build: live_body },
    HeapHelperSpec { name: HANDLE_OF_INDEX, params: &[I32], results: &[I64], locals: &[], build: of_index_body },
    HeapHelperSpec { name: HEAP_SCRUB_SECRETS, params: &[], results: &[], locals: &[(3, I32)], build: scrub_secrets_body },
];

/// Bit of tag `t` in a [`HeapEnv::live_tags`] mask.
const fn bit(t: i32) -> u32 {
    1 << t
}

// @sace-calls bit
const KEYED_TAGS: u32 = bit(tag::MAP) | bit(tag::SET) | bit(tag::WORDS_MAP) | bit(tag::WORDS_SET) | bit(tag::WORDS_LIST) | bit(tag::WORDS_QUEUE);

// @sace-calls bit
/// `(family helpers, tags a module may hold once one of them is linked)`; a family that mints a
/// new tag adds its row here (conservative: any linked helper counts).
const FAMILY_TAGS: [(&[HeapHelperSpec], u32); 7] = [
    (heap_str::STR_HELPERS, bit(tag::STR)),
    (heap_bytes::BYTES_HELPERS, bit(tag::BYTES)),
    (heap_list::LIST_HELPERS, bit(tag::LIST)),
    (heap_queue::QUEUE_HELPERS, bit(tag::QUEUE)),
    (heap_pool::POOL_HELPERS, bit(tag::POOL)),
    (heap_own::OWN_HELPERS, bit(tag::OWN)),
    (heap_words_pool::POOL_WORDS_HELPERS, bit(tag::WORDS_POOL)),
];

/// Tags a module whose resolved helpers are `names` may hold live handles of.
pub(crate) fn live_tags<'a>(names: impl Iterator<Item = &'a str>) -> u32 {
    let mut mask = 0;
    for n in names {
        if n == KC_NEW {
            mask |= KEYED_TAGS;
        }
        for (helpers, tags) in FAMILY_TAGS {
            if n != RT_RELEASE && helpers.iter().any(|s| s.name == n) {
                mask |= tags;
            }
        }
    }
    mask
}

/// One release arm: the tags it covers and the drop it calls on `h` (param 0).
struct Arm {
    tags: u32,
    emit: fn(&mut CodeBuf),
}

// @sace-calls bit
// @sace-calls call_h
// @sace-calls call_with_keep
// @sace-calls keyed_drop
/// Release arms in dispatch order.
const ARMS: [Arm; 7] = [
    Arm { tags: bit(tag::STR) | bit(tag::BYTES), emit: |c| call_with_keep(c, HANDLE_RELEASE) },
    Arm { tags: bit(tag::LIST), emit: |c| call_h(c, LIST_DROP) },
    Arm { tags: KEYED_TAGS, emit: keyed_drop },
    Arm { tags: bit(tag::QUEUE), emit: |c| call_h(c, "sal_rt_queue_drop") },
    Arm { tags: bit(tag::POOL), emit: |c| call_h(c, "sal_rt_pool_drop") },
    Arm { tags: bit(tag::OWN), emit: |c| call_h(c, OWN_DROP) },
    Arm { tags: bit(tag::WORDS_POOL), emit: |c| call_h(c, "sal_rt_words_drop") },
];

/// `helper(h)`.
fn call_h(c: &mut CodeBuf, helper: &'static str) {
    c.local_get(0);
    c.call_internal(helper);
}

/// `helper(h, keep)`.
fn call_with_keep(c: &mut CodeBuf, helper: &'static str) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(helper);
}

/// `KcDrop(h, every keyed-engine tag, Overflow)`.
fn keyed_drop(c: &mut CodeBuf) {
    c.local_get(0);
    c.i32_const(M_KC_ALL);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_DROP);
}

/// Returns `0` unless the `i64` handle in local `h` is live ([`HANDLE_LIVE`]), then stores its
/// slot address into `i32` local `out`.
fn slot_or_ret0(c: &mut CodeBuf, h: u32, out: u32) {
    c.local_get(h);
    c.i32_const(ANY_LIVE);
    c.call_internal(HANDLE_LIVE);
    c.local_set(out);
    c.local_get(out);
    c.op(0x45);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
}

/// `HandleOfIndex` (param 0 `index`).
fn of_index_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x45);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.global_get(HTAB_PTR);
    c.local_get(0);
    c.i32_const(1);
    c.op(0x6B);
    c.i32_const(slot::BYTES);
    c.op(0x6C);
    c.op(0x6A);
    c.load_val(I32, slot::GEN);
    c.op(0xAD);
    c.i64_const(32);
    c.op(0x86); // i64.shl
    c.local_get(0);
    c.op(0xAD);
    c.op(0x84); // i64.or
}

// @sace-calls slot_addr
/// `HandleLive` (params 0 `h`, 1 `tag_mask`; local 2 `slot`).
fn live_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0xA7); // i32.wrap_i64: the slot index
    c.i32_const(1);
    c.op(0x6B);
    c.global_get(HTAB_CAP);
    c.op(0x4F); // i32.ge_u (also rejects index 0)
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
    slot_addr(c, 0);
    c.local_set(2);
    c.i32_const(1);
    c.local_get(2);
    c.load_val(I32, slot::TAG);
    c.op(0x74); // i32.shl
    c.local_get(1);
    c.i32_const(ANY_LIVE);
    c.op(0x71);
    c.op(0x71);
    c.op(0x45);
    c.local_get(2);
    c.load_val(I32, slot::GEN);
    c.local_get(0);
    c.i64_const(32);
    c.op(0x88); // i64.shr_u
    c.op(0xA7);
    c.op(0x47); // i32.ne
    c.op(0x72);
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
    c.local_get(2);
}

// @sace-calls slot_or_ret0
/// `sal_rt_handle_release` (params 0 `h`, 1 `keep`; local 2 `slot`, then the tag bit).
fn release_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.op(0x51); // i64.eq
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    slot_or_ret0(c, 0, 2);
    c.i32_const(1);
    c.local_get(2);
    c.load_val(I32, slot::TAG);
    c.op(0x74); // i32.shl
    c.local_set(2);
    for arm in ARMS.iter().filter(|a| a.tags & env.live_tags != 0) {
        c.local_get(2);
        c.i32_const(arm.tags.cast_signed());
        c.op(0x71);
        c.if_void();
        (arm.emit)(c);
        c.ret();
        c.end();
    }
    c.i64_const(0);
}

// @sace-calls slot_or_ret0
/// `sal_rt_secret_scrub_str` (param 0 `h`; local 1 `slot`): sets [`SECRET_AUX`] on a live
/// `String` (a no-op for any other handle; `void` natively, so it returns `0`). `String` values
/// are shared by `rc`, so the bytes are zeroed only when the last owner frees them; an interned
/// literal is never freed (like the native runtime).
fn scrub_str_body(c: &mut CodeBuf, _env: &HeapEnv) {
    slot_or_ret0(c, 0, 1);
    c.local_get(1);
    c.load_val(I32, slot::TAG);
    c.i32_const(tag::STR);
    c.op(0x46);
    c.if_void();
    c.local_get(1);
    c.local_get(1);
    c.load_val(I32, slot::AUX);
    c.i32_const(SECRET_AUX);
    c.op(0x72);
    c.store_val(I32, slot::AUX);
    c.end();
    c.i64_const(0);
}

// @sace-calls bit
/// `HeapScrubSecrets` (locals 0 `i`, 1 `slot`, 2 `ptr`): a plain walk of `$htab_ptr[0..$htab_cap]`.
fn scrub_secrets_body(c: &mut CodeBuf, _env: &HeapEnv) {
    // `SECRET_AUX` (`String` / `Bytes`) and `SECRET` (`Own`) are the same `aux` bit.
    const _: () = assert!(SECRET_AUX == SECRET);
    c.block_void();
    c.loop_void();
    c.local_get(0);
    c.global_get(HTAB_CAP);
    c.op(0x4F); // i32.ge_u
    c.br_if(1);
    c.global_get(HTAB_PTR);
    c.local_get(0);
    c.i32_const(slot::BYTES);
    c.op(0x6C);
    c.op(0x6A);
    c.local_set(1);
    c.local_get(0);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(0);
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.local_set(2);
    // `(1 << tag) & {STR, BYTES, OWN}` and `aux & SECRET` and `(tag != STR or rc < IMMORTAL_RC)`
    // and `ptr != 0`: only an interned `String` literal is immortal, so an `Own` box (or `Bytes`)
    // is scrubbed at any `rc`.
    c.i32_const(1);
    c.local_get(1);
    c.load_val(I32, slot::TAG);
    c.op(0x74); // i32.shl
    c.i32_const((bit(tag::STR) | bit(tag::BYTES) | bit(tag::OWN)).cast_signed());
    c.op(0x71);
    c.i32_const(0);
    c.op(0x47); // i32.ne
    c.local_get(1);
    c.load_val(I32, slot::AUX);
    c.i32_const(SECRET_AUX);
    c.op(0x71);
    c.op(0x71);
    c.local_get(1);
    c.load_val(I32, slot::TAG);
    c.i32_const(tag::STR);
    c.op(0x47); // i32.ne
    c.local_get(1);
    c.load_val(I32, slot::RC);
    c.i32_const(IMMORTAL_RC);
    c.op(0x49); // i32.lt_u
    c.op(0x72); // i32.or
    c.op(0x71);
    c.local_get(2);
    c.i32_const(0);
    c.op(0x47);
    c.op(0x71);
    c.if_void();
    c.local_get(2);
    c.local_get(2);
    c.i32_const(super::BLOCK_HEADER);
    c.op(0x6B);
    c.load_val(I32, 0);
    c.call_internal(HEAP_ZERO);
    c.end();
    c.br(0);
    c.end();
    c.end();
}

// @sace-calls module_uses_lists
// @sace-calls module_uses_own
// @sace-calls module_uses_bytes
/// `true` when a function of `mir` calls any heap-backed runtime builtin (read off the `Debug`
/// image of its body, like `module_uses_bytes`), so `sal_rt_live_allocations` and the sticky
/// error flag must merge the heap's counters with the `Decimal` host's.
pub(crate) fn module_uses_heap(mir: &MirModule) -> bool {
    let heap_symbol = |tok: &str| tok != RT_RELEASE && tok.starts_with("sal_rt_") && FAMILIES.iter().any(|f| f.iter().any(|s| s.name == tok));
    super::heap_list_lower::module_uses_lists(mir)
        || crate::wasm::own_lower::module_uses_own(mir)
        || heap_bytes::module_uses_bytes(mir)
        || mir.functions.iter().any(|f| format!("{:?}", f.body).split('"').any(heap_symbol))
}
