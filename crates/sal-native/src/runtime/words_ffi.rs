//! `SAL-7` C ABI of the multi-word containers (`docs/design/SAL_1_1_4_CONTAINERS.md` section 5).
//! The only `unsafe` of the words runtime: every pointer is null-, alignment- and size-checked
//! and copied into a slice before the safe core (`words`, `words_keyed`, `words_pool`) runs.
//!
//! # Safety (every `unsafe` entrypoint)
//! A non-null `src` / `key` / `val` points to the container's slot words of readable `i64`s, a
//! non-null `out` to that many writable `i64`s, and a non-null `kinds` to that many bytes, all
//! valid for the duration of the call. Null or misaligned `src` / `key` / `out` traps (`out` is
//! left untouched on any trap); a null `kinds` means every word is plain.

use super::decimal::trap_with;
use super::ordered::{stale_handle, trap_zero};
use sal_mir::trap::TrapCode;
use super::words::{self, Family};
use super::{words_keyed as keyed, words_pool as pool};

/// Copy `n` words from `ptr` (`None` if null, misaligned or oversized).
///
/// # Safety
/// A non-null `ptr` must point to `n` readable `i64`s.
unsafe fn words_in(ptr: *const i64, n: usize) -> Option<Vec<i64>> {
    let fits = n.checked_mul(8).is_some_and(|bytes| isize::try_from(bytes).is_ok());
    if ptr.is_null() || !ptr.is_aligned() || !fits {
        return None;
    }
    // SAFETY: non-null, aligned and at most isize::MAX bytes (checked); the caller guarantees
    // `n` readable words.
    Some(unsafe { std::slice::from_raw_parts(ptr, n) }.to_vec())
}

/// Copy `n` `ChildKind` bytes from `ptr` (empty if null: all plain; `None` if oversized).
///
/// # Safety
/// A non-null `ptr` must point to `n` readable bytes.
unsafe fn kinds_in(ptr: *const u8, n: usize) -> Option<Vec<u8>> {
    if ptr.is_null() {
        return Some(Vec::new());
    }
    isize::try_from(n).ok()?;
    // SAFETY: non-null, `u8` is always aligned, `n <= isize::MAX` (checked); the caller
    // guarantees `n` readable bytes.
    Some(unsafe { std::slice::from_raw_parts(ptr, n) }.to_vec())
}

/// Read one slot (`src`, `kinds`) of `n` words (an empty `kinds`: null, all plain).
///
/// # Safety
/// As [`words_in`] and [`kinds_in`].
unsafe fn slot_in(src: *const i64, kinds: *const u8, n: usize) -> Option<(Vec<i64>, Vec<u8>)> {
    // SAFETY: forwarded caller contract.
    unsafe { Some((words_in(src, n)?, kinds_in(kinds, n)?)) }
}

/// Set the sticky trap and yield `None` (an unreadable `key` / `src` pointer).
fn trap_none<T>() -> Option<T> {
    let _ = trap_zero();
    None
}

/// The core's view of a read `kinds` buffer (`None`: all plain).
fn kinds_opt(kinds: &[u8]) -> Option<&[u8]> {
    (!kinds.is_empty()).then_some(kinds)
}

// @sace-calls shape
// @sace-calls stale_handle
/// `(slot, value)` words of `family` container `h`; a non-null `h` that is not one traps.
fn shape_or_stale(h: i64, family: Family) -> Option<(usize, usize)> {
    let shape = words::shape(h, family);
    if shape.is_none() {
        stale_handle(h, 0);
    }
    shape
}

/// `true` if `out` may be written (non-null and aligned); checked before any state change.
fn out_ok(out: *mut i64) -> bool {
    !out.is_null() && out.is_aligned()
}

// @sace-calls trap_with
/// Write `vals` to `out` and return `1`; a failed read (`None`) or bad `out` traps (`0`, `code`).
///
/// # Safety
/// A non-null `out` must point to `vals.len()` writable `i64`s.
unsafe fn words_out(out: *mut i64, vals: Option<Vec<i64>>, code: TrapCode) -> i64 {
    let Some(vals) = vals.filter(|_| out_ok(out)) else {
        return trap_with(code);
    };
    // SAFETY: non-null and aligned (checked); the caller guarantees `vals.len()` writable words.
    unsafe { std::slice::from_raw_parts_mut(out, vals.len()) }.copy_from_slice(&vals);
    1
}

// @sace-calls words_clone
/// O(1) `CoW` alias of a words container (R6); `0` if invalid or a pool.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_words_clone(h: i64) -> i64 {
    pool::words_clone(h)
}

// @sace-calls words_drop
/// Drop one alias (`1` / `0`); the final alias or a pool releases every child (R8).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_words_drop(h: i64) -> i64 {
    pool::words_drop(h)
}

// @sace-calls words_rc
/// Buffer reference count (`1` for a pool, `0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_words_rc(h: i64) -> i64 {
    pool::words_rc(h)
}

// @sace-calls words_len
/// Elements, entries or live pool slots (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_words_len(h: i64) -> i64 {
    pool::words_len(h)
}

// @sace-calls new_buf
// @sace-calls slot_count
/// Empty `List<T>` of `word_count`-word slots (`0` outside `1..=MAX_SLOT_WORDS`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_new_words(word_count: i64) -> i64 {
    words::slot_count(word_count).map_or(0, |w| words::new_buf(words::WordsBuf::List(w, Vec::new())))
}

// @sace-calls seq_push
/// Append a slot (R1), returning the new length (`0` if `h` is invalid).
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_list_push_words(h: i64, src: *const i64, kinds: *const u8) -> i64 {
    // SAFETY: the caller contract covers `src` and `kinds`.
    unsafe { seq_push(h, Family::List, src, kinds) }
}

// @sace-calls shape_or_stale
/// R1 append shared by lists and queues.
///
/// # Safety
/// As [`slot_in`] for the container's slot width.
unsafe fn seq_push(h: i64, family: Family, src: *const i64, kinds: *const u8) -> i64 {
    let Some((w, _)) = shape_or_stale(h, family) else {
        return 0;
    };
    // SAFETY: forwarded caller contract.
    let Some((src, kinds)) = (unsafe { slot_in(src, kinds, w) }) else {
        return trap_zero();
    };
    words::seq_push(h, family, &src, kinds_opt(&kinds))
}

// @sace-calls list_get
/// Borrowed read of slot `idx` into `out` (R5): `1`, or a trap.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_list_get_words(h: i64, idx: i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, words::list_get(h, idx), TrapCode::Bounds) }
}

// @sace-calls list_set
/// Atomic overwrite of slot `idx` (R2): `1`; out of bounds or a null handle is a no-op `0`
/// (P2-17, like `sal_rt_list_set`), a stale handle or bad slot traps.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_list_set_words(h: i64, idx: i64, src: *const i64, kinds: *const u8) -> i64 {
    if h == 0 { return 0; }
    let Some((w, _)) = shape_or_stale(h, Family::List) else {
        return trap_zero();
    };
    // SAFETY: the caller contract covers `src` and `kinds`.
    let Some((src, kinds)) = (unsafe { slot_in(src, kinds, w) }) else {
        return trap_zero();
    };
    words::list_set(h, idx, &src, kinds_opt(&kinds))
}

// @sace-calls map_new
/// Empty insertion-ordered `Map<K, V>` (`0` if a width is outside `1..=MAX_SLOT_WORDS`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_new_words(key_words: i64, val_words: i64) -> i64 {
    match (words::slot_count(key_words), words::slot_count(val_words)) {
        (Some(kw), Some(vw)) => keyed::map_new(kw, vw),
        _ => 0,
    }
}

// @sace-calls trap_none
// @sace-calls shape_or_stale
/// Map key words, or `None` (and a trap unless `h` is null) if `h` is not a words map or `key`
/// is unreadable.
///
/// # Safety
/// As [`words_in`] for the map's key width.
unsafe fn map_key(h: i64, key: *const i64) -> Option<(Vec<i64>, usize)> {
    let (kw, vw) = shape_or_stale(h, Family::Map)?;
    // SAFETY: forwarded caller contract.
    let key = unsafe { words_in(key, kw) }.or_else(trap_none);
    Some((key?, vw))
}

// @sace-calls map_set
/// Insert or overwrite `key -> val` (R1 / R2): `1`, `0` if `h` is invalid, or a trap.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_map_set_words(h: i64, key: *const i64, val: *const i64, val_kinds: *const u8) -> i64 {
    if shape_or_stale(h, Family::Map).is_none() {
        return 0;
    }
    // SAFETY: the caller contract covers `key`, `val` and `val_kinds`.
    let read = unsafe { map_key(h, key).and_then(|(key, vw)| Some((key, slot_in(val, val_kinds, vw)?))) };
    let Some((key, (val, kinds))) = read else {
        return trap_zero();
    };
    keyed::map_set(h, &key, &val, kinds_opt(&kinds))
}

// @sace-calls map_get
/// Borrowed value of `key` into `out` (R5): `1`, or a trap if absent or invalid.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_map_get_words(h: i64, key: *const i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `key` and `out`.
    unsafe { words_out(out, map_key(h, key).and_then(|(key, _)| keyed::map_get(h, &key)), TrapCode::Overflow) }
}

// @sace-calls map_has
/// `1` if `key` is present, else `0`.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_map_has_words(h: i64, key: *const i64) -> i64 {
    // SAFETY: the caller contract covers `key`.
    unsafe { map_key(h, key) }.map_or(0, |(key, _)| keyed::map_has(h, &key))
}

// @sace-calls map_remove
/// Remove `key`, releasing its value's children (R3): `1` / `0`.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_map_remove_words(h: i64, key: *const i64) -> i64 {
    // SAFETY: the caller contract covers `key`.
    unsafe { map_key(h, key) }.map_or(0, |(key, _)| keyed::map_remove(h, &key))
}

// @sace-calls map_key_at
/// Key at insertion position `idx` into `out`: `1`, or a trap.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_map_key_at_words(h: i64, idx: i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, keyed::map_key_at(h, idx), TrapCode::Bounds) }
}

// @sace-calls map_val_at
/// Borrowed value at insertion position `idx` into `out` (R5): `1`, or a trap.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_map_val_at_words(h: i64, idx: i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, keyed::map_val_at(h, idx), TrapCode::Bounds) }
}

// @sace-calls set_new
/// Empty insertion-ordered `Set<T>` (`0` outside `1..=MAX_SLOT_WORDS`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_new_words(word_count: i64) -> i64 {
    words::slot_count(word_count).map_or(0, keyed::set_new)
}

// @sace-calls trap_none
// @sace-calls shape_or_stale
/// Set element words, or `None` (and a trap unless `h` is null) if `h` is not a words set or
/// `src` is unreadable.
///
/// # Safety
/// As [`words_in`] for the set's element width.
unsafe fn set_elem(h: i64, src: *const i64) -> Option<Vec<i64>> {
    let (w, _) = shape_or_stale(h, Family::Set)?;
    // SAFETY: forwarded caller contract.
    unsafe { words_in(src, w) }.or_else(trap_none)
}

// @sace-calls set_insert
/// Insert `src`: `1` if new, `0` if present or `h` is invalid; a bad `src` traps.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_set_insert_words(h: i64, src: *const i64) -> i64 {
    // SAFETY: the caller contract covers `src`.
    unsafe { set_elem(h, src) }.map_or(0, |src| keyed::set_insert(h, &src))
}

// @sace-calls set_contains
/// `1` if `src` is an element, else `0`.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_set_contains_words(h: i64, src: *const i64) -> i64 {
    // SAFETY: the caller contract covers `src`.
    unsafe { set_elem(h, src) }.map_or(0, |src| keyed::set_contains(h, &src))
}

// @sace-calls set_remove
/// Remove `src`: `1` if removed, else `0`.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_set_remove_words(h: i64, src: *const i64) -> i64 {
    // SAFETY: the caller contract covers `src`.
    unsafe { set_elem(h, src) }.map_or(0, |src| keyed::set_remove(h, &src))
}

// @sace-calls set_get_at
/// Element at insertion position `idx` into `out`: `1`, or a trap.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_set_get_at_words(h: i64, idx: i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, keyed::set_get_at(h, idx), TrapCode::Bounds) }
}

/// Empty FIFO `Queue<T>` (`0` outside `1..=MAX_SLOT_WORDS`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_new_words(word_count: i64) -> i64 {
    words::slot_count(word_count).map_or(0, |w| words::new_buf(words::WordsBuf::Queue(w, std::collections::VecDeque::new())))
}

/// Enqueue a slot (R1), returning the new length (`0` if `h` is invalid).
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_queue_push_words(h: i64, src: *const i64, kinds: *const u8) -> i64 {
    // SAFETY: the caller contract covers `src` and `kinds`.
    unsafe { seq_push(h, Family::Queue, src, kinds) }
}

// @sace-calls queue_pop
/// Dequeue the front into `out`, moving its children to the caller (R4): `1`, or a trap
/// (empty, invalid, or bad `out`: nothing is dequeued).
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_queue_pop_words(h: i64, out: *mut i64) -> i64 {
    if !out_ok(out) {
        return trap_zero();
    }
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, words::queue_pop(h), TrapCode::Overflow) }
}

// @sace-calls queue_peek
/// Borrowed front into `out` (R5): `1`, or a trap if empty or invalid.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_queue_peek_words(h: i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, words::queue_peek(h), TrapCode::Overflow) }
}

// @sace-calls pool_new
/// Empty generational `Pool<T>`; `capacity == -1` is the default 65 536 (`0` on a bad width or
/// other negative capacity).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_new_words(word_count: i64, capacity: i64) -> i64 {
    let cap = if capacity == -1 { Some(super::pool::DEFAULT_POOL_CAPACITY) } else { usize::try_from(capacity).ok() };
    words::slot_count(word_count).zip(cap).map_or(0, |(w, cap)| pool::pool_new(w, cap))
}

// @sace-calls pool_alloc
/// Allocate a slot holding `src` (R1): its `Id`, or `-1` (full, invalid, or a trapping bad slot).
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_pool_alloc_words(h: i64, src: *const i64, kinds: *const u8) -> i64 {
    let Some((w, _)) = shape_or_stale(h, Family::Pool) else {
        return -1;
    };
    // SAFETY: the caller contract covers `src` and `kinds`.
    let Some((src, kinds)) = (unsafe { slot_in(src, kinds, w) }) else {
        let _ = trap_zero();
        return -1;
    };
    pool::pool_alloc(h, &src, kinds_opt(&kinds))
}

// @sace-calls pool_get
/// Borrowed read of live slot `id` into `out` (R5): `1`, or a trap.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_pool_get_words(h: i64, id: i64, out: *mut i64) -> i64 {
    // SAFETY: the caller contract covers `out`.
    unsafe { words_out(out, pool::pool_get(h, id), TrapCode::Overflow) }
}

// @sace-calls pool_set
/// Overwrite live slot `id` (R2): `1`, `0` if stale or invalid, or a trap on a bad slot.
/// # Safety
/// See the module docs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_pool_set_words(h: i64, id: i64, src: *const i64, kinds: *const u8) -> i64 {
    let Some((w, _)) = shape_or_stale(h, Family::Pool) else {
        return 0;
    };
    // SAFETY: the caller contract covers `src` and `kinds`.
    let Some((src, kinds)) = (unsafe { slot_in(src, kinds, w) }) else {
        return trap_zero();
    };
    pool::pool_set(h, id, &src, kinds_opt(&kinds))
}

// @sace-calls pool_free
/// Free live slot `id`, releasing its children (R3): `1` / `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_free_words(h: i64, id: i64) -> i64 {
    pool::pool_free(h, id)
}

// @sace-calls pool_is_live
/// `1` if `id` names a live slot, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_is_live_words(h: i64, id: i64) -> i64 {
    pool::pool_is_live(h, id)
}

// @sace-calls pool_capacity
/// Hard slot capacity (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_capacity_words(h: i64) -> i64 {
    pool::pool_capacity(h)
}
