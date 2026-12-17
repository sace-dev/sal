//! Deterministic handle-based Copy-on-Write `List` and insertion-ordered `Map` C-ABI runtime
//! operations plus live allocation accounting.

use super::cow::{
    cow_alloc, cow_clone_live, cow_drop_live, cow_get, cow_get_mut_isolated, cow_live_buffers,
    cow_rc_live,
};
use super::ordered::{OrderedMap, count_i64, stale_handle, trap_zero};
use super::decimal::trap_with;
use super::with_state;
use sal_mir::trap::TrapCode;

/// Allocate an empty `List<I64>` (`rc == 1`) and return its handle (`>= 1`, or `0` on exhaustion).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.lists, &mut st.next_handle, Vec::new()))
}

// @sace-calls cow_clone_live
/// Create an O(1) zero-copy CoW alias of a `List<I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_live(&mut st.lists, handle, &mut st.next_handle))
}

// @sace-calls cow_drop_live
/// Drop a `List<I64>` handle, decrementing `rc` and freeing its buffer at `rc == 0` (`1` or `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_drop(handle: i64) -> i64 {
    with_state(|st| cow_drop_live(&mut st.lists, handle))
}

// @sace-calls cow_rc_live
/// Return the current reference count of a `List<I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_rc(handle: i64) -> i64 {
    with_state(|st| cow_rc_live(&st.lists, handle))
}

/// Append `val` to a `List<I64>` (in-place if `rc == 1`, CoW split if `rc > 1`), returning new length.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_push(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(list) = cow_get_mut_isolated(&mut st.lists, handle) else {
            return stale_handle(handle, 0);
        };
        list.push(val);
        count_i64(list.len())
    })
}

/// Return the number of elements in a `List<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_len(handle: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.lists, handle)
            .map_or_else(|| stale_handle(handle, 0), |items| count_i64(items.len()))
    })
}

// @sace-calls trap_with
/// Read element at `idx` in a `List<I64>`, trapping (sticky error + `0`) on an invalid handle
/// ([`TrapCode::Overflow`]) or an out-of-bounds index ([`TrapCode::Bounds`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_get(handle: i64, idx: i64) -> i64 {
    with_state(|st| match cow_get(&st.lists, handle) {
        Some(items) => usize::try_from(idx).ok().and_then(|i| items.get(i).copied()).unwrap_or_else(|| trap_with(TrapCode::Bounds)),
        None => trap_zero(),
    })
}

/// Write `val` at `idx` in a `List<I64>` (in-place if `rc == 1`, CoW split if `rc > 1`).
///
/// Out-of-bounds writes (negative indices included) fail atomically (`0`) without splitting a
/// shared buffer; a stale handle traps first, whatever the index (P2-1).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_set(handle: i64, idx: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(len) = cow_get(&st.lists, handle).map(Vec::len) else {
            return stale_handle(handle, 0);
        };
        let Some(i) = usize::try_from(idx).ok().filter(|&i| i < len) else {
            return 0;
        };
        let Some(slot) =
            cow_get_mut_isolated(&mut st.lists, handle).and_then(|items| items.get_mut(i))
        else {
            return 0;
        };
        *slot = val;
        1
    })
}

/// Allocate an empty deterministic insertion-ordered `Map<I64, I64>` (`rc == 1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.maps, &mut st.next_handle, OrderedMap::default()))
}

// @sace-calls cow_clone_live
/// Create an O(1) zero-copy CoW alias of a `Map<I64, I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_live(&mut st.maps, handle, &mut st.next_handle))
}

// @sace-calls cow_drop_live
/// Drop a `Map<I64, I64>` handle, decrementing `rc` and freeing its buffer at `rc == 0` (`1` or `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_drop(handle: i64) -> i64 {
    with_state(|st| cow_drop_live(&mut st.maps, handle))
}

// @sace-calls cow_rc_live
/// Return the current reference count of a `Map<I64, I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_rc(handle: i64) -> i64 {
    with_state(|st| cow_rc_live(&st.maps, handle))
}

/// Insert or overwrite `key -> val` in `Map<I64, I64>` (in-place if `rc == 1`, CoW split if `rc > 1`).
///
/// Overwriting an existing key keeps its original insertion position.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_set(handle: i64, key: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(map) = cow_get_mut_isolated(&mut st.maps, handle) else {
            return stale_handle(handle, 0);
        };
        map.insert(key, val);
        1
    })
}

/// Look up `key` in `Map<I64, I64>`, trapping (sticky error + `0`) if absent or invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_get(handle: i64, key: i64) -> i64 {
    with_state(|st| {
        let Some(val) = cow_get(&st.maps, handle).and_then(|map| map.get(key)) else {
            super::decimal::set_arith_error_flag();
            return 0;
        };
        val
    })
}

/// Return `1` if `key` is present in `Map<I64, I64>`, otherwise `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_has(handle: i64, key: i64) -> i64 {
    with_state(|st| cow_get(&st.maps, handle).map_or_else(|| stale_handle(handle, 0), |map| i64::from(map.contains_key(key))))
}

/// Return the number of entries in `Map<I64, I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_len(handle: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.maps, handle)
            .map_or_else(|| stale_handle(handle, 0), |map| count_i64(map.len()))
    })
}

/// Remove `key` from `Map<I64, I64>` preserving the insertion order of the remaining entries.
///
/// Returns `1` if removed, `0` if absent or invalid; absent keys never split a shared buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_remove(handle: i64, key: i64) -> i64 {
    with_state(|st| {
        match cow_get(&st.maps, handle) {
            None => return stale_handle(handle, 0),
            Some(map) if !map.contains_key(key) => return 0,
            Some(_) => {}
        }
        cow_get_mut_isolated(&mut st.maps, handle).map_or(0, |map| i64::from(map.remove(key)))
    })
}

// @sace-calls trap_with
/// Return the key at insertion-order position `idx`, trapping (sticky error + `0`) on invalid
/// handle ([`TrapCode::Overflow`]) or out-of-bounds index ([`TrapCode::Bounds`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_key_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| match cow_get(&st.maps, handle) {
        Some(map) => map.entry_at(idx).map_or_else(|| trap_with(TrapCode::Bounds), |(key, _)| key),
        None => trap_zero(),
    })
}

// @sace-calls trap_with
/// Return the value at insertion-order position `idx`, trapping (sticky error + `0`) on invalid
/// handle ([`TrapCode::Overflow`]) or out-of-bounds index ([`TrapCode::Bounds`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_val_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| match cow_get(&st.maps, handle) {
        Some(map) => map.entry_at(idx).map_or_else(|| trap_with(TrapCode::Bounds), |(_, val)| val),
        None => trap_zero(),
    })
}

// @sace-calls live
/// Return total live backing allocations
/// (`list_bufs + map_bufs + set_bufs + queue_bufs + pools + decimals + bytes + owns`, plus
/// `SAL-7` words buffers and pools).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_live_allocations() -> i64 {
    with_state(|st| {
        let total = cow_live_buffers(&st.lists)
            .saturating_add(cow_live_buffers(&st.maps))
            .saturating_add(cow_live_buffers(&st.sets))
            .saturating_add(cow_live_buffers(&st.queues))
            .saturating_add(st.pools.len())
            .saturating_add(st.decimals.len())
            .saturating_add(st.bytes.len())
            .saturating_add(cow_live_buffers(&st.owns))
            .saturating_add(st.words.live());
        count_i64(total)
    })
}

// @sace-calls release_any
/// Compiler-inserted release (the native `SAL-MIR` scope-exit pass): drop compiler-owned `handle`
/// unless it is null or `keep` (the value that just overwrote it). Unlike the trapping `*_drop`
/// builtins (P1-27), an already dropped or stale handle is a silent no-op, so an explicit user
/// drop followed by the scope exit never double-frees or traps. `1` if released, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_handle_release(handle: i64, keep: i64) -> i64 {
    if handle == 0 || handle == keep {
        return 0;
    }
    with_state(|st| super::words_pool::release_any(st, handle))
}

// @sace-calls clone_str
/// `ChildKind::Str` retain of `String` `handle` (also the `R5` copy of a `String` read from a
/// container): an independently owned equal `String` (a fresh copy, released on its own), the
/// handle itself if it is null or an interned literal (immortal), or `0` (and a trap) if stale.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_clone(handle: i64) -> i64 {
    if handle == 0 {
        return 0;
    }
    with_state(|st| super::words::clone_str(st, handle).unwrap_or_else(|| stale_handle(handle, 0)))
}

/// Live `String` buffers, interned literals included (`sal_rt_live_allocations` excludes them).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_live_strings() -> i64 {
    with_state(|st| count_i64(st.strings.len()))
}
