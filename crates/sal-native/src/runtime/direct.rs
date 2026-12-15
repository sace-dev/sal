//! Direct-ownership runtime paths (`SAL_1_1_4_OWNERSHIP.md` §3) for container handles the MIR
//! uniqueness pass proved `Exclusive`: `InPlaceReuse` mutations with no clone path and
//! `DirectFree` drops with no shared-count bookkeeping.
//!
//! Every path re-checks `rc == 1` (one load and compare) as defense in depth. A null, stale,
//! wrong-kind or aliased (`rc > 1`) handle never mutates or frees anything: it sets the sticky
//! runtime trap and returns `0` (`trap_zero`), so an analysis bug fails loudly instead of
//! silently corrupting an alias (the model's `InvInPlaceExclusive` / `InvDirectFreeExclusive`).
//!
//! Return conventions match the copy-on-write twins in `collections.rs` / `ordered.rs`. The C-ABI exports
//! live in `direct_abi.rs`: `forbid(unsafe_code)` here also rejects `#[unsafe(no_mangle)]`.

#![forbid(unsafe_code)]

use super::cow::{CowTable, cow_drop_direct, cow_get_mut_unique};
use super::ordered::{count_i64, trap_zero};
use super::with_state;
use std::collections::VecDeque;

/// Map a direct free's outcome to the C-ABI result: `1` if freed, else trap with `0`.
fn freed_or_trap(freed: bool) -> i64 {
    if freed { 1 } else { trap_zero() }
}

// @sace-calls cow_drop_direct
// @sace-calls freed_or_trap
/// Directly free the `rc == 1` buffer behind `handle` in the table chosen by `table`.
fn drop_direct_in<T>(table: impl FnOnce(&mut super::RuntimeState) -> &mut CowTable<T>, handle: i64) -> i64 {
    with_state(|st| freed_or_trap(cow_drop_direct(table(st), handle)))
}

// @sace-calls cow_get_mut_unique
/// In-place `push` on an `Exclusive` `List<I64>`, returning the new length.
pub fn direct_list_push(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.lists, handle).map_or_else(trap_zero, |list| {
            list.push(val);
            count_i64(list.len())
        })
    })
}

// @sace-calls cow_get_mut_unique
/// In-place write at `idx` on an `Exclusive` `List<I64>` (`1`, or `0` when out of bounds).
pub fn direct_list_set(handle: i64, idx: i64, val: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.lists, handle).map_or_else(trap_zero, |list| {
            let slot = usize::try_from(idx).ok().and_then(|i| list.get_mut(i));
            slot.map_or(0, |slot| {
                *slot = val;
                1
            })
        })
    })
}

// @sace-calls cow_get_mut_unique
/// In-place insert-or-overwrite on an `Exclusive` `Map<I64, I64>` (`1`).
pub fn direct_map_set(handle: i64, key: i64, val: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.maps, handle).map_or_else(trap_zero, |map| {
            map.insert(key, val);
            1
        })
    })
}

// @sace-calls cow_get_mut_unique
/// In-place removal on an `Exclusive` `Map<I64, I64>` (`1` if removed, `0` if absent).
pub fn direct_map_remove(handle: i64, key: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.maps, handle).map_or_else(trap_zero, |map| i64::from(map.remove(key)))
    })
}

// @sace-calls cow_get_mut_unique
/// In-place insert on an `Exclusive` `Set<I64>` (`1` if newly inserted, `0` if present).
pub fn direct_set_insert(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.sets, handle).map_or_else(trap_zero, |set| i64::from(set.insert(val, ())))
    })
}

// @sace-calls cow_get_mut_unique
/// In-place removal on an `Exclusive` `Set<I64>` (`1` if removed, `0` if absent).
pub fn direct_set_remove(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.sets, handle).map_or_else(trap_zero, |set| i64::from(set.remove(val)))
    })
}

// @sace-calls cow_get_mut_unique
/// In-place enqueue on an `Exclusive` `Queue<I64>`, returning the new length.
pub fn direct_queue_push(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.queues, handle).map_or_else(trap_zero, |queue| {
            queue.push_back(val);
            count_i64(queue.len())
        })
    })
}

// @sace-calls cow_get_mut_unique
/// In-place dequeue on an `Exclusive` `Queue<I64>`; an empty queue traps like the copy-on-write twin.
pub fn direct_queue_pop(handle: i64) -> i64 {
    with_state(|st| {
        cow_get_mut_unique(&mut st.queues, handle)
            .and_then(VecDeque::pop_front)
            .unwrap_or_else(trap_zero)
    })
}

// @sace-calls drop_direct_in
/// Directly free an `Exclusive` `List<I64>` (`1`, or trap with `0`).
pub fn direct_list_drop(handle: i64) -> i64 {
    drop_direct_in(|st| &mut st.lists, handle)
}

// @sace-calls drop_direct_in
/// Directly free an `Exclusive` `Map<I64, I64>` (`1`, or trap with `0`).
pub fn direct_map_drop(handle: i64) -> i64 {
    drop_direct_in(|st| &mut st.maps, handle)
}

// @sace-calls drop_direct_in
/// Directly free an `Exclusive` `Set<I64>` (`1`, or trap with `0`).
pub fn direct_set_drop(handle: i64) -> i64 {
    drop_direct_in(|st| &mut st.sets, handle)
}

// @sace-calls drop_direct_in
/// Directly free an `Exclusive` `Queue<I64>` (`1`, or trap with `0`).
pub fn direct_queue_drop(handle: i64) -> i64 {
    drop_direct_in(|st| &mut st.queues, handle)
}
