//! C-ABI exports of the direct-ownership runtime paths. This module holds only the
//! `#[unsafe(no_mangle)]` export attributes (the sole `unsafe` tokens the ownership design
//! allows); every operation is implemented in `forbid(unsafe_code)` `direct.rs`.
//!
//! Each export traps (sticky runtime error + `0`) on a null, stale, wrong-kind or aliased
//! (`rc != 1`) handle without touching any buffer.

use super::direct;

// @sace-calls direct_list_push
/// In-place `listPush` on an `Exclusive` (`rc == 1`) `List<I64>`, returning the new length.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_push_unique(handle: i64, val: i64) -> i64 {
    direct::direct_list_push(handle, val)
}

// @sace-calls direct_list_set
/// In-place `listSet` on an `Exclusive` `List<I64>` (`1`, or `0` when `idx` is out of bounds).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_set_unique(handle: i64, idx: i64, val: i64) -> i64 {
    direct::direct_list_set(handle, idx, val)
}

// @sace-calls direct_map_set
/// In-place `mapSet` on an `Exclusive` `Map<I64, I64>` (`1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_set_unique(handle: i64, key: i64, val: i64) -> i64 {
    direct::direct_map_set(handle, key, val)
}

// @sace-calls direct_map_remove
/// In-place `mapRemove` on an `Exclusive` `Map<I64, I64>` (`1` if removed, `0` if absent).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_remove_unique(handle: i64, key: i64) -> i64 {
    direct::direct_map_remove(handle, key)
}

// @sace-calls direct_set_insert
/// In-place `setInsert` on an `Exclusive` `Set<I64>` (`1` if newly inserted, `0` if present).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_insert_unique(handle: i64, val: i64) -> i64 {
    direct::direct_set_insert(handle, val)
}

// @sace-calls direct_set_remove
/// In-place `setRemove` on an `Exclusive` `Set<I64>` (`1` if removed, `0` if absent).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_remove_unique(handle: i64, val: i64) -> i64 {
    direct::direct_set_remove(handle, val)
}

// @sace-calls direct_queue_push
/// In-place `queuePush` on an `Exclusive` `Queue<I64>`, returning the new length.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_push_unique(handle: i64, val: i64) -> i64 {
    direct::direct_queue_push(handle, val)
}

// @sace-calls direct_queue_pop
/// In-place `queuePop` on an `Exclusive` `Queue<I64>` (an empty queue also traps).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_pop_unique(handle: i64) -> i64 {
    direct::direct_queue_pop(handle)
}

// @sace-calls direct_list_drop
/// Directly free an `Exclusive` `List<I64>` and its buffer (`1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_list_drop_direct(handle: i64) -> i64 {
    direct::direct_list_drop(handle)
}

// @sace-calls direct_map_drop
/// Directly free an `Exclusive` `Map<I64, I64>` and its buffer (`1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_map_drop_direct(handle: i64) -> i64 {
    direct::direct_map_drop(handle)
}

// @sace-calls direct_set_drop
/// Directly free an `Exclusive` `Set<I64>` and its buffer (`1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_drop_direct(handle: i64) -> i64 {
    direct::direct_set_drop(handle)
}

// @sace-calls direct_queue_drop
/// Directly free an `Exclusive` `Queue<I64>` and its buffer (`1`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_drop_direct(handle: i64) -> i64 {
    direct::direct_queue_drop(handle)
}
