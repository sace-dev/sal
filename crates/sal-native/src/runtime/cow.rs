//! Deterministic reference-counted Copy-on-Write (`rc == 1` in-place, `rc > 1` clone)
//! buffer table matching `SAL.MvsMemory.IsolateSpec`.
//!
//! Buffers live in an indexed slab (`Vec<Option<RcBuf<T>>>`) with a deterministic LIFO free
//! list, so every buffer access after the handle lookup is a direct index. Slab slots are
//! internal and unobservable: the public handle space (shared `next_handle`, `0` is null,
//! stale handles fail closed) is unchanged.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

pub struct RcBuf<T> {
    rc: usize,
    data: T,
}

/// Handle-indirect table of reference-counted buffers with deterministic copy-on-write isolation
/// and immediate zero-GC reclamation when `rc` reaches `0`.
///
/// Invariant: a slot index is in `free` iff its `bufs` entry is `None`, so
/// `bufs.len() - free.len()` is the exact number of live buffers.
pub struct CowTable<T> {
    handles: BTreeMap<i64, usize>,
    bufs: Vec<Option<RcBuf<T>>>,
    free: Vec<usize>,
}

pub const fn cow_new<T>() -> CowTable<T> {
    CowTable {
        handles: BTreeMap::new(),
        bufs: Vec::new(),
        free: Vec::new(),
    }
}

pub fn cow_clear<T>(table: &mut CowTable<T>) {
    table.handles.clear();
    table.bufs.clear();
    table.free.clear();
}

/// Store `buf` in the most recently freed slot (LIFO) or a fresh slot, returning its index.
fn slab_put<T>(table: &mut CowTable<T>, buf: RcBuf<T>) -> usize {
    if let Some(slot) = table.free.pop()
        && let Some(cell) = table.bufs.get_mut(slot)
    {
        *cell = Some(buf);
        return slot;
    }
    table.bufs.push(Some(buf));
    table.bufs.len().saturating_sub(1)
}

/// Remove the buffer in `slot` (dropping its data immediately) and recycle the slot.
fn slab_free<T>(table: &mut CowTable<T>, slot: usize) -> bool {
    let Some(buf) = table.bufs.get_mut(slot).and_then(Option::take) else {
        return false;
    };
    drop(buf);
    table.free.push(slot);
    true
}

fn slab_get_mut<T>(table: &mut CowTable<T>, slot: usize) -> Option<&mut RcBuf<T>> {
    table.bufs.get_mut(slot).and_then(Option::as_mut)
}

fn buf_of<T>(table: &CowTable<T>, handle: i64) -> Option<&RcBuf<T>> {
    let &slot = table.handles.get(&handle)?;
    table.bufs.get(slot).and_then(Option::as_ref)
}

// @sace-calls slab_put
/// Allocate a fresh handle bound to a new `rc == 1` buffer holding `data` (`0` on exhaustion).
pub fn cow_alloc<T>(table: &mut CowTable<T>, next_handle: &mut i64, data: T) -> i64 {
    let handle = *next_handle;
    let Some(next) = handle.checked_add(1) else {
        return 0;
    };
    *next_handle = next;
    let slot = slab_put(table, RcBuf { rc: 1, data });
    table.handles.insert(handle, slot);
    handle
}

// @sace-calls slab_get_mut
/// O(1) zero-copy alias: point a newly allocated handle at the same backing buffer and increment `rc`.
pub fn cow_clone_handle<T>(
    table: &mut CowTable<T>,
    src_handle: i64,
    next_handle: &mut i64,
) -> i64 {
    let Some(&slot) = table.handles.get(&src_handle) else {
        return 0;
    };
    let Some(buf) = slab_get_mut(table, slot) else {
        return 0;
    };
    let Some(next_rc) = buf.rc.checked_add(1) else {
        return 0;
    };
    let new_handle = *next_handle;
    let Some(next_id) = new_handle.checked_add(1) else {
        return 0;
    };
    *next_handle = next_id;
    buf.rc = next_rc;
    table.handles.insert(new_handle, slot);
    new_handle
}

// @sace-calls slab_free
/// Remove `handle`, decrement `rc`, and immediately free the backing buffer at `rc == 0`.
pub fn cow_drop_handle<T>(table: &mut CowTable<T>, handle: i64) -> bool {
    let Some(slot) = table.handles.remove(&handle) else {
        return false;
    };
    let should_free = slab_get_mut(table, slot).is_some_and(|buf| {
        buf.rc = buf.rc.saturating_sub(1);
        buf.rc == 0
    });
    if should_free {
        let _ = slab_free(table, slot);
    }
    true
}

// @sace-calls buf_of
pub fn cow_ref_count<T>(table: &CowTable<T>, handle: i64) -> usize {
    buf_of(table, handle).map_or(0, |buf| buf.rc)
}

pub fn cow_get<T>(table: &CowTable<T>, handle: i64) -> Option<&T> {
    buf_of(table, handle).map(|buf| &buf.data)
}

pub fn cow_live_buffers<T>(table: &CowTable<T>) -> usize {
    table.bufs.len().saturating_sub(table.free.len())
}

/// Obtain mutable access with true copy-on-write semantics:
/// - `rc == 1`: mutates in place (zero allocation, same slab slot).
/// - `rc > 1`: clones into a fresh `rc == 1` slot, then decrements the shared `rc` and
///   repoints `handle`.
pub fn cow_get_mut_isolated<T: Clone>(
    table: &mut CowTable<T>,
    handle: i64,
) -> Option<&mut T> {
    let mut slot = *table.handles.get(&handle)?;
    let buf = slab_get_mut(table, slot)?;
    if buf.rc > 1 {
        let data = buf.data.clone();
        buf.rc = buf.rc.saturating_sub(1);
        slot = slab_put(table, RcBuf { rc: 1, data });
        table.handles.insert(handle, slot);
    }
    slab_get_mut(table, slot).map(|buf| &mut buf.data)
}

/// Direct-ownership mutable access: one handle lookup and one slab index, no clone path.
///
/// Returns `None` (the caller traps) unless `handle` is live with `rc == 1`.
pub fn cow_get_mut_unique<T>(table: &mut CowTable<T>, handle: i64) -> Option<&mut T> {
    let &slot = table.handles.get(&handle)?;
    let buf = slab_get_mut(table, slot)?;
    (buf.rc == 1).then_some(&mut buf.data)
}

/// Direct free of an `Exclusive` handle: requires `rc == 1`, then removes the handle and its
/// buffer. Null, stale or aliased (`rc > 1`) handles return `false` and change nothing.
pub fn cow_drop_direct<T>(table: &mut CowTable<T>, handle: i64) -> bool {
    if buf_of(table, handle).is_none_or(|buf| buf.rc != 1) {
        return false;
    }
    table
        .handles
        .remove(&handle)
        .is_some_and(|slot| slab_free(table, slot))
}

// @sace-calls buf_of
/// The slab slot live `handle` is bound to. Slots are internal: two handles sharing one are
/// aliases of one buffer, which equality may short-circuit without exposing an address.
pub fn cow_slot<T>(table: &CowTable<T>, handle: i64) -> Option<usize> {
    buf_of(table, handle)?;
    table.handles.get(&handle).copied()
}

/// `rc` of the buffer in slab slot `slot` (`0` for a free or unknown slot).
pub fn cow_slot_rc<T>(table: &CowTable<T>, slot: usize) -> usize {
    table.bufs.get(slot).and_then(Option::as_ref).map_or(0, |buf| buf.rc)
}

// @sace-calls slab_get_mut
/// Mutable access to the possibly shared buffer behind `handle`, with its `rc`. Only for
/// metadata outside the observable value (a `Secret` mark); value writes use the isolating
/// or unique accessors.
pub fn cow_get_mut_shared<T>(table: &mut CowTable<T>, handle: i64) -> Option<(&mut T, usize)> {
    let &slot = table.handles.get(&handle)?;
    slab_get_mut(table, slot).map(|buf| (&mut buf.data, buf.rc))
}

// @sace-calls slab_get_mut
/// Release one alias: remove `handle` and decrement `rc`, handing the data back (its slot
/// recycled) once `rc` reaches `0`. `None`: `handle` was not live; `Some(None)`: still shared.
pub fn cow_release<T>(table: &mut CowTable<T>, handle: i64) -> Option<Option<T>> {
    let slot = table.handles.remove(&handle)?;
    let buf = slab_get_mut(table, slot)?;
    buf.rc = buf.rc.saturating_sub(1);
    if buf.rc > 0 {
        return Some(None);
    }
    let data = table.bufs.get_mut(slot).and_then(Option::take).map(|buf| buf.data);
    table.free.push(slot);
    Some(data)
}

/// Every live buffer, mutably (reclamation zeroes secret ones before the table is cleared).
pub fn cow_buffers_mut<T>(table: &mut CowTable<T>) -> impl Iterator<Item = &mut T> {
    table.bufs.iter_mut().flatten().map(|buf| &mut buf.data)
}

// @sace-calls cow_clone_handle
// @sace-calls stale_handle
/// [`cow_clone_handle`] for a C-ABI op: a non-null handle that is not live traps (fail closed).
pub fn cow_clone_live<T>(table: &mut CowTable<T>, handle: i64, next_handle: &mut i64) -> i64 {
    match cow_clone_handle(table, handle, next_handle) {
        0 => super::ordered::stale_handle(handle, 0),
        alias => alias,
    }
}

// @sace-calls cow_drop_handle
// @sace-calls live_or_stale
/// [`cow_drop_handle`] for a C-ABI op (`1` / `0`): dropping a non-null handle that is not live
/// (a double drop, a stale or foreign handle) traps; dropping null `0` is a no-op.
pub fn cow_drop_live<T>(table: &mut CowTable<T>, handle: i64) -> i64 {
    super::ordered::live_or_stale(cow_drop_handle(table, handle), handle)
}

// @sace-calls cow_ref_count
// @sace-calls stale_handle
// @sace-calls count_i64
/// [`cow_ref_count`] for a C-ABI op: a non-null handle that is not live traps (`0`).
pub fn cow_rc_live<T>(table: &CowTable<T>, handle: i64) -> i64 {
    match cow_ref_count(table, handle) {
        0 => super::ordered::stale_handle(handle, 0),
        rc => super::ordered::count_i64(rc),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slab_reuses_freed_slots_lifo_and_counts_exactly() {
        let mut table = cow_new::<Vec<i64>>();
        let mut next = 1;
        let a = cow_alloc(&mut table, &mut next, vec![1]);
        let b = cow_alloc(&mut table, &mut next, vec![2]);
        let c = cow_alloc(&mut table, &mut next, vec![3]);
        assert_eq!((a, b, c, cow_live_buffers(&table)), (1, 2, 3, 3));
        assert!(cow_drop_direct(&mut table, a));
        assert!(cow_drop_handle(&mut table, c));
        assert_eq!((cow_live_buffers(&table), table.free.clone()), (1, vec![0, 2]));
        let d = cow_alloc(&mut table, &mut next, vec![4]);
        assert_eq!((d, table.handles.get(&d).copied()), (4, Some(2)));
        assert_eq!((cow_get(&table, a), cow_get(&table, d)), (None, Some(&vec![4])));
        assert_eq!(cow_live_buffers(&table), 2);
        cow_clear(&mut table);
        assert_eq!((cow_live_buffers(&table), cow_get(&table, b)), (0, None));
    }

    #[test]
    fn isolation_and_unique_paths_respect_rc() {
        let mut table = cow_new::<Vec<i64>>();
        let mut next = 1;
        let h = cow_alloc(&mut table, &mut next, vec![7]);
        let alias = cow_clone_handle(&mut table, h, &mut next);
        assert_eq!((cow_ref_count(&table, h), cow_live_buffers(&table)), (2, 1));
        assert!(cow_get_mut_unique(&mut table, h).is_none());
        assert!(!cow_drop_direct(&mut table, alias));
        assert_eq!(cow_ref_count(&table, alias), 2);
        if let Some(items) = cow_get_mut_isolated(&mut table, h) {
            items.push(8);
        }
        assert_eq!((cow_ref_count(&table, h), cow_ref_count(&table, alias)), (1, 1));
        assert_eq!((cow_get(&table, h), cow_get(&table, alias)), (Some(&vec![7, 8]), Some(&vec![7])));
        if let Some(items) = cow_get_mut_unique(&mut table, h) {
            items.push(9);
        }
        assert_eq!(cow_get(&table, h), Some(&vec![7, 8, 9]));
        assert!(cow_drop_direct(&mut table, h) && cow_drop_direct(&mut table, alias));
        assert!(!cow_drop_direct(&mut table, h) && !cow_drop_direct(&mut table, 0));
        assert_eq!(cow_live_buffers(&table), 0);
    }

    /// Aliases share one slot; releasing hands the data back only with the last alias, and
    /// shared mutable access never isolates (or copies) the buffer.
    #[test]
    fn release_returns_data_only_at_rc_zero_and_slots_identify_aliases() {
        let mut table = cow_new::<Vec<i64>>();
        let mut next = 1;
        let h = cow_alloc(&mut table, &mut next, vec![5]);
        let alias = cow_clone_handle(&mut table, h, &mut next);
        let other = cow_alloc(&mut table, &mut next, vec![5]);
        assert_eq!((cow_slot(&table, h), cow_slot(&table, alias)), (Some(0), Some(0)));
        assert_ne!(cow_slot(&table, other), cow_slot(&table, h), "equal data, distinct buffers");
        assert_eq!((cow_slot_rc(&table, 0), cow_slot_rc(&table, 9), cow_slot(&table, 0)), (2, 0, None));
        if let Some((data, rc)) = cow_get_mut_shared(&mut table, alias) {
            data.push(6);
            assert_eq!(rc, 2);
        }
        assert_eq!((cow_get(&table, h), cow_live_buffers(&table)), (Some(&vec![5, 6]), 2));
        assert_eq!(cow_release(&mut table, h), Some(None), "still shared");
        assert_eq!(cow_release(&mut table, h), None, "a released alias is no longer live");
        assert_eq!(cow_release(&mut table, alias), Some(Some(vec![5, 6])));
        assert_eq!((cow_live_buffers(&table), table.free.clone()), (1, vec![0]));
        assert_eq!(cow_buffers_mut(&mut table).map(|d| d.len()).collect::<Vec<_>>(), [1]);
    }
}
