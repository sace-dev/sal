//! Deterministic insertion-ordered [`Ordered<K, V>`] table backing both single-word `Map`/`Set`
//! and multi-word `SAL-7` `WordsMap`/`WordsSet`, plus CoW `Set<I64>` and FIFO `Queue<I64>`
//! C-ABI runtime operations.

use super::cow::{cow_alloc, cow_clone_live, cow_drop_live, cow_get, cow_get_mut_isolated, cow_rc_live};
use super::decimal::set_arith_error_flag;
use super::tomb::Tomb;
use super::with_state;
use std::borrow::Borrow;
use std::collections::{BTreeMap, VecDeque};

/// Insertion-ordered table keyed by `K`: `entries` keep first-insertion order (removals leave
/// tombstones, see [`Tomb`]), `index` maps each key to its slot for `O(log n)` lookup.
#[derive(Clone)]
pub struct Ordered<K, V> {
    entries: Tomb<(K, V)>,
    index: BTreeMap<K, usize>,
}

/// Insertion-ordered `Map<I64, I64>`.
pub type OrderedMap = Ordered<i64, i64>;

/// Insertion-ordered `Set<I64>`.
pub type OrderedSet = Ordered<i64, ()>;

impl<K, V> Default for Ordered<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> Ordered<K, V> {
    pub const fn new() -> Self {
        Self { entries: Tomb::new(), index: BTreeMap::new() }
    }

    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    // @sace-calls nth
    /// The entry at live insertion-order position `idx`.
    pub fn entry_at_ref(&self, idx: i64) -> Option<&(K, V)> {
        self.entries.nth(usize::try_from(idx).ok()?)
    }

    // @sace-calls iter
    pub(crate) fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.entries.iter().map(|(_, (_, val))| val)
    }

    // @sace-calls iter_mut
    pub(crate) fn values_mut(&mut self) -> impl Iterator<Item = &mut V> + '_ {
        self.entries.iter_mut().map(|(_, val)| val)
    }
}

impl<K: Ord + Clone, V> Ordered<K, V> {
    pub fn contains_key_ref<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.index.contains_key(key)
    }

    pub fn get_ref<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        let &pos = self.index.get(key)?;
        self.entries.get(pos).map(|(_, val)| val)
    }

    // @sace-calls get_mut
    // @sace-calls push
    /// Insert `key -> val`; an existing key keeps its position and its displaced value is
    /// returned without allocating a new key.
    pub fn insert_replacing<Q: Ord + ?Sized>(
        &mut self,
        key: &Q,
        make_key: impl FnOnce() -> K,
        val: V,
    ) -> Option<V>
    where
        K: Borrow<Q>,
    {
        if let Some(slot) = self.index.get(key).and_then(|&pos| self.entries.get_mut(pos)) {
            return Some(std::mem::replace(&mut slot.1, val));
        }
        let owned = make_key();
        let pos = self.entries.push((owned.clone(), val));
        self.index.insert(owned, pos);
        None
    }

    // @sace-calls iter
    // @sace-calls take
    // @sace-calls needs_compact
    // @sace-calls compact
    /// Remove `key` in `O(log n)` (amortized): its slot becomes a tombstone, keeping survivor
    /// order exact; slots are compacted and re-indexed once tombstones dominate.
    pub fn remove_entry<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let pos = self.index.remove(key)?;
        let (_, val) = self.entries.take(pos)?;
        if self.entries.needs_compact() {
            self.entries.compact();
            self.index = self.entries.iter().map(|(pos, (k, _))| (k.clone(), pos)).collect();
        }
        Some(val)
    }
}

impl<V: Copy> Ordered<i64, V> {
    pub fn get(&self, key: i64) -> Option<V> {
        self.get_ref(&key).copied()
    }

    pub fn contains_key(&self, key: i64) -> bool {
        self.contains_key_ref(&key)
    }

    /// Insert `key -> val`; returns `true` iff `key` was newly inserted.
    pub fn insert(&mut self, key: i64, val: V) -> bool {
        self.insert_replacing(&key, || key, val).is_none()
    }

    pub fn remove(&mut self, key: i64) -> bool {
        self.remove_entry(&key).is_some()
    }

    pub fn entry_at(&self, idx: i64) -> Option<(i64, V)> {
        self.entry_at_ref(idx).copied()
    }
}

/// Saturating `usize -> i64` conversion for lengths and reference counts.
pub fn count_i64(n: usize) -> i64 {
    i64::try_from(n).unwrap_or(i64::MAX)
}

/// Set the sticky runtime trap flag and return the `0` trap sentinel.
pub fn trap_zero() -> i64 {
    set_arith_error_flag();
    0
}

/// Result of a container op handed `handle` that is not live in its table: a non-null handle
/// (dropped, stale, another thread's or another family's) sets the sticky trap (fail closed);
/// the null handle `0` (a moved or maybe-null local) stays a silent no-op. Returns `invalid`.
pub fn stale_handle(handle: i64, invalid: i64) -> i64 {
    if handle != 0 {
        set_arith_error_flag();
    }
    invalid
}

/// `ok` as `1`, or [`stale_handle`] (`0`) when the op found no live `handle`.
pub fn live_or_stale(ok: bool, handle: i64) -> i64 {
    if ok { 1 } else { stale_handle(handle, 0) }
}

/// Allocate an empty insertion-ordered `Set<I64>` (`rc == 1`), returning its handle (`0` on exhaustion).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.sets, &mut st.next_handle, OrderedSet::default()))
}

// @sace-calls cow_clone_live
/// Create an O(1) zero-copy CoW alias of a `Set<I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_live(&mut st.sets, handle, &mut st.next_handle))
}

// @sace-calls cow_drop_live
/// Drop a `Set<I64>` handle, freeing its buffer at `rc == 0` (`1` if dropped, `0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_drop(handle: i64) -> i64 {
    with_state(|st| cow_drop_live(&mut st.sets, handle))
}

// @sace-calls cow_rc_live
/// Return the reference count of a `Set<I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_rc(handle: i64) -> i64 {
    with_state(|st| cow_rc_live(&st.sets, handle))
}

/// Insert `val` into a `Set<I64>` (`1` if newly inserted, `0` if present or invalid handle).
///
/// Already-present values never split a shared (`rc > 1`) buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_insert(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        match cow_get(&st.sets, handle) {
            None => return stale_handle(handle, 0),
            Some(set) if set.contains_key(val) => return 0,
            Some(_) => {}
        }
        cow_get_mut_isolated(&mut st.sets, handle).map_or(0, |set| i64::from(set.insert(val, ())))
    })
}

/// Return `1` if `val` is in a `Set<I64>`, otherwise `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_contains(handle: i64, val: i64) -> i64 {
    with_state(|st| cow_get(&st.sets, handle).map_or_else(|| stale_handle(handle, 0), |set| i64::from(set.contains_key(val))))
}

/// Remove `val` from a `Set<I64>` preserving the order of the rest (`1` if removed, else `0`).
///
/// Absent values never split a shared (`rc > 1`) buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_remove(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        match cow_get(&st.sets, handle) {
            None => return stale_handle(handle, 0),
            Some(set) if !set.contains_key(val) => return 0,
            Some(_) => {}
        }
        cow_get_mut_isolated(&mut st.sets, handle).map_or(0, |set| i64::from(set.remove(val)))
    })
}

/// Return the number of elements in a `Set<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_len(handle: i64) -> i64 {
    with_state(|st| cow_get(&st.sets, handle).map_or_else(|| stale_handle(handle, 0), |set| count_i64(set.len())))
}

// @sace-calls trap_with
/// Return the element at insertion-order position `idx`, trapping (sticky error + `0`) on
/// an invalid handle (`Overflow`) or an out-of-bounds index (`Bounds`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_get_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| match cow_get(&st.sets, handle) {
        Some(set) => set.entry_at(idx).map_or_else(|| super::decimal::trap_with(sal_mir::trap::TrapCode::Bounds), |(val, ())| val),
        None => trap_zero(),
    })
}

/// Allocate an empty FIFO `Queue<I64>` (`rc == 1`), returning its handle (`0` on exhaustion).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_new() -> i64 {
    with_state(|st| cow_alloc(&mut st.queues, &mut st.next_handle, VecDeque::new()))
}

// @sace-calls cow_clone_live
/// Create an O(1) zero-copy CoW alias of a `Queue<I64>` handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_clone(handle: i64) -> i64 {
    with_state(|st| cow_clone_live(&mut st.queues, handle, &mut st.next_handle))
}

// @sace-calls cow_drop_live
/// Drop a `Queue<I64>` handle, freeing its buffer at `rc == 0` (`1` if dropped, `0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_drop(handle: i64) -> i64 {
    with_state(|st| cow_drop_live(&mut st.queues, handle))
}

// @sace-calls cow_rc_live
/// Return the reference count of a `Queue<I64>` handle's backing buffer (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_rc(handle: i64) -> i64 {
    with_state(|st| cow_rc_live(&st.queues, handle))
}

/// Enqueue `val` at the back of a `Queue<I64>` (CoW-isolated), returning the new length
/// (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_push(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        let Some(queue) = cow_get_mut_isolated(&mut st.queues, handle) else {
            return stale_handle(handle, 0);
        };
        queue.push_back(val);
        count_i64(queue.len())
    })
}

/// Dequeue the front of a `Queue<I64>` (CoW-isolated), trapping (sticky error + `0`) when the
/// queue is empty or `handle` is invalid. Traps never split a shared buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_pop(handle: i64) -> i64 {
    with_state(|st| {
        if cow_get(&st.queues, handle).is_none_or(VecDeque::is_empty) {
            return trap_zero();
        }
        cow_get_mut_isolated(&mut st.queues, handle)
            .and_then(VecDeque::pop_front)
            .unwrap_or_else(trap_zero)
    })
}

/// Read the front of a `Queue<I64>` without removing it, trapping (sticky error + `0`) when the
/// queue is empty or `handle` is invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_peek(handle: i64) -> i64 {
    with_state(|st| {
        cow_get(&st.queues, handle)
            .and_then(|queue| queue.front().copied())
            .unwrap_or_else(trap_zero)
    })
}

/// Return the number of queued elements (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_queue_len(handle: i64) -> i64 {
    with_state(|st| cow_get(&st.queues, handle).map_or_else(|| stale_handle(handle, 0), |queue| count_i64(queue.len())))
}
