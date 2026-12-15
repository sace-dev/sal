//! Bounded, ABA-safe generational `GenArena<T>` + packed 64-bit `Id` runtime backing both
//! single-word `Pool<I64>` (`GenPool`) and multi-word `SAL-7` `Pool<T>` (`WordsPool`).
//!
//! An `Id` packs the slot index (low [`ID_INDEX_BITS`] bits) with a process-unique generation
//! ([`fresh_generation`]), so a stale or foreign `Id` never reads, writes, or frees a live slot.

use super::ordered::{count_i64, live_or_stale, stale_handle, trap_zero};
use super::{alloc_handle, with_state};
use std::cell::Cell;
use std::sync::atomic::{AtomicI64, Ordering};

/// Default hard capacity for unbounded-signature `sal_rt_pool_new()`.
pub(crate) const DEFAULT_POOL_CAPACITY: usize = 65_536;

/// Bits of a packed `Id` holding the slot index (pools address at most `2^24` slots).
const ID_INDEX_BITS: u32 = 24;

/// Generations each thread reserves from [`NEXT_GEN_BLOCK`] at a time (no atomic per alloc).
const GEN_BLOCK: i64 = 4096;

/// Next unreserved generation block; generations stay below `2^39`, so every `Id` is `>= 0`.
static NEXT_GEN_BLOCK: AtomicI64 = AtomicI64::new(1);

thread_local! {
    /// This thread's reserved generations `(next, end)`.
    static GENERATIONS: Cell<(i64, i64)> = const { Cell::new((0, 0)) };
}

/// A process-unique generation for one pool allocation (`None` once `2^39` are used up).
fn fresh_generation() -> Option<i64> {
    GENERATIONS
        .try_with(|cell| {
            let (mut next, mut end) = cell.get();
            if next == end {
                let block = NEXT_GEN_BLOCK.fetch_add(1, Ordering::Relaxed);
                next = block.checked_mul(GEN_BLOCK).filter(|&g| g < 1 << (63 - ID_INDEX_BITS))?;
                end = next + GEN_BLOCK;
            }
            cell.set((next + 1, end));
            Some(next)
        })
        .ok()
        .flatten()
}

/// The packed `Id` of slot `index` holding generation `generation`.
fn pack_id(index: usize, generation: i64) -> i64 {
    i64::try_from(index).map_or(-1, |i| (generation << ID_INDEX_BITS) | i)
}

/// `(slot index, generation)` of a packed `Id` (`None` if negative).
fn unpack_id(id: i64) -> Option<(usize, i64)> {
    if id < 0 {
        return None;
    }
    Some((usize::try_from(id & ((1 << ID_INDEX_BITS) - 1)).ok()?, id >> ID_INDEX_BITS))
}

/// `true` while a pool may append slot number `len` (the index must fit an `Id`).
const fn index_fits(len: usize) -> bool {
    len < 1 << ID_INDEX_BITS
}

struct ArenaSlot<T> {
    generation: i64,
    value: Option<T>,
}

/// Bounded generational arena with deterministic LIFO slot recycling and atomic OOM.
pub(crate) struct GenArena<T> {
    capacity: usize,
    live_count: usize,
    slots: Vec<ArenaSlot<T>>,
    free_list: Vec<usize>,
}

/// Single-word `Pool<I64>` arena.
pub(crate) type GenPool = GenArena<i64>;

impl<T> GenArena<T> {
    pub(crate) const fn new(capacity: usize) -> Self {
        Self { capacity, live_count: 0, slots: Vec::new(), free_list: Vec::new() }
    }

    pub(crate) const fn capacity(&self) -> usize {
        self.capacity
    }

    pub(crate) const fn live_count(&self) -> usize {
        self.live_count
    }

    // @sace-calls index_fits
    /// `true` if an `alloc` would obtain a slot (checked before retaining any child).
    pub(crate) fn has_room(&self) -> bool {
        self.live_count < self.capacity
            && (!self.free_list.is_empty()
                || (self.slots.len() < self.capacity && index_fits(self.slots.len())))
    }

    // @sace-calls has_room
    // @sace-calls fresh_generation
    // @sace-calls pack_id
    /// Store `value` in a recycled or fresh slot under a fresh generation, returning its `Id`
    /// (or returning `value` back on OOM).
    pub(crate) fn alloc(&mut self, value: T) -> Result<i64, T> {
        let Some(generation) = self.has_room().then(fresh_generation).flatten() else {
            return Err(value);
        };
        let index = match self.free_list.pop() {
            Some(index) => index,
            None => {
                self.slots.push(ArenaSlot { generation, value: None });
                self.slots.len() - 1
            }
        };
        let Some(slot) = self.slots.get_mut(index) else {
            return Err(value);
        };
        *slot = ArenaSlot { generation, value: Some(value) };
        self.live_count += 1;
        Ok(pack_id(index, generation))
    }

    // @sace-calls unpack_id
    fn slot_of(&self, id: i64) -> Option<usize> {
        let (idx, generation) = unpack_id(id)?;
        self.slots
            .get(idx)
            .filter(|s| s.generation == generation && s.value.is_some())
            .map(|_| idx)
    }

    // @sace-calls slot_of
    pub(crate) fn live_slot(&self, id: i64) -> Option<&T> {
        self.slots.get(self.slot_of(id)?)?.value.as_ref()
    }

    // @sace-calls slot_of
    pub(crate) fn live_slot_mut(&mut self, id: i64) -> Option<&mut T> {
        let idx = self.slot_of(id)?;
        self.slots.get_mut(idx)?.value.as_mut()
    }

    // @sace-calls slot_of
    /// Free live `id`, recycling its slot (its `Id` is dead for good) and returning its value.
    pub(crate) fn free(&mut self, id: i64) -> Option<T> {
        let idx = self.slot_of(id)?;
        let value = self.slots.get_mut(idx)?.value.take()?;
        self.live_count = self.live_count.saturating_sub(1);
        self.free_list.push(idx);
        Some(value)
    }

    /// Consume the arena and yield every live value (used by `WordsPool::into_children`).
    pub(crate) fn into_live_values(self) -> impl Iterator<Item = T> {
        self.slots.into_iter().filter_map(|slot| slot.value)
    }
}

fn insert_pool(capacity: usize) -> i64 {
    with_state(|st| {
        let Some(id) = alloc_handle(st) else {
            return 0;
        };
        st.pools.insert(id, GenPool::new(capacity));
        id
    })
}

/// Allocate an empty bounded generational `Pool<I64>` with default capacity (`65_536`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_new() -> i64 {
    insert_pool(DEFAULT_POOL_CAPACITY)
}

// @sace-calls trap_with
/// Allocate an empty bounded generational `Pool<I64>` with hard `capacity >= 0`; a negative
/// capacity traps (sticky error + `0`, `TrapCode::Bounds`) instead of yielding a dead pool.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_new_bounded(capacity: i64) -> i64 {
    usize::try_from(capacity)
        .map_or_else(|_| super::decimal::trap_with(sal_mir::trap::TrapCode::Bounds), insert_pool)
}

/// Destroy a `Pool<I64>` handle and reclaim its arena (`1`; dropping a dropped or stale non-null
/// handle traps, null is a no-op `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_drop(handle: i64) -> i64 {
    with_state(|st| live_or_stale(st.pools.remove(&handle).is_some(), handle))
}

/// Allocate a slot storing `val`, returning its packed generational `Id` (`-1` on OOM; a stale
/// non-null handle also traps).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_alloc(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get_mut(&handle)
            .map_or_else(|| stale_handle(handle, -1), |pool| pool.alloc(val).unwrap_or(-1))
    })
}

/// Read the value at generational `id`, trapping (sticky error + `0`) on stale, foreign,
/// out-of-bounds, or invalid handle.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_get(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .and_then(|pool| pool.live_slot(id).copied())
            .unwrap_or_else(trap_zero)
    })
}

/// Overwrite the value at live generational `id`, returning `1` on success or `0` if the `Id`
/// is stale or foreign (a stale non-null pool handle traps).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_set(handle: i64, id: i64, val: i64) -> i64 {
    with_state(|st| {
        st.pools.get_mut(&handle).map_or_else(
            || stale_handle(handle, 0),
            |pool| {
                let Some(slot) = pool.live_slot_mut(id) else {
                    return 0;
                };
                *slot = val;
                1
            },
        )
    })
}

/// Free a live generational `id`, recycling its slot (`1`, or `0` for a stale or foreign `Id`;
/// a stale non-null pool handle traps).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_free(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get_mut(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::from(pool.free(id).is_some()))
    })
}

/// Return `1` iff `id` names a live slot this pool minted, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_is_live(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::from(pool.live_slot(id).is_some()))
    })
}

/// Return the number of currently live slots in a `Pool<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_len(handle: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| count_i64(pool.live_count()))
    })
}

/// Return the hard slot capacity of a `Pool<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_capacity(handle: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| count_i64(pool.capacity()))
    })
}

// @sace-calls trap_with
// @sace-calls slot_count
// @sace-calls pool_new
/// Empty `SAL-7` `Pool<T>` of `word_count`-word slots holding at most `capacity` values
/// (`poolNewBounded`): a negative capacity traps like [`sal_rt_pool_new_bounded`] (`0` on a bad
/// width). `poolNew` keeps `sal_rt_pool_new_words(word_count, -1)`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_new_bounded_words(word_count: i64, capacity: i64) -> i64 {
    let Ok(cap) = usize::try_from(capacity) else {
        return super::decimal::trap_with(sal_mir::trap::TrapCode::Bounds);
    };
    super::words::slot_count(word_count).map_or(0, |w| super::words_pool::pool_new(w, cap))
}
