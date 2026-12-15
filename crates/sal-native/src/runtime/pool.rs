//! Bounded, ABA-safe generational `Pool<Node>` + packed 64-bit `Id<Node>` runtime
//! matching `SAL.ChoiceAndArena` (`SAL.Choice.PoolModel`).
//!
//! An `Id` packs the slot index (low [`ID_INDEX_BITS`] bits) with the generation of the value
//! stored there. Generations are unique across every pool of the process ([`fresh_generation`]),
//! so an `Id` only ever names the one allocation that minted it: a stale `Id`, or one minted by
//! another pool (P1-28), never reads, writes or frees a live slot.

use super::ordered::{live_or_stale, stale_handle, trap_zero};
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
pub(crate) fn fresh_generation() -> Option<i64> {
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
pub(crate) fn pack_id(index: usize, generation: i64) -> i64 {
    i64::try_from(index).map_or(-1, |i| (generation << ID_INDEX_BITS) | i)
}

/// `(slot index, generation)` of a packed `Id` (`None` if negative).
pub(crate) fn unpack_id(id: i64) -> Option<(usize, i64)> {
    if id < 0 {
        return None;
    }
    Some((usize::try_from(id & ((1 << ID_INDEX_BITS) - 1)).ok()?, id >> ID_INDEX_BITS))
}

/// `true` while a pool may append slot number `len` (the index must fit an `Id`).
pub(crate) const fn index_fits(len: usize) -> bool {
    len < 1 << ID_INDEX_BITS
}

pub(crate) struct PoolSlot {
    generation: i64,
    value: Option<i64>,
}

/// Bounded generational arena with deterministic LIFO slot recycling and atomic OOM.
pub(crate) struct GenPool {
    capacity: usize,
    live_count: usize,
    slots: Vec<PoolSlot>,
    free_list: Vec<usize>,
}

// @sace-calls fresh_generation
// @sace-calls pack_id
// @sace-calls index_fits
fn pool_alloc(pool: &mut GenPool, value: i64) -> i64 {
    let room = pool.live_count < pool.capacity && (!pool.free_list.is_empty() || (pool.slots.len() < pool.capacity && index_fits(pool.slots.len())));
    let Some(generation) = room.then(fresh_generation).flatten() else {
        return -1;
    };
    let index = match pool.free_list.pop() {
        Some(index) => index,
        None => {
            pool.slots.push(PoolSlot { generation, value: None });
            pool.slots.len() - 1
        }
    };
    let Some(slot) = pool.slots.get_mut(index) else {
        return -1;
    };
    *slot = PoolSlot { generation, value: Some(value) };
    pool.live_count += 1;
    pack_id(index, generation)
}

// @sace-calls unpack_id
fn live_slot(pool: &GenPool, id: i64) -> Option<usize> {
    let (idx, generation) = unpack_id(id)?;
    pool.slots.get(idx).filter(|s| s.generation == generation && s.value.is_some()).map(|_| idx)
}

fn pool_get(pool: &GenPool, id: i64) -> Option<i64> {
    pool.slots.get(live_slot(pool, id)?)?.value
}

fn pool_set(pool: &mut GenPool, id: i64, value: i64) -> bool {
    let Some(slot) = live_slot(pool, id).and_then(|idx| pool.slots.get_mut(idx)) else {
        return false;
    };
    slot.value = Some(value);
    true
}

fn pool_free(pool: &mut GenPool, id: i64) -> bool {
    let Some(idx) = live_slot(pool, id) else {
        return false;
    };
    if let Some(slot) = pool.slots.get_mut(idx) {
        slot.value = None;
    }
    pool.live_count = pool.live_count.saturating_sub(1);
    pool.free_list.push(idx);
    true
}

fn insert_pool(capacity: usize) -> i64 {
    with_state(|st| {
        let Some(id) = alloc_handle(st) else {
            return 0;
        };
        st.pools.insert(
            id,
            GenPool {
                capacity,
                live_count: 0,
                slots: Vec::new(),
                free_list: Vec::new(),
            },
        );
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
    usize::try_from(capacity).map_or_else(|_| super::decimal::trap_with(sal_mir::trap::TrapCode::Bounds), insert_pool)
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
            .map_or_else(|| stale_handle(handle, -1), |pool| pool_alloc(pool, val))
    })
}

/// Read the value at generational `id`, trapping (sticky error + `0`) on stale, foreign,
/// out-of-bounds, or invalid handle.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_get(handle: i64, id: i64) -> i64 {
    with_state(|st| st.pools.get(&handle).and_then(|pool| pool_get(pool, id)).unwrap_or_else(trap_zero))
}

/// Overwrite the value at live generational `id`, returning `1` on success or `0` if the `Id`
/// is stale or foreign (a stale non-null pool handle traps).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_set(handle: i64, id: i64, val: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get_mut(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::from(pool_set(pool, id, val)))
    })
}

/// Free a live generational `id`, recycling its slot (`1`, or `0` for a stale or foreign `Id`;
/// a stale non-null pool handle traps).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_free(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get_mut(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::from(pool_free(pool, id)))
    })
}

/// Return `1` iff `id` names a live slot this pool minted, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_is_live(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::from(pool_get(pool, id).is_some()))
    })
}

/// Return the number of currently live slots in a `Pool<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_len(handle: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::try_from(pool.live_count).unwrap_or(i64::MAX))
    })
}

/// Return the hard slot capacity of a `Pool<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_capacity(handle: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or_else(|| stale_handle(handle, 0), |pool| i64::try_from(pool.capacity).unwrap_or(i64::MAX))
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
