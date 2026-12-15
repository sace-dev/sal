//! `SAL-7` bounded generational `Pool<T>` of multi-word slots: the same packed ABA-safe `Id` as
//! the single-word pool (`pool.rs`: process-unique generations, so a stale or foreign `Id` never
//! names a live slot), single owner (no clone), owned children; plus the `sal_rt_words_*`
//! lifecycle shared by every words container (buffer or pool).

#![forbid(unsafe_code)]

use super::cow::{cow_clone_live, cow_drop_handle, cow_get, cow_ref_count};
use super::decimal::set_arith_error_flag;
use super::ordered::{count_i64, live_or_stale, stale_handle};
use super::pool::{fresh_generation, index_fits, pack_id, unpack_id};
use super::words::{Elem, WordsBuf, finish_write, make_elem, release_children};
use super::{RuntimeState, alloc_handle, with_state};

struct WordsSlot {
    generation: i64,
    elem: Option<Elem>,
}

/// Generational arena of `width`-word slots with LIFO slot recycling.
pub(crate) struct WordsPool {
    width: usize,
    capacity: usize,
    live: usize,
    slots: Vec<WordsSlot>,
    free: Vec<usize>,
}

impl WordsPool {
    pub(crate) const fn width(&self) -> usize {
        self.width
    }

    pub(crate) const fn live_len(&self) -> usize {
        self.live
    }

    /// Every owned child link of every live slot (released by the final drop, R8).
    pub(crate) fn into_children(self) -> Vec<(u8, i64)> {
        self.slots
            .iter()
            .filter_map(|slot| slot.elem.as_ref())
            .flat_map(Elem::children)
            .collect()
    }

    /// `true` if an `alloc` would get a slot (checked before retaining any child).
    fn has_room(&self) -> bool {
        self.live < self.capacity
            && (!self.free.is_empty() || (self.slots.len() < self.capacity && index_fits(self.slots.len())))
    }

    // @sace-calls fresh_generation
    // @sace-calls pack_id
    /// Store `elem` in a recycled or fresh slot under a fresh generation, returning its `Id` (the
    /// slot back if full).
    fn alloc(&mut self, elem: Elem) -> Result<i64, Elem> {
        let Some(generation) = self.has_room().then(fresh_generation).flatten() else {
            return Err(elem);
        };
        let index = match self.free.pop() {
            Some(index) => index,
            None => {
                self.slots.push(WordsSlot { generation, elem: None });
                self.slots.len() - 1
            }
        };
        let Some(slot) = self.slots.get_mut(index) else {
            return Err(elem);
        };
        *slot = WordsSlot { generation, elem: Some(elem) };
        self.live += 1;
        Ok(pack_id(index, generation))
    }

    // @sace-calls unpack_id
    /// Index of the live slot `id` names (`None` if stale, freed, foreign or out of bounds).
    fn slot_of(&self, id: i64) -> Option<usize> {
        let (index, generation) = unpack_id(id)?;
        self.slots.get(index).filter(|s| s.generation == generation && s.elem.is_some()).map(|_| index)
    }

    // @sace-calls slot_of
    fn live_slot(&self, id: i64) -> Option<&Elem> {
        self.slots.get(self.slot_of(id)?)?.elem.as_ref()
    }

    // @sace-calls slot_of
    fn live_slot_mut(&mut self, id: i64) -> Option<&mut Elem> {
        let index = self.slot_of(id)?;
        self.slots.get_mut(index)?.elem.as_mut()
    }

    // @sace-calls slot_of
    /// Free live `id`: recycle its slot (its `Id` is dead for good) and return its contents.
    fn free(&mut self, id: i64) -> Option<Elem> {
        let index = self.slot_of(id)?;
        let elem = self.slots.get_mut(index)?.elem.take()?;
        self.live = self.live.saturating_sub(1);
        self.free.push(index);
        Some(elem)
    }
}

/// Empty pool of `width`-word slots holding at most `capacity` values (`0` on handle exhaustion).
pub(crate) fn pool_new(width: usize, capacity: usize) -> i64 {
    with_state(|st| {
        let Some(id) = alloc_handle(st) else {
            return 0;
        };
        let pool = WordsPool { width, capacity, live: 0, slots: Vec::new(), free: Vec::new() };
        st.words.pools.insert(id, pool);
        id
    })
}

// @sace-calls width
// @sace-calls has_room
// @sace-calls alloc
/// R1 allocate a slot holding `src`: its `Id`, or `-1` if full or `handle` is invalid (a bad slot
/// or child also sets the trap flag).
pub(crate) fn pool_alloc(handle: i64, src: &[i64], kinds: Option<&[u8]>) -> i64 {
    with_state(|st| {
        let Some(pool) = st.words.pools.get(&handle) else {
            return stale_handle(handle, -1);
        };
        let Some(width) = pool.has_room().then(|| pool.width()) else {
            return -1;
        };
        let Some(elem) = make_elem(st, width, src, kinds) else {
            set_arith_error_flag();
            return -1;
        };
        let stored = match st.words.pools.get_mut(&handle) {
            Some(pool) => pool.alloc(elem),
            None => Err(elem),
        };
        stored.unwrap_or_else(|elem| {
            release_children(st, elem.children().collect());
            -1
        })
    })
}

// @sace-calls live_slot
/// R5 borrowed read of live slot `id` (`None`: stale, freed or invalid).
pub(crate) fn pool_get(handle: i64, id: i64) -> Option<Vec<i64>> {
    with_state(|st| st.words.pools.get(&handle)?.live_slot(id).map(Elem::to_words))
}

// @sace-calls width
// @sace-calls live_slot
// @sace-calls live_slot_mut
/// R2 overwrite live slot `id`: `1`, `0` if stale or invalid, trap on a bad slot or child.
pub(crate) fn pool_set(handle: i64, id: i64, src: &[i64], kinds: Option<&[u8]>) -> i64 {
    with_state(|st| {
        let Some(pool) = st.words.pools.get(&handle) else {
            return stale_handle(handle, 0);
        };
        let Some(width) = pool.live_slot(id).is_some().then(|| pool.width()) else {
            return 0;
        };
        let Some(elem) = make_elem(st, width, src, kinds) else {
            return super::ordered::trap_zero();
        };
        let outcome = match st.words.pools.get_mut(&handle).and_then(|p| p.live_slot_mut(id)) {
            Some(stored) => Ok((1, Some(std::mem::replace(stored, elem)))),
            None => Err(elem),
        };
        finish_write(st, outcome)
    })
}

// @sace-calls free
/// R3 free live `id`, releasing its children: `1`, or `0` if stale or invalid.
pub(crate) fn pool_free(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        let Some(pool) = st.words.pools.get_mut(&handle) else {
            return stale_handle(handle, 0);
        };
        let Some(old) = pool.free(id) else {
            return 0;
        };
        release_children(st, old.children().collect());
        1
    })
}

// @sace-calls live_slot
/// `1` if `id` names a live slot, else `0`.
pub(crate) fn pool_is_live(handle: i64, id: i64) -> i64 {
    with_state(|st| st.words.pools.get(&handle).map_or_else(|| stale_handle(handle, 0), |p| i64::from(p.live_slot(id).is_some())))
}

/// Hard slot capacity (`0` if `handle` is invalid).
pub(crate) fn pool_capacity(handle: i64) -> i64 {
    with_state(|st| {
        st.words.pools.get(&handle).map_or_else(|| stale_handle(handle, 0), |p| count_i64(p.capacity))
    })
}

// @sace-calls cow_clone_live
/// R6 O(1) alias of a words buffer (`0` if invalid or a pool).
pub(crate) fn words_clone(handle: i64) -> i64 {
    with_state(|st| if st.words.pools.contains_key(&handle) { 0 } else { cow_clone_live(&mut st.words.bufs, handle, &mut st.next_handle) })
}

// @sace-calls into_children
/// Drop one alias; the final alias (or a pool) releases every live child exactly once (R8).
pub(crate) fn words_drop(handle: i64) -> i64 {
    with_state(|st| {
        if let Some(pool) = st.words.pools.remove(&handle) {
            release_children(st, pool.into_children());
            return 1;
        }
        let kind = match cow_get(&st.words.bufs, handle) {
            Some(buf) => buf.kind(),
            None => return live_or_stale(false, handle),
        };
        release_children(st, vec![(kind, handle)]);
        1
    })
}

// @sace-calls cow_drop_handle
// @sace-calls release_children
// @sace-calls into_children
// @sace-calls release_bytes
/// `sal_rt_handle_release`: drop `handle` from whichever table holds it, exactly like its
/// family's `*_drop` (a words buffer or pool releases its children, R8; a secret buffer is
/// zeroed), or do nothing (`0`) for a released, stale or foreign handle. Handles are never
/// reused on a thread, so a stale one cannot name another live value. Interned literals stay.
pub(crate) fn release_any(st: &mut RuntimeState, handle: i64) -> i64 {
    let cow = cow_drop_handle(&mut st.lists, handle)
        || cow_drop_handle(&mut st.maps, handle)
        || cow_drop_handle(&mut st.sets, handle)
        || cow_drop_handle(&mut st.queues, handle);
    if cow {
        return 1;
    }
    if let Some(kind) = cow_get(&st.words.bufs, handle).map(WordsBuf::kind) {
        release_children(st, vec![(kind, handle)]);
        return 1;
    }
    if let Some(pool) = st.words.pools.remove(&handle) {
        release_children(st, pool.into_children());
        return 1;
    }
    if st.pools.remove(&handle).is_some() || super::secret::release_bytes(&mut st.bytes, &mut st.secret, handle).is_some() {
        return 1;
    }
    let interned = st.strings.get(&handle).is_some_and(|b| st.literals.get(b) == Some(&handle));
    i64::from(!interned && super::secret::release_bytes(&mut st.strings, &mut st.secret, handle).is_some())
}

/// Buffer `rc` (`1` for a live pool, `0` if invalid).
pub(crate) fn words_rc(handle: i64) -> i64 {
    with_state(|st| {
        if st.words.pools.contains_key(&handle) {
            return 1;
        }
        match cow_ref_count(&st.words.bufs, handle) {
            0 => stale_handle(handle, 0),
            rc => count_i64(rc),
        }
    })
}

// @sace-calls live_len
// @sace-calls len
/// Elements, entries or live pool slots (`0` if invalid).
pub(crate) fn words_len(handle: i64) -> i64 {
    with_state(|st| {
        if let Some(pool) = st.words.pools.get(&handle) {
            return count_i64(pool.live_len());
        }
        cow_get(&st.words.bufs, handle).map_or_else(|| stale_handle(handle, 0), |buf| count_i64(buf.len()))
    })
}
