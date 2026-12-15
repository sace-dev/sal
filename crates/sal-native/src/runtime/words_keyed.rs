//! `SAL-7` insertion-ordered multi-word `Map<K, V>` and `Set<T>`: keys are canonical words
//! compared for equality and never hold handles; map values are slots with owned children.

#![forbid(unsafe_code)]

use super::cow::cow_get;
use super::ordered::{stale_handle, trap_zero};
use super::tomb::Tomb;
use super::with_state;
use super::words::{Elem, WordsBuf, finish_write, isolate, make_elem, release_children};
use std::collections::BTreeMap;

/// Insertion-ordered table keyed by `key_w` canonical words; `index` maps a key to its slot
/// (removals leave tombstones, see [`Tomb`]).
#[derive(Clone)]
pub(crate) struct Keyed<V> {
    key_w: usize,
    val_w: usize,
    entries: Tomb<(Box<[i64]>, V)>,
    index: BTreeMap<Box<[i64]>, usize>,
}

/// `Map<K, V>` with multi-word keys and / or values.
pub(crate) type WordsMap = Keyed<Elem>;

/// `Set<T>` of multi-word elements.
pub(crate) type WordsSet = Keyed<()>;

impl<V> Keyed<V> {
    pub(crate) const fn new(key_w: usize, val_w: usize) -> Self {
        Self { key_w, val_w, entries: Tomb::new(), index: BTreeMap::new() }
    }

    /// `(key words, value words)`.
    pub(crate) const fn widths(&self) -> (usize, usize) {
        (self.key_w, self.val_w)
    }

    pub(crate) const fn len(&self) -> usize {
        self.entries.len()
    }

    fn contains(&self, key: &[i64]) -> bool {
        self.index.contains_key(key)
    }

    fn get(&self, key: &[i64]) -> Option<&V> {
        let &pos = self.index.get(key)?;
        self.entries.get(pos).map(|(_, val)| val)
    }

    // @sace-calls get_mut
    // @sace-calls push
    /// Insert `key -> val`; an existing key keeps its position and its displaced value is returned.
    fn insert(&mut self, key: &[i64], val: V) -> Option<V> {
        if let Some(slot) = self.index.get(key).and_then(|&pos| self.entries.get_mut(pos)) {
            return Some(std::mem::replace(&mut slot.1, val));
        }
        let pos = self.entries.push((key.into(), val));
        self.index.insert(key.into(), pos);
        None
    }

    // @sace-calls iter
    // @sace-calls take
    // @sace-calls needs_compact
    // @sace-calls compact
    /// Remove `key` in `O(log n)` (amortized): a tombstone keeps the survivors' order exact; the
    /// slots are compacted (and re-indexed) once tombstones dominate.
    fn remove(&mut self, key: &[i64]) -> Option<V> {
        let pos = self.index.remove(key)?;
        let (_, val) = self.entries.take(pos)?;
        if self.entries.needs_compact() {
            self.entries.compact();
            self.index = self.entries.iter().map(|(pos, (k, _))| (k.clone(), pos)).collect();
        }
        Some(val)
    }

    // @sace-calls nth
    fn entry_at(&self, idx: i64) -> Option<&(Box<[i64]>, V)> {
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

/// Map `handle`'s table under the held lock (`None` if not a words map).
fn map_ref(bufs: &super::cow::CowTable<WordsBuf>, handle: i64) -> Option<&WordsMap> {
    match cow_get(bufs, handle)? {
        WordsBuf::Map(map) => Some(map),
        _ => None,
    }
}

/// Set `handle`'s table under the held lock (`None` if not a words set).
fn set_ref(bufs: &super::cow::CowTable<WordsBuf>, handle: i64) -> Option<&WordsSet> {
    match cow_get(bufs, handle)? {
        WordsBuf::Set(set) => Some(set),
        _ => None,
    }
}

// @sace-calls new
/// Empty words map with `key_w`-word keys and `val_w`-word values.
pub(crate) fn map_new(key_w: usize, val_w: usize) -> i64 {
    super::words::new_buf(WordsBuf::Map(WordsMap::new(key_w, val_w)))
}

// @sace-calls map_ref
// @sace-calls insert
/// R1 / R2 insert or overwrite `key -> val` (the value's children are retained before a displaced
/// value is released): `1`, `0` if `handle` is not a words map (trapping unless it is null), trap
/// on a bad key, value or child.
// @sace-calls stale_handle
pub(crate) fn map_set(handle: i64, key: &[i64], val: &[i64], val_kinds: Option<&[u8]>) -> i64 {
    with_state(|st| {
        let Some((key_w, val_w)) = map_ref(&st.words.bufs, handle).map(Keyed::widths) else {
            return stale_handle(handle, 0);
        };
        if key.len() != key_w {
            return trap_zero();
        }
        let Some(elem) = make_elem(st, val_w, val, val_kinds) else {
            return trap_zero();
        };
        let outcome = match isolate(st, handle) {
            Some(WordsBuf::Map(map)) => Ok((1, map.insert(key, elem))),
            _ => Err(elem),
        };
        finish_write(st, outcome)
    })
}

// @sace-calls get
/// R5 borrowed value of `key` (`None`: absent or invalid handle).
pub(crate) fn map_get(handle: i64, key: &[i64]) -> Option<Vec<i64>> {
    with_state(|st| map_ref(&st.words.bufs, handle)?.get(key).map(Elem::to_words))
}

// @sace-calls contains
/// `1` if `key` is present, else `0` (a dropped, stale or foreign non-null handle traps).
// @sace-calls stale_handle
pub(crate) fn map_has(handle: i64, key: &[i64]) -> i64 {
    with_state(|st| map_ref(&st.words.bufs, handle).map_or_else(|| stale_handle(handle, 0), |map| i64::from(map.contains(key))))
}

// @sace-calls remove
/// R3 remove `key`, releasing its value's children: `1`, or `0` (absent keys never split; a
/// dropped, stale or foreign non-null handle traps).
// @sace-calls stale_handle
pub(crate) fn map_remove(handle: i64, key: &[i64]) -> i64 {
    with_state(|st| {
        let Some(map) = map_ref(&st.words.bufs, handle) else {
            return stale_handle(handle, 0);
        };
        if !map.contains(key) {
            return 0;
        }
        let removed = match isolate(st, handle) {
            Some(WordsBuf::Map(map)) => map.remove(key),
            _ => None,
        };
        removed.map_or(0, |old| {
            release_children(st, old.children().collect());
            1
        })
    })
}

// @sace-calls entry_at
/// Key words at insertion position `idx` (`None`: out of bounds or invalid handle).
pub(crate) fn map_key_at(handle: i64, idx: i64) -> Option<Vec<i64>> {
    with_state(|st| map_ref(&st.words.bufs, handle)?.entry_at(idx).map(|(key, _)| key.to_vec()))
}

// @sace-calls entry_at
/// R5 borrowed value words at insertion position `idx` (`None`: out of bounds or invalid).
pub(crate) fn map_val_at(handle: i64, idx: i64) -> Option<Vec<i64>> {
    with_state(|st| map_ref(&st.words.bufs, handle)?.entry_at(idx).map(|(_, val)| val.to_words()))
}

// @sace-calls new
/// Empty words set of `width`-word elements.
pub(crate) fn set_new(width: usize) -> i64 {
    super::words::new_buf(WordsBuf::Set(WordsSet::new(width, 0)))
}

// @sace-calls set_ref
// @sace-calls insert
// @sace-calls contains
/// Insert `src`: `1` if new, `0` if present or `handle` is invalid (present values never split),
/// trap on a wrong-width element or a dropped, stale or foreign non-null handle.
// @sace-calls stale_handle
pub(crate) fn set_insert(handle: i64, src: &[i64]) -> i64 {
    with_state(|st| {
        let Some(set) = set_ref(&st.words.bufs, handle) else {
            return stale_handle(handle, 0);
        };
        if src.len() != set.key_w {
            return trap_zero();
        }
        if set.contains(src) {
            return 0;
        }
        match isolate(st, handle) {
            Some(WordsBuf::Set(set)) => i64::from(set.insert(src, ()).is_none()),
            _ => trap_zero(),
        }
    })
}

// @sace-calls contains
/// `1` if `src` is an element, else `0` (a dropped, stale or foreign non-null handle traps).
// @sace-calls stale_handle
pub(crate) fn set_contains(handle: i64, src: &[i64]) -> i64 {
    with_state(|st| set_ref(&st.words.bufs, handle).map_or_else(|| stale_handle(handle, 0), |set| i64::from(set.contains(src))))
}

// @sace-calls remove
// @sace-calls contains
/// Remove `src` keeping the order of the rest: `1`, or `0` (absent values never split; a
/// dropped, stale or foreign non-null handle traps).
// @sace-calls stale_handle
pub(crate) fn set_remove(handle: i64, src: &[i64]) -> i64 {
    with_state(|st| {
        let Some(set) = set_ref(&st.words.bufs, handle) else {
            return stale_handle(handle, 0);
        };
        if !set.contains(src) {
            return 0;
        }
        match isolate(st, handle) {
            Some(WordsBuf::Set(set)) => i64::from(set.remove(src).is_some()),
            _ => 0,
        }
    })
}

// @sace-calls entry_at
/// Element words at insertion position `idx` (`None`: out of bounds or invalid handle).
pub(crate) fn set_get_at(handle: i64, idx: i64) -> Option<Vec<i64>> {
    with_state(|st| set_ref(&st.words.bufs, handle)?.entry_at(idx).map(|(key, ())| key.to_vec()))
}
