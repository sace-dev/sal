//! `SAL-7` multi-word copy-on-write containers (`docs/design/SAL_1_1_4_CONTAINERS.md`): slot
//! storage, the child-handle ownership rules R1-R8, and the `List<T>` / `Queue<T>` ops (exported
//! by `words_ffi.rs`). Safe core: every raw pointer stays in `words_ffi.rs`.

#![forbid(unsafe_code)]

use super::cow::{
    CowTable, cow_alloc, cow_clear, cow_clone_handle, cow_drop_handle, cow_get,
    cow_get_mut_isolated, cow_live_buffers, cow_new, cow_ref_count,
};
use super::ordered::{count_i64, stale_handle, trap_zero};
use super::words_keyed::{WordsMap, WordsSet};
use super::words_pool::WordsPool;
use super::{RuntimeState, with_state};
use sal_core::builtins::slot_rules::MAX_SLOT_WORDS;
use sal_mir::mir::container_layout::ChildKind;
use std::collections::{BTreeMap, VecDeque};

const LIST: u8 = ChildKind::List as u8;
const MAP: u8 = ChildKind::Map as u8;
const SET: u8 = ChildKind::Set as u8;
const QUEUE: u8 = ChildKind::Queue as u8;
const STR: u8 = ChildKind::Str as u8;

/// One stored slot: exactly `width` canonical words plus one `ChildKind` byte per word (an empty
/// `kinds` means all plain). Child words hold the runtime's own alias of the child.
#[derive(Clone)]
pub(crate) struct Elem {
    words: Box<[i64]>,
    kinds: Box<[u8]>,
}

impl Elem {
    /// A copy of the slot's canonical words (children stay borrowed, R5).
    pub(crate) fn to_words(&self) -> Vec<i64> {
        self.words.to_vec()
    }

    /// Move the slot's words out (its child aliases go with them, R4).
    pub(crate) fn into_words(self) -> Vec<i64> {
        self.words.into_vec()
    }

    /// Owned child links `(kind, handle)`: non-plain kind and non-null word, in word order.
    pub(crate) fn children(&self) -> impl Iterator<Item = (u8, i64)> + '_ {
        self.kinds
            .iter()
            .zip(self.words.iter())
            .filter(|&(&kind, &word)| kind != 0 && word != 0)
            .map(|(&kind, &word)| (kind, word))
    }

    /// The child words of [`Elem::children`], in the same order, for repointing at fresh aliases.
    fn child_slots_mut(&mut self) -> impl Iterator<Item = &mut i64> + '_ {
        self.kinds
            .iter()
            .zip(self.words.iter_mut())
            .filter(|(kind, word)| **kind != 0 && **word != 0)
            .map(|(_, word)| word)
    }
}

/// Backing buffer of one words container (shared by every `CoW` alias of its handle).
#[derive(Clone)]
pub(crate) enum WordsBuf {
    List(usize, Vec<Elem>),
    Queue(usize, VecDeque<Elem>),
    Map(WordsMap),
    Set(WordsSet),
}

/// Container family a words entrypoint expects its handle to be.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Family {
    List,
    Queue,
    Map,
    Set,
    Pool,
}

impl WordsBuf {
    /// The `ChildKind` byte under which this buffer may be stored as a child.
    pub(crate) const fn kind(&self) -> u8 {
        match self {
            Self::List(..) => LIST,
            Self::Queue(..) => QUEUE,
            Self::Map(_) => MAP,
            Self::Set(_) => SET,
        }
    }

    pub(crate) fn len(&self) -> usize {
        match self {
            Self::List(_, items) => items.len(),
            Self::Queue(_, items) => items.len(),
            Self::Map(map) => map.len(),
            Self::Set(set) => set.len(),
        }
    }

    // @sace-calls values_mut
    fn elems_mut(&mut self) -> Box<dyn Iterator<Item = &mut Elem> + '_> {
        match self {
            Self::List(_, items) => Box::new(items.iter_mut()),
            Self::Queue(_, items) => Box::new(items.iter_mut()),
            Self::Map(map) => Box::new(map.values_mut()),
            Self::Set(_) => Box::new(std::iter::empty()),
        }
    }

    // @sace-calls values
    // @sace-calls children
    /// Every owned child link of every live slot.
    fn children(&self) -> Vec<(u8, i64)> {
        let elems: Box<dyn Iterator<Item = &Elem>> = match self {
            Self::List(_, items) => Box::new(items.iter()),
            Self::Queue(_, items) => Box::new(items.iter()),
            Self::Map(map) => Box::new(map.values()),
            Self::Set(_) => Box::new(std::iter::empty()),
        };
        elems.flat_map(Elem::children).collect()
    }
}

/// Words tables: `CoW` buffers (`List`, `Queue`, `Map`, `Set`) and single-owner pools, all on the
/// shared `next_handle` space, so a single-word op handed a words handle sees an invalid one.
pub(crate) struct WordsState {
    pub(crate) bufs: CowTable<WordsBuf>,
    pub(crate) pools: BTreeMap<i64, WordsPool>,
}

impl WordsState {
    pub(crate) const fn new() -> Self {
        Self { bufs: cow_new(), pools: BTreeMap::new() }
    }

    pub(crate) fn clear(&mut self) {
        cow_clear(&mut self.bufs);
        self.pools.clear();
    }

    /// Live words buffers plus pools (counted by `sal_rt_live_allocations`).
    pub(crate) fn live(&self) -> usize {
        cow_live_buffers(&self.bufs).saturating_add(self.pools.len())
    }
}

/// Slot words for a constructor's `word_count` (`None` outside `1..=MAX_SLOT_WORDS`).
pub(crate) fn slot_count(word_count: i64) -> Option<usize> {
    let n = u32::try_from(word_count).ok().filter(|n| (1..=MAX_SLOT_WORDS).contains(n))?;
    usize::try_from(n).ok()
}

// @sace-calls kind
// @sace-calls clone_str
/// R1 / R7 retain: a fresh O(1) `CoW` alias of live child `handle`, taken in its single-word
/// family table or in a words buffer of the same family, or the slot's own copy of a `String`
/// (`None` if it is not live there).
fn retain_child(st: &mut RuntimeState, kind: u8, handle: i64) -> Option<i64> {
    if kind == STR {
        return clone_str(st, handle);
    }
    let next = &mut st.next_handle;
    let alias = match kind {
        LIST if cow_ref_count(&st.lists, handle) > 0 => cow_clone_handle(&mut st.lists, handle, next),
        MAP if cow_ref_count(&st.maps, handle) > 0 => cow_clone_handle(&mut st.maps, handle, next),
        SET if cow_ref_count(&st.sets, handle) > 0 => cow_clone_handle(&mut st.sets, handle, next),
        QUEUE if cow_ref_count(&st.queues, handle) > 0 => {
            cow_clone_handle(&mut st.queues, handle, next)
        }
        _ if cow_get(&st.words.bufs, handle).is_some_and(|buf| buf.kind() == kind) => {
            cow_clone_handle(&mut st.words.bufs, handle, next)
        }
        _ => 0,
    };
    (alias != 0).then_some(alias)
}

// @sace-calls release_children
// @sace-calls retain_child
/// Retain every child in `links` (all or nothing: a failure releases the aliases already taken).
fn retain_children(st: &mut RuntimeState, links: &[(u8, i64)]) -> Option<Vec<i64>> {
    let mut aliases = Vec::with_capacity(links.len());
    for &(kind, handle) in links {
        let Some(alias) = retain_child(st, kind, handle) else {
            let taken = links.iter().map(|&(kind, _)| kind).zip(aliases).collect();
            release_children(st, taken);
            return None;
        };
        aliases.push(alias);
    }
    Some(aliases)
}

// @sace-calls insert_string
/// An independently owned `String` equal to live `handle`: a fresh copy, or `handle` itself
/// when it is an interned literal (immortal, never released). `None` (a trap) if it is not live
/// or is marked secret: a plain copy would outlive the scrub unzeroed (Audit 2/2 L1).
pub(crate) fn clone_str(st: &mut RuntimeState, handle: i64) -> Option<i64> {
    let bytes = st.strings.get(&handle)?;
    if st.literals.get(bytes) == Some(&handle) {
        return Some(handle);
    }
    if st.secret.contains(&handle) {
        return None;
    }
    let copy = bytes.clone();
    let id = super::insert_string(st, copy);
    (id != 0).then_some(id)
}

// @sace-calls release_bytes
/// Release one owned `String` child: free it unless it is an interned literal (a dead handle is
/// a no-op; a marked secret is zeroed as it is freed).
fn release_str(st: &mut RuntimeState, handle: i64) {
    let interned = st.strings.get(&handle).is_some_and(|b| st.literals.get(b) == Some(&handle));
    if !interned {
        super::secret::release_bytes(&mut st.strings, &mut st.secret, handle);
    }
}

// @sace-calls children
// @sace-calls release_str
/// R3 / R8 release with an explicit worklist (O(1) call stack): drop each stored alias; a words
/// child whose last alias goes releases its own children exactly once.
pub(crate) fn release_children(st: &mut RuntimeState, mut work: Vec<(u8, i64)>) {
    while let Some((kind, handle)) = work.pop() {
        let dropped = match kind {
            LIST => cow_drop_handle(&mut st.lists, handle),
            MAP => cow_drop_handle(&mut st.maps, handle),
            SET => cow_drop_handle(&mut st.sets, handle),
            QUEUE => cow_drop_handle(&mut st.queues, handle),
            STR => {
                release_str(st, handle);
                true
            }
            _ => false,
        };
        if dropped {
            continue;
        }
        if cow_ref_count(&st.words.bufs, handle) == 1
            && let Some(buf) = cow_get(&st.words.bufs, handle)
        {
            work.extend(buf.children());
        }
        cow_drop_handle(&mut st.words.bufs, handle);
    }
}

// @sace-calls retain_children
// @sace-calls child_slots_mut
/// R1: check `src` is exactly `width` words and every `kinds` byte is a `ChildKind`, then retain
/// every child into a new slot (`None` on any mismatch or a child that is not live).
pub(crate) fn make_elem(st: &mut RuntimeState, width: usize, src: &[i64], kinds: Option<&[u8]>) -> Option<Elem> {
    if src.len() != width {
        return None;
    }
    let kinds: Box<[u8]> = match kinds {
        None => Box::default(),
        Some(k) if k.len() == width && k.iter().all(|&b| b <= STR) => k.into(),
        Some(_) => return None,
    };
    let mut elem = Elem { words: src.into(), kinds };
    let links: Vec<(u8, i64)> = elem.children().collect();
    let aliases = retain_children(st, &links)?;
    for (slot, alias) in elem.child_slots_mut().zip(aliases) {
        *slot = alias;
    }
    Some(elem)
}

/// Commit a write: release the displaced slot (R2: only after the new slot was retained) and
/// return `ret`; or roll back an unstored new slot (release its fresh aliases) and trap.
pub(crate) fn finish_write(st: &mut RuntimeState, outcome: Result<(i64, Option<Elem>), Elem>) -> i64 {
    match outcome {
        Ok((ret, old)) => {
            if let Some(old) = old {
                release_children(st, old.children().collect());
            }
            ret
        }
        Err(new) => {
            release_children(st, new.children().collect());
            trap_zero()
        }
    }
}

// @sace-calls elems_mut
/// Mutable access to words buffer `handle`. A `CoW` split (`rc > 1`) gives the private copy its
/// own alias of every live child (R7).
pub(crate) fn isolate(st: &mut RuntimeState, handle: i64) -> Option<&mut WordsBuf> {
    if cow_ref_count(&st.words.bufs, handle) > 1 {
        let links = cow_get(&st.words.bufs, handle)?.children();
        let aliases = retain_children(st, &links)?;
        let buf = cow_get_mut_isolated(&mut st.words.bufs, handle)?;
        let slots = buf.elems_mut().flat_map(Elem::child_slots_mut);
        for (slot, alias) in slots.zip(aliases) {
            *slot = alias;
        }
        return Some(buf);
    }
    cow_get_mut_isolated(&mut st.words.bufs, handle)
}

// @sace-calls widths
// @sace-calls width
/// `(slot words, value words)` of words container `handle` if it is of `family` (`None` if not).
pub(crate) fn shape(handle: i64, family: Family) -> Option<(usize, usize)> {
    with_state(|st| {
        if family == Family::Pool {
            return st.words.pools.get(&handle).map(|pool| (pool.width(), 0));
        }
        match (family, cow_get(&st.words.bufs, handle)?) {
            (Family::List, WordsBuf::List(w, _)) | (Family::Queue, WordsBuf::Queue(w, _)) => Some((*w, 0)),
            (Family::Map, WordsBuf::Map(map)) => Some(map.widths()),
            (Family::Set, WordsBuf::Set(set)) => Some((set.widths().0, 0)),
            _ => None,
        }
    })
}

/// Allocate a fresh `rc == 1` words buffer (`0` on handle exhaustion).
pub(crate) fn new_buf(buf: WordsBuf) -> i64 {
    with_state(|st| cow_alloc(&mut st.words.bufs, &mut st.next_handle, buf))
}

// @sace-calls buf_shape
// @sace-calls isolate
// @sace-calls finish_write
// @sace-calls make_elem
/// R1 append to list / queue `handle`: the new length; `0` if `handle` is not one (a dropped,
/// stale or foreign non-null handle also traps, like single-word `sal_rt_list_push`), trap on a
/// bad slot or child.
// @sace-calls stale_handle
pub(crate) fn seq_push(handle: i64, family: Family, src: &[i64], kinds: Option<&[u8]>) -> i64 {
    with_state(|st| {
        let Some((width, _)) = buf_shape(st, handle, family) else {
            return stale_handle(handle, 0);
        };
        let Some(elem) = make_elem(st, width, src, kinds) else {
            return trap_zero();
        };
        let outcome = match isolate(st, handle) {
            Some(WordsBuf::List(_, items)) => {
                items.push(elem);
                Ok((count_i64(items.len()), None))
            }
            Some(WordsBuf::Queue(_, items)) => {
                items.push_back(elem);
                Ok((count_i64(items.len()), None))
            }
            _ => Err(elem),
        };
        finish_write(st, outcome)
    })
}

/// [`shape`] under an already held runtime lock (`List` / `Queue` only).
fn buf_shape(st: &RuntimeState, handle: i64, family: Family) -> Option<(usize, usize)> {
    match (family, cow_get(&st.words.bufs, handle)?) {
        (Family::List, WordsBuf::List(w, _)) | (Family::Queue, WordsBuf::Queue(w, _)) => Some((*w, 0)),
        _ => None,
    }
}

// @sace-calls to_words
/// R5 borrowed read of list slot `idx` (`None`: invalid handle or out of bounds).
pub(crate) fn list_get(handle: i64, idx: i64) -> Option<Vec<i64>> {
    let i = usize::try_from(idx).ok()?;
    with_state(|st| match cow_get(&st.words.bufs, handle)? {
        WordsBuf::List(_, items) => items.get(i).map(Elem::to_words),
        _ => None,
    })
}

/// R2 overwrite of list slot `idx`: `1`; an out-of-bounds index fails atomically with `0` and
/// no trap, exactly like the single-word `sal_rt_list_set` (P2-17), and never splits a shared
/// buffer; a stale handle or bad slot traps.
pub(crate) fn list_set(handle: i64, idx: i64, src: &[i64], kinds: Option<&[u8]>) -> i64 {
    with_state(|st| {
        let width = match (usize::try_from(idx), cow_get(&st.words.bufs, handle)) {
            (Ok(i), Some(WordsBuf::List(w, items))) if i < items.len() => *w,
            (_, Some(WordsBuf::List(..))) => return 0,
            (_, None) => return stale_handle(handle, 0),
            _ => return trap_zero(),
        };
        let Some(elem) = make_elem(st, width, src, kinds) else {
            return trap_zero();
        };
        let slot = usize::try_from(idx).ok();
        let outcome = match (isolate(st, handle), slot) {
            (Some(WordsBuf::List(_, items)), Some(i)) => match items.get_mut(i) {
                Some(stored) => Ok((1, Some(std::mem::replace(stored, elem)))),
                None => Err(elem),
            },
            _ => Err(elem),
        };
        finish_write(st, outcome)
    })
}

// @sace-calls into_words
/// R4 dequeue: move the front slot (with its child aliases) out; `None` if empty or invalid,
/// which never splits a shared buffer.
pub(crate) fn queue_pop(handle: i64) -> Option<Vec<i64>> {
    with_state(|st| {
        if !matches!(cow_get(&st.words.bufs, handle), Some(WordsBuf::Queue(_, items)) if !items.is_empty()) {
            return None;
        }
        match isolate(st, handle)? {
            WordsBuf::Queue(_, items) => items.pop_front().map(Elem::into_words),
            _ => None,
        }
    })
}

/// R5 borrowed read of the queue front (`None` if empty or invalid).
pub(crate) fn queue_peek(handle: i64) -> Option<Vec<i64>> {
    with_state(|st| match cow_get(&st.words.bufs, handle)? {
        WordsBuf::Queue(_, items) => items.front().map(Elem::to_words),
        _ => None,
    })
}
