//! Unique value-semantic `Own<T>` boxes with iterative (O(1) call stack) deep clone and drop,
//! plus deterministic structural hash mixing. A box marked by `sal_rt_own_scrub` (`Secret<T>`
//! payloads, see `secret`) is zeroed whenever it is freed.

use super::ordered::trap_zero;
use super::secret::zero_words;
use super::{RuntimeState, alloc_handle, with_state};
use std::collections::{BTreeMap, BTreeSet};

/// Upper bound on payload words per box (8 MiB), rejecting absurd allocation requests.
const MAX_OWN_WORDS: usize = 1 << 20;

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const GOLDEN_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

/// Fixed-size owned box: `words` payload plus the sorted slot indices holding child `Own` handles.
#[derive(Clone)]
pub struct OwnBox {
    words: Vec<i64>,
    child_own_slots: Vec<usize>,
    /// Sticky `Secret<T>` bit (copied by deep clones): every word is zeroed when the box is freed.
    secret: bool,
}

// @sace-calls zero_words
/// Zero a removed secret box before it is freed.
fn release(own: &mut OwnBox) {
    if own.secret {
        zero_words(&mut own.words);
    }
}

/// `sal_rt_own_scrub`: mark box `handle` secret and zero its payload now (a box has one owner).
/// Child-link words stay until the box is freed, so its subtree is still released by the drop.
pub(super) fn scrub_box(owns: &mut BTreeMap<i64, OwnBox>, handle: i64) {
    let Some(OwnBox { words, child_own_slots, secret }) = owns.get_mut(&handle) else {
        return;
    };
    *secret = true;
    for (slot, word) in words.iter_mut().enumerate() {
        if child_own_slots.binary_search(&slot).is_err() {
            *word = 0;
        }
    }
    std::hint::black_box(&mut words[..]);
}

// @sace-calls zero_words
/// Reclamation: zero every secret box in place before the table is cleared.
pub(super) fn zero_secret_boxes(owns: &mut BTreeMap<i64, OwnBox>) {
    for own in owns.values_mut().filter(|own| own.secret) {
        zero_words(&mut own.words);
    }
}

/// Non-null `(slot, child_handle)` links stored in the marked child slots of `own`.
fn child_links(own: &OwnBox) -> impl Iterator<Item = (usize, i64)> + '_ {
    own.child_own_slots
        .iter()
        .filter_map(|&slot| own.words.get(slot).map(|&child| (slot, child)))
        .filter(|&(_, child)| child != 0)
}

/// Allocate a zeroed `Own` box of `word_count` 64-bit words.
///
/// Returns a handle `>= 1`, or `0` when `word_count` is negative, exceeds the per-box limit,
/// or handles are exhausted.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_new(word_count: i64) -> i64 {
    let Some(n) = usize::try_from(word_count)
        .ok()
        .filter(|&n| n <= MAX_OWN_WORDS)
    else {
        return 0;
    };
    with_state(|st| {
        let Some(id) = alloc_handle(st) else {
            return 0;
        };
        let own = OwnBox {
            words: vec![0; n],
            child_own_slots: Vec::new(),
            secret: false,
        };
        st.owns.insert(id, own);
        id
    })
}

/// Record that word `slot` of `handle` holds a child `Own` handle (idempotent, `1` on success).
///
/// Traps (sticky error + `0`) on invalid handle or out-of-bounds slot.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_mark_child(handle: i64, slot: i64) -> i64 {
    with_state(|st| {
        let Some(own) = st.owns.get_mut(&handle) else {
            return trap_zero();
        };
        let Some(i) = usize::try_from(slot).ok().filter(|&i| i < own.words.len()) else {
            return trap_zero();
        };
        if let Err(pos) = own.child_own_slots.binary_search(&i) {
            own.child_own_slots.insert(pos, i);
        }
        1
    })
}

/// Read payload word `slot`, trapping (sticky error + `0`) on invalid handle or out-of-bounds slot.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_get_word(handle: i64, slot: i64) -> i64 {
    let Ok(i) = usize::try_from(slot) else {
        return trap_zero();
    };
    with_state(|st| {
        st.owns
            .get(&handle)
            .and_then(|own| own.words.get(i).copied())
            .unwrap_or_else(trap_zero)
    })
}

/// Every live box reachable from `root` (including `root`) via an explicit worklist; empty when
/// `root` is null or dangling. Visited-set dedup makes cycles and aliasing terminate.
fn subtree_nodes(owns: &BTreeMap<i64, OwnBox>, root: i64) -> BTreeSet<i64> {
    let mut nodes = BTreeSet::new();
    let mut worklist = vec![root];
    while let Some(handle) = worklist.pop() {
        let Some(own) = owns.get(&handle) else {
            continue;
        };
        if nodes.insert(handle) {
            worklist.extend(child_links(own).map(|(_, child)| child));
        }
    }
    nodes
}

/// Store `val` into marked child slot `slot` of `handle`, freeing the displaced subtree `old`.
///
/// Traps without mutating when `val == handle` (self-cycle), or when the displaced subtree
/// contains `handle` or `val` (freeing it would leave a dangling parent or stored child).
fn replace_child(st: &mut RuntimeState, handle: i64, slot: usize, old: i64, val: i64) -> i64 {
    if val == handle {
        return trap_zero();
    }
    let displaced = if old == val {
        BTreeSet::new()
    } else {
        subtree_nodes(&st.owns, old)
    };
    if displaced.contains(&handle) || displaced.contains(&val) {
        return trap_zero();
    }
    let Some(word) = st.owns.get_mut(&handle).and_then(|own| own.words.get_mut(slot)) else {
        return trap_zero();
    };
    *word = val;
    for node in displaced {
        if let Some(mut own) = st.owns.remove(&node) {
            release(&mut own);
        }
    }
    1
}

/// Write payload word `slot` (`1` on success), trapping (sticky error + `0`) on invalid handle
/// or out-of-bounds slot.
///
/// Overwriting a marked child slot frees the displaced child subtree (no silent leak) and traps
/// on self-cycles; use [`sal_rt_own_take_child`] to move a child out without freeing it.
// @sace-calls replace_child
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_set_word(handle: i64, slot: i64, val: i64) -> i64 {
    let Ok(i) = usize::try_from(slot) else {
        return trap_zero();
    };
    with_state(|st| {
        let Some(own) = st.owns.get_mut(&handle) else {
            return trap_zero();
        };
        let is_child_slot = own.child_own_slots.binary_search(&i).is_ok();
        let Some(word) = own.words.get_mut(i) else {
            return trap_zero();
        };
        if !is_child_slot {
            *word = val;
            return 1;
        }
        let old = *word;
        replace_child(st, handle, i, old, val)
    })
}

/// Move the child handle out of marked child slot `slot`, nulling the slot and returning the
/// child (or `0` if the slot was already null) without freeing it.
///
/// Traps (sticky error + `0`) on invalid handle, out-of-bounds slot, or an unmarked slot.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_take_child(handle: i64, slot: i64) -> i64 {
    let Ok(i) = usize::try_from(slot) else {
        return trap_zero();
    };
    with_state(|st| {
        let Some(own) = st.owns.get_mut(&handle) else {
            return trap_zero();
        };
        if own.child_own_slots.binary_search(&i).is_err() {
            return trap_zero();
        }
        own.words.get_mut(i).map_or_else(trap_zero, std::mem::take)
    })
}

/// Copy box `src` into a fresh handle, rejecting any source visited twice (cycle or aliasing
/// would violate unique ownership) and any handle `>= pre_clone_limit`, which can only be a
/// dangling reference that might collide with a copy allocated during this clone.
fn copy_node(
    st: &mut RuntimeState,
    src: i64,
    pre_clone_limit: i64,
    seen: &mut BTreeSet<i64>,
    created: &mut Vec<i64>,
) -> Option<i64> {
    if src >= pre_clone_limit || !seen.insert(src) {
        return None;
    }
    let copy = st.owns.get(&src)?.clone();
    let id = alloc_handle(st)?;
    st.owns.insert(id, copy);
    created.push(id);
    Some(id)
}

/// Iterative worklist deep copy: each copied node's child slots are repointed at fresh copies.
fn clone_tree(st: &mut RuntimeState, root: i64, created: &mut Vec<i64>) -> Option<i64> {
    let pre_clone_limit = st.next_handle;
    let mut seen = BTreeSet::new();
    let new_root = copy_node(st, root, pre_clone_limit, &mut seen, created)?;
    let mut worklist = vec![new_root];
    while let Some(dst) = worklist.pop() {
        let pending: Vec<(usize, i64)> = st
            .owns
            .get(&dst)
            .map(|own| child_links(own).collect())
            .unwrap_or_default();
        for (slot, src_child) in pending {
            let new_child = copy_node(st, src_child, pre_clone_limit, &mut seen, created)?;
            if let Some(word) = st.owns.get_mut(&dst).and_then(|own| own.words.get_mut(slot)) {
                *word = new_child;
            }
            worklist.push(new_child);
        }
    }
    Some(new_root)
}

/// Deep-clone an `Own` tree into a fresh, fully independent tree (O(1) call stack).
///
/// Traps (sticky error + `0`, rolling back every partial copy) on invalid root, dangling child,
/// cyclic/aliased children, or handle exhaustion.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_clone(handle: i64) -> i64 {
    with_state(|st| {
        let mut created = Vec::new();
        if let Some(new_root) = clone_tree(st, handle, &mut created) {
            return new_root;
        }
        for partial in created {
            if let Some(mut own) = st.owns.remove(&partial) {
                release(&mut own);
            }
        }
        trap_zero()
    })
}

/// Free `root` and every transitively reachable child via an explicit worklist (no recursion).
/// Null and already-freed child handles are ignored, so cycles and aliasing terminate safely.
fn drop_tree(owns: &mut BTreeMap<i64, OwnBox>, root: i64) -> bool {
    if !owns.contains_key(&root) {
        return false;
    }
    let mut worklist = vec![root];
    while let Some(handle) = worklist.pop() {
        if let Some(mut own) = owns.remove(&handle) {
            worklist.extend(child_links(&own).map(|(_, child)| child));
            release(&mut own);
        }
    }
    true
}

/// Drop an `Own` tree iteratively with an O(1) call stack (`1` if freed, `0` if invalid/null).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(drop_tree(&mut st.owns, handle)))
}

/// Return the deterministic structural hash seed (64-bit FNV-1a offset basis).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_hash_init() -> i64 {
    FNV_OFFSET_BASIS.cast_signed()
}

/// SplitMix64 finalizer: a bijective avalanche permutation of 64-bit words.
const fn splitmix_finalize(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Fold `word` into hash accumulator `acc` (order-sensitive, bijective in each argument,
/// full avalanche, wrapping arithmetic only).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_hash_mix(acc: i64, word: i64) -> i64 {
    let folded = acc.cast_unsigned().wrapping_mul(FNV_PRIME)
        ^ word.cast_unsigned().wrapping_add(GOLDEN_GAMMA);
    splitmix_finalize(folded).cast_signed()
}

#[cfg(test)]
mod secret_tests {
    use super::{OwnBox, drop_tree, release, scrub_box, zero_secret_boxes};
    use std::collections::BTreeMap;

    fn boxed(words: Vec<i64>, child_own_slots: Vec<usize>) -> OwnBox {
        OwnBox { words, child_own_slots, secret: false }
    }

    fn words(owns: &BTreeMap<i64, OwnBox>, h: i64) -> Option<(Vec<i64>, bool)> {
        owns.get(&h).map(|o| (o.words.clone(), o.secret))
    }

    // @sace-calls boxed
    // @sace-calls words
    // @sace-calls scrub_box
    // @sace-calls drop_tree
    /// `sal_rt_own_scrub` zeroes the payload at once but keeps the child link, so the drop that
    /// follows still frees the whole subtree; invalid handles are a no-op.
    #[test]
    fn own_scrub_zeroes_the_payload_and_keeps_child_links_for_the_drop() {
        let mut owns = BTreeMap::from([(1, boxed(vec![0x5EC1, 2, 7], vec![1])), (2, boxed(vec![9], Vec::new()))]);
        scrub_box(&mut owns, 1);
        scrub_box(&mut owns, 0);
        scrub_box(&mut owns, 99);
        assert_eq!(words(&owns, 1), Some((vec![0, 2, 0], true)));
        assert_eq!(words(&owns, 2), Some((vec![9], false)), "a child is scrubbed by its own plan");
        assert_eq!(owns.len(), 2, "scrubbing allocates and frees nothing");
        assert!(drop_tree(&mut owns, 1));
        assert!(owns.is_empty(), "the subtree is still released");
    }

    // @sace-calls boxed
    // @sace-calls words
    // @sace-calls release
    // @sace-calls zero_secret_boxes
    #[test]
    fn freed_and_reclaimed_secret_boxes_are_zeroed() {
        let mut marked = boxed(vec![1, 2], Vec::new());
        marked.secret = true;
        let mut owns = BTreeMap::from([(1, marked.clone()), (2, boxed(vec![4], Vec::new()))]);
        release(&mut marked);
        assert_eq!(marked.words, [0, 0]);
        let mut plain = boxed(vec![3], Vec::new());
        release(&mut plain);
        assert_eq!(plain.words, [3], "unmarked boxes are freed as before");
        zero_secret_boxes(&mut owns);
        assert_eq!((words(&owns, 1), words(&owns, 2)), (Some((vec![0, 0], true)), Some((vec![4], false))));
    }
}
