//! Copy-on-write value-semantic `Own<T>` boxes on a [`CowTable`] (Wave 3A), plus deterministic
//! structural hash mixing. Every handle is one counted alias of a box slot (`rc` starts at `1`):
//!
//! * `sal_rt_own_clone` is an `O(1)` alias (`rc += 1`): no child traversal, no node copy.
//! * In-place writes (`set_word`, `mark_child`, `take_child`) require `rc == 1` and trap
//!   otherwise, so a shared box is never mutated; `sal_rt_own_make_unique` first gives a handle
//!   a private box, copying only that one node (its child links retained, `O(width)`) when shared.
//! * `sal_rt_own_drop` releases one alias; a box whose last alias goes frees its slot and
//!   releases its child links through an explicit worklist (an `O(1)` call stack at any depth).
//!
//! A box marked by `sal_rt_own_scrub` (`Secret<T>` payloads, see `secret`) is zeroed only when
//! its slot is freed (the final `rc == 0` release, or reclamation), never at the scrub itself,
//! and a private copy keeps the mark.

use super::cow::{CowTable, cow_alloc, cow_clone_live, cow_get, cow_get_mut_unique, cow_slot};
use super::ordered::trap_zero;
use super::secret::zero_words;
use super::with_state;
use crate::plan::{GOLDEN_GAMMA, SPLITMIX_STEPS};

#[path = "own_tree.rs"]
mod tree;

pub(super) use tree::{scrub_box, zero_secret_boxes};
use tree::{make_unique, release_tree, replace_child};

/// Upper bound on payload words per box (8 MiB), rejecting absurd allocation requests.
const MAX_OWN_WORDS: usize = 1 << 20;

/// Fixed-size box payload: `words` plus the sorted slot indices holding child `Own` handles
/// (each child word is this box's own counted alias of the child).
#[derive(Clone)]
pub struct OwnBox {
    words: Vec<i64>,
    child_own_slots: Vec<usize>,
    /// Sticky `Secret<T>` bit (kept by private copies): every word is zeroed when the box is freed.
    secret: bool,
}

// @sace-calls zero_words
/// Zero a freed secret box before its storage is dropped.
fn release(own: &mut OwnBox) {
    if own.secret {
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

// @sace-calls cow_get_mut_unique
/// The box behind `handle` for an in-place write: `None` (the caller traps) unless `handle` is
/// live with `rc == 1` (a shared box is never mutated in place).
fn unique_box(owns: &mut CowTable<OwnBox>, handle: i64) -> Option<&mut OwnBox> {
    cow_get_mut_unique(owns, handle)
}

// @sace-calls cow_alloc
/// Allocate a zeroed `Own` box of `word_count` 64-bit words (`rc == 1`).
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
        let own = OwnBox {
            words: vec![0; n],
            child_own_slots: Vec::new(),
            secret: false,
        };
        cow_alloc(&mut st.owns, &mut st.next_handle, own)
    })
}

// @sace-calls unique_box
/// Record that word `slot` of `handle` holds a child `Own` handle (idempotent, `1` on success).
///
/// Traps (sticky error + `0`) on an invalid or shared handle or an out-of-bounds slot.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_mark_child(handle: i64, slot: i64) -> i64 {
    with_state(|st| {
        let Some(own) = unique_box(&mut st.owns, handle) else {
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
        cow_get(&st.owns, handle)
            .and_then(|own| own.words.get(i).copied())
            .unwrap_or_else(trap_zero)
    })
}

// @sace-calls unique_box
// @sace-calls replace_child
/// Write payload word `slot` of the unshared box `handle` (`1` on success), trapping (sticky
/// error + `0`) on an invalid or shared handle or an out-of-bounds slot.
///
/// Storing into a marked child slot hands `val`'s reference to the box and releases the
/// displaced child (no silent leak); see [`replace_child`] for the cycle checks. Use
/// [`sal_rt_own_take_child`] to move a child out without releasing it.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_set_word(handle: i64, slot: i64, val: i64) -> i64 {
    let Ok(i) = usize::try_from(slot) else {
        return trap_zero();
    };
    with_state(|st| {
        let Some(own) = unique_box(&mut st.owns, handle) else {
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
        replace_child(&mut st.owns, handle, i, old, val)
    })
}

// @sace-calls unique_box
/// Move the child handle out of marked child slot `slot` of the unshared box `handle`, nulling
/// the slot and returning the child (or `0` if the slot was already null) without releasing it.
///
/// Traps (sticky error + `0`) on an invalid or shared handle, an out-of-bounds slot, or an
/// unmarked slot.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_take_child(handle: i64, slot: i64) -> i64 {
    let Ok(i) = usize::try_from(slot) else {
        return trap_zero();
    };
    with_state(|st| {
        let Some(own) = unique_box(&mut st.owns, handle) else {
            return trap_zero();
        };
        if own.child_own_slots.binary_search(&i).is_err() {
            return trap_zero();
        }
        own.words.get_mut(i).map_or_else(trap_zero, std::mem::take)
    })
}

// @sace-calls cow_clone_live
/// `O(1)` copy-on-write clone: a fresh alias of the same box (`rc += 1`), whatever the depth of
/// its tree. Traps (sticky error + `0`) on a null or dead handle.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_clone(handle: i64) -> i64 {
    if handle == 0 {
        return trap_zero();
    }
    with_state(|st| cow_clone_live(&mut st.owns, handle, &mut st.next_handle))
}

// @sace-calls make_unique
/// `make_unique`: a handle to an unshared box with the contents of `handle`, which it consumes.
/// `rc == 1` returns `handle` itself (zero allocation); `rc > 1` gives `handle` a private copy of
/// that single node (child links retained in `O(1)` each, never a subtree copy, the `Secret`
/// mark kept) and leaves the shared box to its other aliases. Traps (sticky error + `0`, nothing
/// changed) on a null or dead handle, a dead child link, or handle exhaustion.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_make_unique(handle: i64) -> i64 {
    with_state(|st| make_unique(&mut st.owns, &mut st.next_handle, handle).unwrap_or_else(trap_zero))
}

// @sace-calls release_tree
/// Release one alias of an `Own` box with an `O(1)` call stack (`1` if `handle` was live, `0`
/// if null or dead); boxes whose last alias goes are freed with their now-unowned subtrees.
///
/// A dead non-null handle (double drop, stale or forged) deliberately returns `0` without a
/// trap (pinned by `runtime_p112::own_words_children_and_traps`): every native alias is its
/// own handle, released at most once, so a dead one names no box and the no-op is memory safe,
/// and [`release_tree`] skips dead child links the same way. The WebAssembly `sal_rt_own_drop`
/// (`wasm::heap_own_tree::drop_body`) traps instead, like the native container drops
/// (`cow::cow_drop_live`): there every clone *is* the same generational handle, so a drop
/// through a dead one means a reference count went wrong and must fail closed. Compiled code
/// only drops live handles, so both agree on every well-formed program.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(release_tree(&mut st.owns, handle)))
}

// @sace-calls cow_slot
/// `1` when `a` and `b` are live aliases of the same copy-on-write box, else `0` (never traps,
/// moves no count): the `O(1)` fast path of a structural `==` whose payload compares
/// reflexively (see `plan::own_eq`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_same(a: i64, b: i64) -> i64 {
    with_state(|st| i64::from(cow_slot(&st.owns, a).is_some_and(|s| cow_slot(&st.owns, b) == Some(s))))
}

/// Return the deterministic structural hash seed (64-bit FNV-1a offset basis).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_hash_init() -> i64 {
    crate::plan::FNV_OFFSET_BASIS.cast_signed()
}

/// SplitMix64 finalizer: a bijective avalanche permutation of 64-bit words.
const fn splitmix_finalize(mut z: u64) -> u64 {
    let [(s0, m0), (s1, m1)] = SPLITMIX_STEPS;
    z = (z ^ (z >> s0)).wrapping_mul(m0);
    z = (z ^ (z >> s1)).wrapping_mul(m1);
    z ^ (z >> 31)
}

/// Fold `word` into hash accumulator `acc` (order-sensitive, bijective in each argument,
/// full avalanche, wrapping arithmetic only).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_hash_mix(acc: i64, word: i64) -> i64 {
    let folded = acc.cast_unsigned().wrapping_mul(crate::plan::FNV_PRIME)
        ^ word.cast_unsigned().wrapping_add(GOLDEN_GAMMA);
    splitmix_finalize(folded).cast_signed()
}
