#![forbid(unsafe_code)]
//! Whole-tree reference counting for copy-on-write `Own<T>` boxes: the worklist release (an
//! `O(1)` call stack at any depth), its dry run, single-node path copying (`make_unique`), and
//! the `Secret<T>` scrub marks (zeroed only when a marked box's slot is freed). Child words are counted aliases, so a box's subtree is released
//! only when the box's own slot is freed, and shared subtrees survive their other parents.

use super::super::cow::{
    CowTable, cow_buffers_mut, cow_clone_handle, cow_get, cow_get_mut_isolated, cow_get_mut_shared,
    cow_ref_count, cow_release, cow_slot, cow_slot_rc,
};
use super::{OwnBox, child_links, release};
use std::collections::{BTreeMap, BTreeSet};

// @sace-calls cow_release
// @sace-calls child_links
// @sace-calls release
/// Release alias `root` and every child alias of each box freed on the way (worklist, no
/// recursion). `false` if `root` was null or dead; dead child links are skipped, and a handle
/// released twice (a forged duplicate link) is dead the second time, so nothing is freed twice.
pub(super) fn release_tree(owns: &mut CowTable<OwnBox>, root: i64) -> bool {
    let Some(freed) = cow_release(owns, root) else {
        return false;
    };
    let mut worklist = Vec::new();
    let mut next = freed;
    loop {
        if let Some(mut own) = next {
            worklist.extend(child_links(&own).map(|(_, child)| child));
            release(&mut own);
        }
        let Some(handle) = worklist.pop() else {
            return true;
        };
        next = cow_release(owns, handle).flatten();
    }
}

// @sace-calls cow_slot
// @sace-calls cow_slot_rc
// @sace-calls cow_get
// @sace-calls child_links
/// Dry run of [`release_tree`]`(root)`: the slots it would free, without changing anything.
fn doomed_slots(owns: &CowTable<OwnBox>, root: i64) -> BTreeSet<usize> {
    let (mut released, mut drops, mut doomed) = (BTreeSet::new(), BTreeMap::<usize, usize>::new(), BTreeSet::new());
    let mut worklist = vec![root];
    while let Some(handle) = worklist.pop() {
        let Some(slot) = cow_slot(owns, handle).filter(|_| released.insert(handle)) else {
            continue;
        };
        let count = drops.entry(slot).or_default();
        *count += 1;
        if *count >= cow_slot_rc(owns, slot) && doomed.insert(slot) {
            worklist.extend(cow_get(owns, handle).into_iter().flat_map(|own| child_links(own).map(|(_, c)| c)));
        }
    }
    doomed
}

// @sace-calls doomed_slots
// @sace-calls release_tree
// @sace-calls trap_zero
/// Store `val` into marked child slot `slot` of the unshared box `handle`, releasing the
/// displaced child `old`. Traps without mutating on a self-link (`val == handle`) or when that
/// release would free `handle`'s or `val`'s box (a cycle or a link the caller does not own).
pub(super) fn replace_child(owns: &mut CowTable<OwnBox>, handle: i64, slot: usize, old: i64, val: i64) -> i64 {
    if val == handle {
        return super::trap_zero();
    }
    if old == val {
        return 1;
    }
    let doomed = doomed_slots(owns, old);
    let dies = |h: i64| cow_slot(owns, h).is_some_and(|s| doomed.contains(&s));
    if dies(handle) || dies(val) {
        return super::trap_zero();
    }
    let Some(word) = super::unique_box(owns, handle).and_then(|own| own.words.get_mut(slot)) else {
        return super::trap_zero();
    };
    *word = val;
    release_tree(owns, old);
    1
}

// @sace-calls cow_get
// @sace-calls cow_ref_count
// @sace-calls cow_clone_handle
// @sace-calls cow_get_mut_isolated
// @sace-calls release_tree
// @sace-calls child_links
/// `sal_rt_own_make_unique`: `handle` itself when `rc == 1`; otherwise a fresh alias of every
/// child link (all checked live first), then a private copy of this one node with its child
/// words repointed at those aliases, bound to `handle` (the shared box keeps `rc - 1`).
/// `None` (nothing changed) on a dead handle, a dead child link, or handle exhaustion.
pub(super) fn make_unique(owns: &mut CowTable<OwnBox>, next_handle: &mut i64, handle: i64) -> Option<i64> {
    match cow_ref_count(owns, handle) {
        0 => return None,
        1 => return Some(handle),
        _ => {}
    }
    let links: Vec<(usize, i64)> = child_links(cow_get(owns, handle)?).collect();
    if links.iter().any(|&(_, child)| cow_ref_count(owns, child) == 0) {
        return None;
    }
    let wanted = links.len();
    let mut aliases = Vec::with_capacity(wanted);
    for (slot, child) in links {
        match cow_clone_handle(owns, child, next_handle) {
            0 => break,
            alias => aliases.push((slot, alias)),
        }
    }
    let copy = if aliases.len() == wanted { cow_get_mut_isolated(owns, handle) } else { None };
    let Some(copy) = copy else {
        for (_, alias) in aliases {
            release_tree(owns, alias);
        }
        return None;
    };
    for &(slot, alias) in &aliases {
        if let Some(word) = copy.words.get_mut(slot) {
            *word = alias;
        }
    }
    Some(handle)
}

// @sace-calls cow_get_mut_shared
/// `sal_rt_own_scrub`: set the sticky secret mark on box `handle` and nothing else (invalid
/// handles are a no-op). Zeroing is deferred to the box's final `rc == 0` release
/// ([`release_tree`]) or to reclamation ([`zero_secret_boxes`]), like
/// `sal_rt_secret_scrub_{str,bytes}`, `CowOwnModel.lean` and `sal_cow_own.qnt`: even an
/// `rc == 1` box may be reachable through a shared parent (`own(own(secret))` aliased by an
/// `O(1)` clone of the outer box only), so an eager zero would corrupt a live alias.
pub(in super::super) fn scrub_box(owns: &mut CowTable<OwnBox>, handle: i64) {
    if let Some((own, _)) = cow_get_mut_shared(owns, handle) {
        own.secret = true;
    }
}

// @sace-calls cow_buffers_mut
// @sace-calls release
/// Reclamation: zero every secret box in place before the table is cleared.
pub(in super::super) fn zero_secret_boxes(owns: &mut CowTable<OwnBox>) {
    for own in cow_buffers_mut(owns) {
        release(own);
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::cow::{CowTable, cow_alloc, cow_clone_handle, cow_get, cow_live_buffers, cow_new, cow_ref_count};
    use super::{OwnBox, make_unique, release, release_tree, replace_child, scrub_box, zero_secret_boxes};

    fn boxed(owns: &mut CowTable<OwnBox>, next: &mut i64, words: Vec<i64>, child_own_slots: Vec<usize>) -> i64 {
        cow_alloc(owns, next, OwnBox { words, child_own_slots, secret: false })
    }

    fn words(owns: &CowTable<OwnBox>, h: i64) -> Option<(Vec<i64>, bool)> {
        cow_get(owns, h).map(|o| (o.words.clone(), o.secret))
    }

    // @sace-calls boxed
    // @sace-calls words
    // @sace-calls make_unique
    // @sace-calls release_tree
    /// A shared root gets a private copy of that one node: its child is retained (`rc 2`), not
    /// copied, the secret mark survives, and releasing every alias frees each box exactly once.
    #[test]
    fn make_unique_copies_one_node_and_retains_children() {
        let (mut owns, mut next) = (cow_new::<OwnBox>(), 1);
        let leaf = boxed(&mut owns, &mut next, vec![7], Vec::new());
        let root = boxed(&mut owns, &mut next, vec![5, leaf], vec![1]);
        scrub_box(&mut owns, root);
        let alias = cow_clone_handle(&mut owns, root, &mut next);
        assert_eq!(make_unique(&mut owns, &mut next, leaf), Some(leaf), "rc == 1: in place");
        assert_eq!(make_unique(&mut owns, &mut next, root), Some(root));
        assert_eq!((cow_live_buffers(&owns), cow_ref_count(&owns, root), cow_ref_count(&owns, alias)), (3, 1, 1));
        let (copy, secret) = words(&owns, root).unwrap_or_default();
        assert_eq!((copy.len(), copy.first(), secret), (2, Some(&5), true), "the private copy stays secret");
        assert_ne!(copy[1], leaf, "the copy owns its own alias of the child");
        assert_eq!((cow_ref_count(&owns, leaf), words(&owns, copy[1])), (2, Some((vec![7], false))));
        assert_eq!(make_unique(&mut owns, &mut next, 404), None);
        assert!(release_tree(&mut owns, alias) && release_tree(&mut owns, root));
        assert!(!release_tree(&mut owns, root), "a released alias is dead");
        assert_eq!(cow_live_buffers(&owns), 0);
    }

    // @sace-calls boxed
    // @sace-calls make_unique
    /// A dead child link makes the path copy fail closed: no alias, no copy, `rc` unchanged.
    #[test]
    fn make_unique_rejects_dead_child_links_without_changes() {
        let (mut owns, mut next) = (cow_new::<OwnBox>(), 1);
        let root = boxed(&mut owns, &mut next, vec![9_999], vec![0]);
        let alias = cow_clone_handle(&mut owns, root, &mut next);
        assert_eq!(make_unique(&mut owns, &mut next, root), None);
        assert_eq!((cow_live_buffers(&owns), cow_ref_count(&owns, alias)), (1, 2));
    }

    // @sace-calls boxed
    // @sace-calls replace_child
    // @sace-calls release_tree
    /// A displaced child that is still shared survives; a re-parented grandchild the box does not
    /// own (it would die with its parent) traps without mutating.
    #[test]
    fn replace_child_releases_only_unshared_subtrees() {
        let (mut owns, mut next) = (cow_new::<OwnBox>(), 1);
        let leaf = boxed(&mut owns, &mut next, vec![3], Vec::new());
        let mid = boxed(&mut owns, &mut next, vec![leaf], vec![0]);
        let root = boxed(&mut owns, &mut next, vec![mid], vec![0]);
        assert_eq!(replace_child(&mut owns, root, 0, mid, leaf), 0, "leaf dies with mid");
        assert_eq!(replace_child(&mut owns, root, 0, mid, root), 0, "self link");
        let keep = cow_clone_handle(&mut owns, mid, &mut next);
        let fresh = boxed(&mut owns, &mut next, vec![1], Vec::new());
        assert_eq!(replace_child(&mut owns, root, 0, mid, fresh), 1);
        assert_eq!((cow_live_buffers(&owns), cow_ref_count(&owns, keep)), (4, 1), "shared mid survives");
        assert!(release_tree(&mut owns, keep) && release_tree(&mut owns, root));
        assert_eq!(cow_live_buffers(&owns), 0);
    }

    // @sace-calls boxed
    // @sace-calls words
    // @sace-calls scrub_box
    // @sace-calls zero_secret_boxes
    /// Scrub only marks, whatever the `rc` (Neon P0: the `rc == 1` inner box of a shared outer
    /// box is still read through the outer box's other alias); reclamation zeroes marked boxes.
    #[test]
    fn scrub_only_marks_and_reclaim_zeroes_marked_boxes() {
        let (mut owns, mut next) = (cow_new::<OwnBox>(), 1);
        let child = boxed(&mut owns, &mut next, vec![9], Vec::new());
        let sole = boxed(&mut owns, &mut next, vec![0x5EC1, child, 7], vec![1]);
        let alias = cow_clone_handle(&mut owns, sole, &mut next);
        for h in [sole, child, 0, 99] {
            scrub_box(&mut owns, h);
        }
        assert_eq!(words(&owns, alias), Some((vec![0x5EC1, child, 7], true)), "the alias still reads it");
        assert_eq!(words(&owns, child), Some((vec![9], true)), "an rc == 1 child of a shared box is not zeroed");
        assert!(release_tree(&mut owns, sole));
        assert_eq!(words(&owns, child), Some((vec![9], true)), "still linked from the live alias");
        zero_secret_boxes(&mut owns);
        assert_eq!((words(&owns, alias), words(&owns, child)), (Some((vec![0; 3], true)), Some((vec![0], true))));
    }

    // @sace-calls release
    /// The final `rc == 0` release zeroes every word of a marked box (and leaves a plain one).
    #[test]
    fn final_release_zeroes_a_marked_box() {
        let mut marked = OwnBox { words: vec![0x5EC3, 4], child_own_slots: vec![1], secret: true };
        let mut plain = OwnBox { words: vec![0x5EC3], child_own_slots: Vec::new(), secret: false };
        release(&mut marked);
        release(&mut plain);
        assert_eq!((marked.words, plain.words), (vec![0, 0], vec![0x5EC3]));
    }
}
