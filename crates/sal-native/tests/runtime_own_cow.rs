//! Wave 3A copy-on-write `Own<T>` through the native runtime ABI: a 50,000-node binary tree
//! (`[value, left, right]` boxes) cloned 1,000 times in `O(1)` without one extra live box, a
//! leaf edit through a shared snapshot that path-copies exactly the root-to-leaf path (one node
//! per level, siblings shared by a count bump), the snapshot staying intact, `sal_rt_own_same`
//! telling aliases from copies, and every box released at the end.

use sal_native::runtime::{
    sal_rt_live_allocations, sal_rt_own_clone, sal_rt_own_drop, sal_rt_own_get_word, sal_rt_own_make_unique,
    sal_rt_own_mark_child, sal_rt_own_new, sal_rt_own_same, sal_rt_own_scrub, sal_rt_own_set_word,
    sal_rt_own_take_child, sal_rt_take_arith_error,
};

mod common;

const NODES: i64 = 50_000;
const CLONES: usize = 1_000;

/// A balanced tree over `lo..=hi`: each node holds its key and two child links (`0` = empty).
fn grow(lo: i64, hi: i64) -> i64 {
    if lo > hi {
        return 0;
    }
    let mid = lo + (hi - lo) / 2;
    let node = sal_rt_own_new(3);
    assert_eq!(sal_rt_own_set_word(node, 0, mid), 1);
    for (slot, child) in [(1, grow(lo, mid - 1)), (2, grow(mid + 1, hi))] {
        assert_eq!(sal_rt_own_set_word(node, slot, child) + sal_rt_own_mark_child(node, slot), 2);
    }
    node
}

fn sum(node: i64) -> i64 {
    if node == 0 {
        return 0;
    }
    sal_rt_own_get_word(node, 0) + sum(sal_rt_own_get_word(node, 1)) + sum(sal_rt_own_get_word(node, 2))
}

/// The root-to-leftmost-leaf path length (in boxes).
fn left_depth(node: i64) -> i64 {
    if node == 0 { 0 } else { 1 + left_depth(sal_rt_own_get_word(node, 1)) }
}

/// Set the leftmost key to `value` through `root` (consumed): `make_unique` each box on the path
/// (a copy only while shared), relinking each private copy into its private parent.
fn edit_leftmost(root: i64, value: i64) -> i64 {
    let root = sal_rt_own_make_unique(root);
    let mut node = root;
    loop {
        let child = sal_rt_own_take_child(node, 1);
        if child == 0 {
            break;
        }
        let child = sal_rt_own_make_unique(child);
        assert_eq!(sal_rt_own_set_word(node, 1, child), 1);
        node = child;
    }
    assert_eq!(sal_rt_own_set_word(node, 0, value), 1);
    root
}

#[test]
fn tree_of_50k_nodes_clones_1000_times_in_o1_and_a_leaf_edit_copies_only_its_path() {
    let _guard = common::lock_and_reset();
    let root = grow(1, NODES);
    let expected = NODES * (NODES + 1) / 2;
    assert_eq!((sal_rt_live_allocations(), sum(root)), (NODES, expected));

    let clones: Vec<i64> = (0..CLONES).map(|_| sal_rt_own_clone(root)).collect();
    assert_eq!(sal_rt_live_allocations(), NODES, "1,000 O(1) clones allocate no box");
    assert!(clones.iter().all(|&c| c != root && sal_rt_own_same(c, root) == 1));
    for c in clones {
        assert_eq!(sal_rt_own_drop(c), 1);
    }
    assert_eq!(sal_rt_live_allocations(), NODES, "releasing aliases frees nothing");

    let snapshot = sal_rt_own_clone(root);
    let depth = left_depth(root);
    let edited = edit_leftmost(root, -7);
    assert_eq!(sal_rt_take_arith_error(), 0);
    assert_eq!(sal_rt_live_allocations(), NODES + depth, "exactly one copy per path level");
    assert_eq!(sum(snapshot), expected, "the snapshot is observationally intact");
    assert_eq!(sum(edited), expected - 1 - 7, "the edit sees its own write");
    let (mine, theirs) = (sal_rt_own_get_word(edited, 2), sal_rt_own_get_word(snapshot, 2));
    assert_eq!((sal_rt_own_same(edited, snapshot), sal_rt_own_same(mine, theirs)), (0, 1), "siblings stay shared");

    let edited_again = edit_leftmost(edited, -9);
    assert_eq!(sal_rt_live_allocations(), NODES + depth, "an unshared path is edited in place");
    assert_eq!(sum(edited_again), expected - 1 - 9);

    assert_eq!(sal_rt_own_drop(snapshot), 1);
    assert_eq!(sal_rt_live_allocations(), NODES, "the original path goes; shared siblings stay");
    assert_eq!(sal_rt_own_drop(edited_again), 1);
    assert_eq!((sal_rt_live_allocations(), sal_rt_take_arith_error()), (0, 0));
}

/// A parent holding child `c` and a child-slot store of `clone(c)` over `c` (WASM parity: there
/// the clone is the same handle): one reference is released, nothing leaks, the secret child
/// stays readable until the parent's drop frees it.
#[test]
fn storing_a_clone_of_the_child_over_itself_releases_one_reference() {
    let _guard = common::lock_and_reset();
    let (parent, child) = (sal_rt_own_new(1), sal_rt_own_new(1));
    assert_eq!(sal_rt_own_mark_child(parent, 0) + sal_rt_own_set_word(child, 0, 0x5EC7), 2);
    sal_rt_own_scrub(child);
    assert_eq!(sal_rt_own_set_word(parent, 0, child), 1);
    let twin = sal_rt_own_clone(sal_rt_own_get_word(parent, 0));
    assert_eq!(sal_rt_own_set_word(parent, 0, twin), 1);
    let held = sal_rt_own_get_word(parent, 0);
    assert_eq!((sal_rt_live_allocations(), sal_rt_own_get_word(held, 0)), (2, 0x5EC7));
    assert_eq!(sal_rt_own_make_unique(held), held, "the child is unshared again");
    assert_eq!(sal_rt_own_drop(parent), 1);
    assert_eq!((sal_rt_live_allocations(), sal_rt_take_arith_error()), (0, 0));
}

/// Neon P0 through the runtime ABI: `own(own(secret))` aliased by an `O(1)` clone of the outer
/// box; scrubbing the outer box and its `rc == 1` inner box (the scope-exit plan of one alias)
/// only marks them, so the other alias still reads the payload.
#[test]
fn scrub_of_a_shared_outer_box_never_zeroes_its_live_inner_box() {
    let _guard = common::lock_and_reset();
    let (outer, inner) = (sal_rt_own_new(1), sal_rt_own_new(1));
    assert_eq!(sal_rt_own_set_word(inner, 0, 99) + sal_rt_own_mark_child(outer, 0), 2);
    assert_eq!(sal_rt_own_set_word(outer, 0, inner), 1);
    let twin = sal_rt_own_clone(outer);
    sal_rt_own_scrub(outer);
    sal_rt_own_scrub(sal_rt_own_get_word(outer, 0));
    assert_eq!(sal_rt_own_drop(outer), 1);
    assert_eq!(sal_rt_own_get_word(sal_rt_own_get_word(twin, 0), 0), 99, "not 0");
    assert_eq!(sal_rt_own_drop(twin), 1);
    assert_eq!((sal_rt_live_allocations(), sal_rt_take_arith_error()), (0, 0));
}
