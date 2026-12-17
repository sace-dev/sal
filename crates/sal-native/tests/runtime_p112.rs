use sal_native::runtime::{
    runtime_symbols, sal_rt_hash_init, sal_rt_hash_mix, sal_rt_live_allocations, sal_rt_map_clone,
    sal_rt_map_drop, sal_rt_map_get, sal_rt_map_has, sal_rt_map_key_at, sal_rt_map_len,
    sal_rt_map_new, sal_rt_map_rc, sal_rt_map_remove, sal_rt_map_set, sal_rt_map_val_at,
    sal_rt_own_clone, sal_rt_own_drop, sal_rt_own_get_word, sal_rt_own_make_unique, sal_rt_own_mark_child, sal_rt_own_new,
    sal_rt_own_same, sal_rt_own_set_word, sal_rt_own_take_child, sal_rt_queue_clone, sal_rt_queue_drop,
    sal_rt_queue_len, sal_rt_queue_new, sal_rt_queue_peek, sal_rt_queue_pop, sal_rt_queue_push, sal_rt_queue_rc,
    sal_rt_set_clone, sal_rt_set_contains, sal_rt_set_drop, sal_rt_set_get_at, sal_rt_set_insert,
    sal_rt_set_len, sal_rt_set_new, sal_rt_set_rc, sal_rt_set_remove, sal_rt_take_arith_error,
};
use std::collections::{BTreeMap, BTreeSet};

mod common;

fn trapped() -> bool {
    sal_rt_take_arith_error() != 0
}

fn map_pairs(map: i64) -> Vec<(i64, i64)> {
    (0..sal_rt_map_len(map))
        .map(|i| (sal_rt_map_key_at(map, i), sal_rt_map_val_at(map, i)))
        .collect()
}

fn set_items(set: i64) -> Vec<i64> {
    (0..sal_rt_set_len(set)).map(|i| sal_rt_set_get_at(set, i)).collect()
}

#[test]
fn map_insertion_order_update_and_remove() {
    let _guard = common::lock_and_reset();
    let map = sal_rt_map_new();
    for (k, v) in [(30, 1), (-5, 2), (100, 3), (7, 4)] {
        assert_eq!(sal_rt_map_set(map, k, v), 1);
    }
    assert_eq!(map_pairs(map), vec![(30, 1), (-5, 2), (100, 3), (7, 4)]);

    assert_eq!(sal_rt_map_set(map, -5, 20), 1);
    assert_eq!(map_pairs(map), vec![(30, 1), (-5, 20), (100, 3), (7, 4)]);

    assert_eq!(sal_rt_map_remove(map, 30), 1);
    assert_eq!(sal_rt_map_remove(map, 30), 0);
    assert_eq!(sal_rt_map_remove(map, 12345), 0);
    assert_eq!(map_pairs(map), vec![(-5, 20), (100, 3), (7, 4)]);
    assert_eq!(sal_rt_map_get(map, 7), 4);
    assert_eq!(sal_rt_map_has(map, 30), 0);

    assert_eq!(sal_rt_map_set(map, 30, 9), 1);
    assert_eq!(map_pairs(map), vec![(-5, 20), (100, 3), (7, 4), (30, 9)]);
    assert_eq!(sal_rt_map_remove(map, 100), 1);
    assert_eq!(map_pairs(map), vec![(-5, 20), (7, 4), (30, 9)]);
    assert_eq!(sal_rt_map_get(map, 30), 9);
    assert!(!trapped());

    assert_eq!(sal_rt_map_get(map, 100), 0);
    assert!(trapped());
    assert_eq!(sal_rt_map_drop(map), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn map_cow_isolation_and_oob_traps() {
    let _guard = common::lock_and_reset();
    let a = sal_rt_map_new();
    assert_eq!(sal_rt_map_set(a, 1, 10), 1);
    assert_eq!(sal_rt_map_set(a, 2, 20), 1);
    let b = sal_rt_map_clone(a);
    assert_eq!((sal_rt_map_rc(a), sal_rt_map_rc(b)), (2, 2));
    assert_eq!(sal_rt_live_allocations(), 1);

    assert_eq!(sal_rt_map_remove(b, 99), 0);
    assert_eq!(sal_rt_map_rc(a), 2, "absent-key remove must not split");
    assert_eq!(sal_rt_map_remove(b, 1), 1);
    assert_eq!((sal_rt_map_rc(a), sal_rt_map_rc(b)), (1, 1));
    assert_eq!(map_pairs(a), vec![(1, 10), (2, 20)]);
    assert_eq!(map_pairs(b), vec![(2, 20)]);
    assert_eq!(sal_rt_live_allocations(), 2);

    assert_eq!(sal_rt_map_set(a, 2, 200), 1);
    assert_eq!(sal_rt_map_rc(a), 1);
    assert_eq!(map_pairs(a), vec![(1, 10), (2, 200)]);
    assert_eq!(map_pairs(b), vec![(2, 20)]);
    assert!(!trapped());

    for (handle, idx) in [(a, 2), (a, -1), (b, 1), (9999, 0)] {
        assert_eq!(sal_rt_map_key_at(handle, idx), 0);
        assert!(trapped(), "key_at({handle}, {idx}) must trap");
        assert_eq!(sal_rt_map_val_at(handle, idx), 0);
        assert!(trapped(), "val_at({handle}, {idx}) must trap");
    }
    assert_eq!(sal_rt_map_remove(9999, 1), 0);
    assert_eq!(sal_rt_map_drop(a), 1);
    assert_eq!(sal_rt_map_drop(b), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn set_order_dedup_remove_and_cow() {
    let _guard = common::lock_and_reset();
    let set = sal_rt_set_new();
    for v in [5, -3, 9, 5, 0, -3] {
        let _ = sal_rt_set_insert(set, v);
    }
    assert_eq!(set_items(set), vec![5, -3, 9, 0]);
    assert_eq!(sal_rt_set_insert(set, 9), 0);
    assert_eq!(sal_rt_set_insert(set, 42), 1);
    assert_eq!(sal_rt_set_contains(set, -3), 1);
    assert_eq!(sal_rt_set_contains(set, 77), 0);
    assert_eq!(sal_rt_set_remove(set, -3), 1);
    assert_eq!(sal_rt_set_remove(set, -3), 0);
    assert_eq!(set_items(set), vec![5, 9, 0, 42]);

    let alias = sal_rt_set_clone(set);
    assert_eq!((sal_rt_set_rc(set), sal_rt_set_rc(alias)), (2, 2));
    assert_eq!(sal_rt_set_insert(alias, 5), 0);
    assert_eq!(sal_rt_set_remove(alias, 1234), 0);
    assert_eq!(sal_rt_set_rc(set), 2, "no-op insert/remove must not split");
    assert_eq!(sal_rt_set_insert(alias, 8), 1);
    assert_eq!((sal_rt_set_rc(set), sal_rt_set_rc(alias)), (1, 1));
    assert_eq!(set_items(set), vec![5, 9, 0, 42]);
    assert_eq!(set_items(alias), vec![5, 9, 0, 42, 8]);
    assert_eq!(sal_rt_live_allocations(), 2);
    assert!(!trapped());

    for (handle, idx) in [(set, 4), (set, -1), (9999, 0)] {
        assert_eq!(sal_rt_set_get_at(handle, idx), 0);
        assert!(trapped(), "get_at({handle}, {idx}) must trap");
    }
    assert_eq!(sal_rt_set_insert(9999, 1), 0);
    assert_eq!(sal_rt_set_len(9999), 0);
    assert_eq!(sal_rt_set_drop(set), 1);
    assert_eq!(sal_rt_set_drop(alias), 1);
    assert_eq!(sal_rt_set_drop(alias), 0);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn queue_fifo_cow_and_empty_traps() {
    let _guard = common::lock_and_reset();
    let q = sal_rt_queue_new();
    for (i, v) in [10, 20, 30].into_iter().enumerate() {
        assert_eq!(sal_rt_queue_push(q, v), i64::try_from(i + 1).unwrap_or(-1));
    }
    let alias = sal_rt_queue_clone(q);
    assert_eq!((sal_rt_queue_rc(q), sal_rt_queue_rc(alias)), (2, 2));
    assert_eq!(sal_rt_queue_peek(alias), 10);
    assert_eq!(sal_rt_queue_rc(q), 2, "peek must not split");
    assert_eq!(sal_rt_queue_pop(alias), 10);
    assert_eq!((sal_rt_queue_rc(q), sal_rt_queue_rc(alias)), (1, 1));
    assert_eq!(sal_rt_queue_len(q), 3);
    assert_eq!(sal_rt_queue_len(alias), 2);
    assert_eq!(sal_rt_queue_push(alias, 40), 3);
    let drained: Vec<i64> = (0..3).map(|_| sal_rt_queue_pop(alias)).collect();
    assert_eq!(drained, vec![20, 30, 40]);
    let original: Vec<i64> = (0..3).map(|_| sal_rt_queue_pop(q)).collect();
    assert_eq!(original, vec![10, 20, 30]);
    assert!(!trapped());

    for handle in [q, alias, 9999] {
        assert_eq!(sal_rt_queue_pop(handle), 0);
        assert!(trapped(), "pop({handle}) must trap");
        assert_eq!(sal_rt_queue_peek(handle), 0);
        assert!(trapped(), "peek({handle}) must trap");
    }
    assert_eq!(sal_rt_queue_push(9999, 1), 0);
    assert_eq!(sal_rt_queue_len(9999), 0);
    assert_eq!(sal_rt_live_allocations(), 2);
    assert_eq!(sal_rt_queue_drop(q), 1);
    assert_eq!(sal_rt_queue_drop(alias), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn own_words_children_and_traps() {
    let _guard = common::lock_and_reset();
    assert_eq!(sal_rt_own_new(-1), 0);
    assert_eq!(sal_rt_own_new(i64::MAX), 0);
    let leaf = sal_rt_own_new(1);
    let root = sal_rt_own_new(3);
    assert!(leaf >= 1 && root >= 1);
    assert_eq!(sal_rt_own_get_word(root, 2), 0);
    assert_eq!(sal_rt_own_set_word(leaf, 0, 77), 1);
    assert_eq!(sal_rt_own_set_word(root, 0, 5), 1);
    assert_eq!(sal_rt_own_set_word(root, 1, leaf), 1);
    assert_eq!(sal_rt_own_mark_child(root, 1), 1);
    assert_eq!(sal_rt_own_mark_child(root, 1), 1);
    assert_eq!(sal_rt_own_mark_child(root, 2), 1);
    assert!(!trapped());

    for (handle, slot) in [(root, 3), (root, -1), (9999, 0)] {
        assert_eq!(sal_rt_own_get_word(handle, slot), 0);
        assert!(trapped());
        assert_eq!(sal_rt_own_set_word(handle, slot, 1), 0);
        assert!(trapped());
        assert_eq!(sal_rt_own_mark_child(handle, slot), 0);
        assert!(trapped());
    }

    let copy = sal_rt_own_clone(root);
    assert!(copy != root && sal_rt_own_same(copy, root) == 1 && sal_rt_own_same(0, 0) == 0 && !trapped());
    assert_eq!((sal_rt_own_get_word(copy, 1), sal_rt_live_allocations()), (leaf, 2), "an O(1) alias shares the box");
    assert_traps("set_word(shared copy)", sal_rt_own_set_word(copy, 0, 1));
    assert_eq!((sal_rt_own_make_unique(copy), sal_rt_own_same(copy, root)), (copy, 0), "a path copy is a new box");
    let copied_leaf = sal_rt_own_get_word(copy, 1);
    assert!(copied_leaf != leaf && copied_leaf >= 1 && !trapped());
    assert_eq!((sal_rt_own_get_word(copy, 0), sal_rt_own_get_word(copy, 2)), (5, 0), "null child slots stay null");
    assert_eq!(sal_rt_live_allocations(), 3, "make_unique copies one node, never its subtree");
    assert_traps("set_word(shared leaf)", sal_rt_own_set_word(copied_leaf, 0, 1));
    assert_eq!(sal_rt_own_drop(root), 1);
    assert_traps("released child alias", sal_rt_own_get_word(leaf, 0));
    assert_eq!((sal_rt_own_get_word(copied_leaf, 0), sal_rt_live_allocations()), (77, 2), "shared child survives");
    assert_eq!(sal_rt_own_drop(root), 0);
    assert_eq!(sal_rt_own_drop(0), 0);
    assert_eq!(sal_rt_own_drop(copy), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

/// A clone never walks the tree (a forged cycle or dangling link clones in `O(1)`); the path copy
/// of `make_unique` fails closed on a dead child link, and a cyclic drop still terminates.
#[test]
fn own_clone_is_o1_and_make_unique_rejects_dangling_children_without_leaks() {
    let _guard = common::lock_and_reset();
    let (a, b) = (sal_rt_own_new(1), sal_rt_own_new(1));
    assert_eq!(sal_rt_own_set_word(a, 0, b) + sal_rt_own_set_word(b, 0, a), 2);
    assert_eq!(sal_rt_own_mark_child(a, 0) + sal_rt_own_mark_child(b, 0), 2);
    let alias = sal_rt_own_clone(a);
    assert!(alias >= 1 && !trapped());
    assert_eq!((sal_rt_own_drop(alias), sal_rt_live_allocations()), (1, 2));
    let dangling = sal_rt_own_new(1);
    assert_eq!(sal_rt_own_set_word(dangling, 0, 424_242) + sal_rt_own_mark_child(dangling, 0), 2);
    let shared = sal_rt_own_clone(dangling);
    assert_traps("make_unique(dead child link)", sal_rt_own_make_unique(shared));
    assert_traps("clone(dead)", sal_rt_own_clone(9999));
    assert_traps("clone(null)", sal_rt_own_clone(0));
    assert_eq!(sal_rt_live_allocations(), 3, "a failed path copy allocates nothing");
    assert_eq!(sal_rt_own_drop(a), 1, "cyclic drop terminates");
    assert_eq!(sal_rt_own_drop(dangling) + sal_rt_own_drop(shared), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
}

const DEEP_NODES: i64 = 100_000;

fn build_chain(nodes: i64) -> i64 {
    let mut head = 0;
    for value in 0..nodes {
        let node = sal_rt_own_new(2);
        assert_eq!(sal_rt_own_set_word(node, 0, value), 1);
        assert_eq!(sal_rt_own_set_word(node, 1, head), 1);
        assert_eq!(sal_rt_own_mark_child(node, 1), 1);
        head = node;
    }
    head
}

fn chain_values(head: i64) -> (i64, i64, i64) {
    let (mut count, mut sum, mut last) = (0_i64, 0_i64, -1_i64);
    let mut cursor = head;
    while cursor != 0 {
        last = sal_rt_own_get_word(cursor, 0);
        sum = sum.wrapping_add(last);
        count += 1;
        cursor = sal_rt_own_get_word(cursor, 1);
    }
    (count, sum, last)
}

#[test]
fn own_100k_deep_chain_iterative_clone_and_drop() {
    let _guard = common::lock_and_reset();
    let original = build_chain(DEEP_NODES);
    assert_eq!(sal_rt_live_allocations(), DEEP_NODES);

    let copy = sal_rt_own_clone(original);
    assert!(copy >= 1 && !trapped());
    assert_eq!(sal_rt_live_allocations(), DEEP_NODES, "an O(1) clone allocates nothing");
    let expected_sum = DEEP_NODES * (DEEP_NODES - 1) / 2;
    assert_eq!(chain_values(original), (DEEP_NODES, expected_sum, 0));
    assert_eq!(chain_values(copy), (DEEP_NODES, expected_sum, 0));

    assert_eq!((sal_rt_own_make_unique(copy), sal_rt_own_set_word(copy, 0, -1)), (copy, 1));
    assert_eq!(sal_rt_own_get_word(original, 0), DEEP_NODES - 1);
    assert_eq!(sal_rt_live_allocations(), DEEP_NODES + 1, "only the edited node was copied");

    assert_eq!((sal_rt_own_drop(original), sal_rt_live_allocations()), (1, DEEP_NODES), "the shared tail survives");
    assert_eq!((sal_rt_own_drop(copy), sal_rt_live_allocations(), trapped()), (1, 0, false));
}

fn hash_words(words: &[i64]) -> i64 {
    words.iter().fold(sal_rt_hash_init(), |acc, &w| sal_rt_hash_mix(acc, w))
}

#[test]
fn hash_is_deterministic_order_sensitive_and_dispersed() {
    assert_eq!(sal_rt_hash_init(), sal_rt_hash_init());
    assert_eq!(sal_rt_hash_mix(1, 2), sal_rt_hash_mix(1, 2));
    assert_eq!(hash_words(&[1, 2, 3]), hash_words(&[1, 2, 3]));
    assert_ne!(hash_words(&[1, 2]), hash_words(&[2, 1]));
    assert_ne!(hash_words(&[0]), hash_words(&[0, 0]));
    assert_ne!(sal_rt_hash_mix(i64::MIN, i64::MAX), sal_rt_hash_mix(i64::MAX, i64::MIN));

    let seed = sal_rt_hash_init();
    let mut seen = BTreeSet::new();
    let mut low_bytes = BTreeSet::new();
    for w in -5_000_i64..5_000 {
        let h = sal_rt_hash_mix(seed, w);
        assert!(seen.insert(h), "collision for word {w}");
        low_bytes.insert(h & 0xff);
    }
    assert_eq!(low_bytes.len(), 256, "low byte must cover every bucket");

    let mut flipped_bits = 0_u64;
    let samples = 64 * 64;
    for w in 0..64_i64 {
        let base = sal_rt_hash_mix(seed, w.wrapping_mul(0x5851_f42d));
        for bit in 0..64 {
            let other = sal_rt_hash_mix(seed, w.wrapping_mul(0x5851_f42d) ^ (1_i64 << bit));
            flipped_bits += u64::from((base ^ other).count_ones());
        }
    }
    let mean = flipped_bits / samples;
    assert!((28..=36).contains(&mean), "avalanche mean {mean} bits outside 28..=36");
}

macro_rules! named {
    ($($f:ident),* $(,)?) => { [$((stringify!($f), $f as *const u8)),*] };
}

#[test]
fn runtime_symbols_register_every_p112_export() {
    let table: BTreeMap<&str, *const u8> = runtime_symbols().into_iter().collect();
    let p112 = named!(
        sal_rt_map_remove, sal_rt_map_key_at, sal_rt_map_val_at, sal_rt_set_new, sal_rt_set_clone,
        sal_rt_set_drop, sal_rt_set_rc, sal_rt_set_insert, sal_rt_set_contains, sal_rt_set_remove,
        sal_rt_set_len, sal_rt_set_get_at, sal_rt_queue_new, sal_rt_queue_clone, sal_rt_queue_drop,
        sal_rt_queue_rc, sal_rt_queue_push, sal_rt_queue_pop, sal_rt_queue_peek, sal_rt_queue_len,
        sal_rt_own_new, sal_rt_own_mark_child, sal_rt_own_get_word, sal_rt_own_set_word,
        sal_rt_own_take_child, sal_rt_own_clone, sal_rt_own_drop, sal_rt_hash_init, sal_rt_hash_mix,
        sal_rt_own_make_unique, sal_rt_own_same,
    );
    assert_eq!(p112.len(), 31);
    for (name, ptr) in p112 {
        assert_eq!(table.get(name).copied(), Some(ptr), "{name} missing or mis-mapped");
    }
}

fn assert_traps(label: &str, result: i64) {
    assert_eq!(result, 0, "{label} must return the trap sentinel");
    assert!(trapped(), "{label} must set the sticky trap flag");
}

#[test]
fn own_empty_box_and_i64_min_boundaries_trap() {
    let _guard = common::lock_and_reset();
    let empty = sal_rt_own_new(0);
    assert!(empty >= 1);
    assert_traps("get_word(empty, 0)", sal_rt_own_get_word(empty, 0));
    assert_traps("set_word(empty, 0)", sal_rt_own_set_word(empty, 0, 1));
    assert_traps("mark_child(empty, 0)", sal_rt_own_mark_child(empty, 0));
    let copy = sal_rt_own_clone(empty);
    assert!(copy >= 1 && copy != empty && !trapped());
    assert_eq!(sal_rt_own_new(i64::MIN), 0);
    let (own, map, set) = (sal_rt_own_new(1), sal_rt_map_new(), sal_rt_set_new());
    assert_eq!((sal_rt_map_set(map, 1, 2), sal_rt_set_insert(set, 3)), (1, 1));
    assert_traps("get_word(MIN)", sal_rt_own_get_word(own, i64::MIN));
    assert_traps("set_word(MIN)", sal_rt_own_set_word(own, i64::MIN, 1));
    assert_traps("mark_child(MIN)", sal_rt_own_mark_child(own, i64::MIN));
    assert_traps("get_word(MIN handle)", sal_rt_own_get_word(i64::MIN, 0));
    assert_traps("key_at(MIN)", sal_rt_map_key_at(map, i64::MIN));
    assert_traps("val_at(MIN)", sal_rt_map_val_at(map, i64::MIN));
    assert_traps("get_at(MIN)", sal_rt_set_get_at(set, i64::MIN));
    assert_eq!(sal_rt_own_get_word(own, 0), 0, "failed writes leave the box untouched");

    assert_eq!(sal_rt_own_drop(empty) + sal_rt_own_drop(copy) + sal_rt_own_drop(own), 3);
    assert_eq!(sal_rt_map_drop(map) + sal_rt_set_drop(set), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert!(!trapped());
}

/// `make_unique` checks every child link before minting aliases, so a dangling link to the next
/// handle number never reads the alias minted for it; a forged diamond never double-frees.
#[test]
fn own_make_unique_rejects_dangling_future_handle_and_diamond_never_double_frees() {
    let _guard = common::lock_and_reset();
    let (root, leaf) = (sal_rt_own_new(2), sal_rt_own_new(1));
    // Handles carry the thread tag above bit 40; the per-thread counter is pinned below it.
    assert_eq!((root & 0xFF_FFFF_FFFF, leaf - root), (1, 1), "reproducer pins handle numbering");
    assert_eq!(sal_rt_own_set_word(root, 0, leaf) + sal_rt_own_set_word(root, 1, root + 3), 2);
    assert_eq!(sal_rt_own_mark_child(root, 0) + sal_rt_own_mark_child(root, 1), 2);
    // The clone is `root + 2`; an alias of `leaf` would land at `root + 3`.
    assert_eq!(sal_rt_own_clone(root), root + 2);
    assert_traps("make_unique(dangling future handle)", sal_rt_own_make_unique(root + 2));
    assert_eq!(sal_rt_live_allocations(), 2, "nothing copied");
    assert_eq!(sal_rt_own_drop(root) + sal_rt_own_drop(root + 2), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
    let (top, c) = (sal_rt_own_new(2), sal_rt_own_new(1));
    assert_eq!(sal_rt_own_mark_child(top, 0) + sal_rt_own_mark_child(top, 1), 2);
    assert_eq!(sal_rt_own_set_word(top, 0, c) + sal_rt_own_set_word(top, 1, c), 2);
    let alias = sal_rt_own_clone(top);
    assert_eq!(sal_rt_own_make_unique(alias), alias);
    assert_eq!(sal_rt_live_allocations(), 3);
    assert_eq!(sal_rt_own_drop(alias) + sal_rt_own_drop(top), 2);
    assert_eq!(sal_rt_live_allocations(), 0, "every box freed exactly once");
    assert!(!trapped());
}

#[test]
fn own_child_slot_overwrite_frees_displaced_subtree_and_take_moves_out() {
    let _guard = common::lock_and_reset();
    let (root, mid, leaf) = (sal_rt_own_new(2), sal_rt_own_new(1), sal_rt_own_new(1));
    assert_eq!(sal_rt_own_mark_child(root, 0) + sal_rt_own_mark_child(mid, 0), 2);
    assert_eq!(sal_rt_own_set_word(mid, 0, leaf) + sal_rt_own_set_word(root, 0, mid), 2);
    assert_eq!(sal_rt_live_allocations(), 3);
    assert_traps("set_word(root, 0, root)", sal_rt_own_set_word(root, 0, root));
    assert_traps("re-parent displaced grandchild", sal_rt_own_set_word(root, 0, leaf));
    assert_eq!(sal_rt_own_get_word(root, 0), mid, "rejected writes do not mutate");
    assert_eq!(sal_rt_own_set_word(root, 0, mid), 1, "re-storing the same child is a no-op");
    assert_eq!(sal_rt_live_allocations(), 3);
    let fresh = sal_rt_own_new(1);
    assert_eq!(sal_rt_own_set_word(root, 0, fresh), 1);
    assert_eq!(sal_rt_live_allocations(), 2, "displaced mid -> leaf subtree freed");
    assert_traps("get_word(freed mid)", sal_rt_own_get_word(mid, 0));
    assert_traps("get_word(freed leaf)", sal_rt_own_get_word(leaf, 0));
    assert_eq!(sal_rt_own_take_child(root, 0), fresh);
    assert_eq!(sal_rt_own_get_word(root, 0), 0, "take nulls the slot");
    assert_eq!(sal_rt_own_take_child(root, 0), 0, "taking a null slot is not a trap");
    assert!(!trapped());
    for (handle, slot) in [(root, 1), (root, 2), (root, i64::MIN), (9999, 0)] {
        assert_traps("take_child(invalid)", sal_rt_own_take_child(handle, slot));
    }
    assert_eq!(sal_rt_own_drop(root), 1);
    assert_eq!(sal_rt_live_allocations(), 1, "moved-out child survives its former parent");
    assert_eq!(sal_rt_own_drop(fresh), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn shared_empty_queue_pop_traps_without_splitting() {
    let _guard = common::lock_and_reset();
    let q = sal_rt_queue_new();
    let alias = sal_rt_queue_clone(q);
    assert_traps("pop(shared empty)", sal_rt_queue_pop(alias));
    assert_traps("peek(shared empty)", sal_rt_queue_peek(q));
    assert_eq!((sal_rt_queue_rc(q), sal_rt_queue_rc(alias)), (2, 2));
    assert_eq!(sal_rt_live_allocations(), 1, "trap must not split the CoW buffer");
    assert_eq!(sal_rt_queue_drop(q) + sal_rt_queue_drop(alias), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
}
