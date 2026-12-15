//! SAL 1.1.4 direct-ownership runtime (`SAL_1_1_4_OWNERSHIP.md` §3): every `_unique` /
//! `_drop_direct` export behaves like its copy-on-write twin on an `Exclusive` (`rc == 1`) handle, reusing
//! the same handle and buffer with zero leaks, and fails closed (sticky trap + `0`, nothing
//! mutated or freed) on aliased (`rc > 1`), stale, null and wrong-kind handles.
//!
//! Runtime state is per-thread, so each test (its own harness thread) resets only its own state.

use sal_native::runtime::{
    reset_runtime_state, runtime_symbols, sal_rt_list_clone, sal_rt_list_drop, sal_rt_list_drop_direct,
    sal_rt_list_get, sal_rt_list_len, sal_rt_list_new, sal_rt_list_push, sal_rt_list_push_unique,
    sal_rt_list_rc, sal_rt_list_set_unique, sal_rt_live_allocations, sal_rt_map_clone, sal_rt_map_drop,
    sal_rt_map_drop_direct, sal_rt_map_get, sal_rt_map_has, sal_rt_map_key_at, sal_rt_map_len,
    sal_rt_map_new, sal_rt_map_rc, sal_rt_map_remove_unique, sal_rt_map_set, sal_rt_map_set_unique,
    sal_rt_queue_clone, sal_rt_queue_drop, sal_rt_queue_drop_direct, sal_rt_queue_len, sal_rt_queue_new,
    sal_rt_queue_peek, sal_rt_queue_pop_unique, sal_rt_queue_push, sal_rt_queue_push_unique,
    sal_rt_queue_rc, sal_rt_set_clone, sal_rt_set_contains, sal_rt_set_drop, sal_rt_set_drop_direct,
    sal_rt_set_get_at, sal_rt_set_insert, sal_rt_set_insert_unique, sal_rt_set_len, sal_rt_set_new,
    sal_rt_set_rc, sal_rt_set_remove_unique, sal_rt_take_arith_error,
};
use std::collections::BTreeSet;

const DIRECT_SYMBOLS: [&str; 12] = [
    "sal_rt_list_push_unique", "sal_rt_list_set_unique", "sal_rt_map_set_unique",
    "sal_rt_map_remove_unique", "sal_rt_set_insert_unique", "sal_rt_set_remove_unique",
    "sal_rt_queue_push_unique", "sal_rt_queue_pop_unique", "sal_rt_list_drop_direct",
    "sal_rt_map_drop_direct", "sal_rt_set_drop_direct", "sal_rt_queue_drop_direct",
];

/// A runtime entry point applied to one handle (extra arguments fixed by the closure).
type HandleOp = fn(i64) -> i64;

fn fresh() {
    reset_runtime_state();
    assert_eq!(sal_rt_live_allocations(), 0);
}

/// Assert the sticky trap is set (and clear it), i.e. the last call failed closed.
fn assert_trapped(what: &str) {
    assert_eq!(sal_rt_take_arith_error(), 1, "{what} must trap");
}

fn assert_clean(what: &str) {
    assert_eq!(sal_rt_take_arith_error(), 0, "{what} must not trap");
}

#[test]
fn direct_symbols_are_registered_once_with_live_pointers() {
    let symbols = runtime_symbols();
    let names: BTreeSet<&str> = symbols.iter().map(|(name, _)| *name).collect();
    assert_eq!(names.len(), symbols.len(), "runtime symbol names must be unique");
    for name in DIRECT_SYMBOLS {
        let hits: Vec<_> = symbols.iter().filter(|(n, _)| *n == name).collect();
        assert_eq!(hits.len(), 1, "{name} registered exactly once");
        assert!(hits.iter().all(|(_, ptr)| !ptr.is_null()), "{name} has a null pointer");
    }
}

#[test]
fn list_unique_ops_reuse_the_same_handle_in_place() {
    fresh();
    let h = sal_rt_list_new();
    for i in 0..1000 {
        assert_eq!(sal_rt_list_push_unique(h, i * 3), i + 1);
    }
    assert_eq!((sal_rt_list_len(h), sal_rt_list_rc(h), sal_rt_live_allocations()), (1000, 1, 1));
    assert_eq!(sal_rt_list_set_unique(h, 999, -5), 1);
    assert_eq!((sal_rt_list_get(h, 999), sal_rt_list_get(h, 10)), (-5, 30));
    assert_eq!(sal_rt_list_set_unique(h, 1000, 1), 0, "out of bounds is 0, like listSet");
    assert_eq!(sal_rt_list_set_unique(h, -1, 1), 0);
    assert_clean("in-place list ops");
    assert_eq!(sal_rt_list_drop_direct(h), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("list direct drop");
}

#[test]
fn map_unique_ops_match_the_cow_twin_on_exclusive_handles() {
    fresh();
    let h = sal_rt_map_new();
    for k in [5, 1, 9] {
        assert_eq!(sal_rt_map_set_unique(h, k, k * 10), 1);
    }
    assert_eq!(sal_rt_map_set_unique(h, 1, 11), 1, "overwrite keeps position");
    assert_eq!((sal_rt_map_len(h), sal_rt_map_get(h, 1), sal_rt_map_key_at(h, 1)), (3, 11, 1));
    assert_eq!(sal_rt_map_remove_unique(h, 5), 1);
    assert_eq!(sal_rt_map_remove_unique(h, 5), 0, "absent key is 0");
    assert_eq!((sal_rt_map_len(h), sal_rt_map_key_at(h, 0), sal_rt_map_has(h, 5)), (2, 1, 0));
    assert_eq!((sal_rt_map_rc(h), sal_rt_live_allocations()), (1, 1));
    assert_clean("in-place map ops");
    assert_eq!(sal_rt_map_drop_direct(h), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("map direct drop");
}

#[test]
fn set_unique_ops_match_the_cow_twin_on_exclusive_handles() {
    fresh();
    let h = sal_rt_set_new();
    assert_eq!((sal_rt_set_insert_unique(h, 4), sal_rt_set_insert_unique(h, 2)), (1, 1));
    assert_eq!(sal_rt_set_insert_unique(h, 4), 0, "present value is 0");
    assert_eq!(sal_rt_set_remove_unique(h, 4), 1);
    assert_eq!(sal_rt_set_remove_unique(h, 4), 0, "absent value is 0");
    assert_eq!((sal_rt_set_len(h), sal_rt_set_get_at(h, 0), sal_rt_set_contains(h, 2)), (1, 2, 1));
    assert_eq!((sal_rt_set_rc(h), sal_rt_live_allocations()), (1, 1));
    assert_clean("in-place set ops");
    assert_eq!(sal_rt_set_drop_direct(h), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("set direct drop");
}

#[test]
fn queue_unique_ops_are_fifo_and_pop_of_empty_traps() {
    fresh();
    let h = sal_rt_queue_new();
    for v in 1..=3 {
        assert_eq!(sal_rt_queue_push_unique(h, v * 7), v);
    }
    assert_eq!((sal_rt_queue_pop_unique(h), sal_rt_queue_pop_unique(h)), (7, 14));
    assert_eq!((sal_rt_queue_len(h), sal_rt_queue_peek(h), sal_rt_queue_rc(h)), (1, 21, 1));
    assert_eq!(sal_rt_queue_pop_unique(h), 21);
    assert_clean("in-place queue ops");
    assert_eq!(sal_rt_queue_pop_unique(h), 0);
    assert_trapped("pop of an empty exclusive queue");
    assert_eq!((sal_rt_queue_len(h), sal_rt_live_allocations()), (0, 1));
    assert_eq!(sal_rt_queue_drop_direct(h), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("queue direct drop");
}

#[test]
fn aliased_list_and_map_fail_closed_without_mutating_either_alias() {
    fresh();
    let list = sal_rt_list_new();
    assert_eq!(sal_rt_list_push(list, 1), 1);
    let list_alias = sal_rt_list_clone(list);
    let map = sal_rt_map_new();
    assert_eq!(sal_rt_map_set(map, 1, 10), 1);
    let map_alias = sal_rt_map_clone(map);
    assert_eq!(sal_rt_live_allocations(), 2, "aliases share one buffer each");
    let attempts: [(&str, HandleOp, i64); 6] = [
        ("list_push_unique", |h| sal_rt_list_push_unique(h, 2), list),
        ("list_set_unique", |h| sal_rt_list_set_unique(h, 0, 9), list_alias),
        ("list_drop_direct", |h| sal_rt_list_drop_direct(h), list),
        ("map_set_unique", |h| sal_rt_map_set_unique(h, 2, 20), map),
        ("map_remove_unique", |h| sal_rt_map_remove_unique(h, 1), map_alias),
        ("map_drop_direct", |h| sal_rt_map_drop_direct(h), map_alias),
    ];
    for (what, op, handle) in attempts {
        assert_eq!(op(handle), 0, "{what} on rc == 2");
        assert_trapped(what);
    }
    for h in [list, list_alias] {
        assert_eq!((sal_rt_list_rc(h), sal_rt_list_len(h), sal_rt_list_get(h, 0)), (2, 1, 1));
    }
    for h in [map, map_alias] {
        assert_eq!((sal_rt_map_rc(h), sal_rt_map_len(h), sal_rt_map_get(h, 1)), (2, 1, 10));
    }
    assert_eq!(sal_rt_live_allocations(), 2);
    for h in [list, list_alias] {
        assert_eq!(sal_rt_list_drop(h), 1);
    }
    for h in [map, map_alias] {
        assert_eq!(sal_rt_map_drop(h), 1);
    }
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("CoW drops of the aliases");
}

#[test]
fn aliased_set_and_queue_fail_closed_without_mutating_either_alias() {
    fresh();
    let set = sal_rt_set_new();
    assert_eq!(sal_rt_set_insert(set, 3), 1);
    let set_alias = sal_rt_set_clone(set);
    let queue = sal_rt_queue_new();
    assert_eq!(sal_rt_queue_push(queue, 5), 1);
    let queue_alias = sal_rt_queue_clone(queue);
    let attempts: [(&str, HandleOp, i64); 6] = [
        ("set_insert_unique", |h| sal_rt_set_insert_unique(h, 4), set),
        ("set_remove_unique", |h| sal_rt_set_remove_unique(h, 3), set_alias),
        ("set_drop_direct", |h| sal_rt_set_drop_direct(h), set),
        ("queue_push_unique", |h| sal_rt_queue_push_unique(h, 6), queue),
        ("queue_pop_unique", |h| sal_rt_queue_pop_unique(h), queue_alias),
        ("queue_drop_direct", |h| sal_rt_queue_drop_direct(h), queue_alias),
    ];
    for (what, op, handle) in attempts {
        assert_eq!(op(handle), 0, "{what} on rc == 2");
        assert_trapped(what);
    }
    for h in [set, set_alias] {
        assert_eq!((sal_rt_set_rc(h), sal_rt_set_len(h), sal_rt_set_contains(h, 3)), (2, 1, 1));
    }
    for h in [queue, queue_alias] {
        assert_eq!((sal_rt_queue_rc(h), sal_rt_queue_len(h), sal_rt_queue_peek(h)), (2, 1, 5));
    }
    for (set_h, queue_h) in [(set, queue), (set_alias, queue_alias)] {
        assert_eq!((sal_rt_set_drop(set_h), sal_rt_queue_drop(queue_h)), (1, 1));
    }
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("CoW drops of the aliases");
}

#[test]
fn stale_null_and_wrong_kind_handles_fail_closed() {
    fresh();
    let list = sal_rt_list_new();
    let map = sal_rt_map_new();
    assert_eq!(sal_rt_list_drop_direct(list), 1);
    let ops: [(&str, HandleOp); 12] = [
        ("list_push_unique", |h| sal_rt_list_push_unique(h, 1)),
        ("list_set_unique", |h| sal_rt_list_set_unique(h, 0, 1)),
        ("map_set_unique", |h| sal_rt_map_set_unique(h, 1, 1)),
        ("map_remove_unique", |h| sal_rt_map_remove_unique(h, 1)),
        ("set_insert_unique", |h| sal_rt_set_insert_unique(h, 1)),
        ("set_remove_unique", |h| sal_rt_set_remove_unique(h, 1)),
        ("queue_push_unique", |h| sal_rt_queue_push_unique(h, 1)),
        ("queue_pop_unique", |h| sal_rt_queue_pop_unique(h)),
        ("list_drop_direct", |h| sal_rt_list_drop_direct(h)),
        ("set_drop_direct", |h| sal_rt_set_drop_direct(h)),
        ("queue_drop_direct", |h| sal_rt_queue_drop_direct(h)),
        ("map_drop_direct", |h| sal_rt_map_drop_direct(h)),
    ];
    for (what, op) in ops {
        let bad = if what.starts_with("map") { [0, list, -3, i64::MAX] } else { [0, list, map, i64::MAX] };
        for handle in bad {
            assert_eq!(op(handle), 0, "{what}({handle})");
            assert_trapped(what);
        }
    }
    assert_eq!((sal_rt_map_len(map), sal_rt_map_rc(map), sal_rt_live_allocations()), (0, 1, 1));
    assert_eq!(sal_rt_map_drop_direct(map), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn cow_split_restores_exclusivity_and_direct_free_keeps_exact_counts() {
    fresh();
    let a = sal_rt_list_new();
    assert_eq!(sal_rt_list_push_unique(a, 1), 1);
    let b = sal_rt_list_clone(a);
    assert_eq!(sal_rt_list_push(a, 2), 2, "CoW split isolates `a`");
    assert_eq!((sal_rt_list_rc(a), sal_rt_list_rc(b), sal_rt_live_allocations()), (1, 1, 2));
    assert_eq!((sal_rt_list_push_unique(a, 3), sal_rt_list_push_unique(b, 4)), (3, 2));
    assert_eq!((sal_rt_list_get(a, 2), sal_rt_list_get(b, 1)), (3, 4));
    assert_eq!(sal_rt_list_drop_direct(a), 1);
    let c = sal_rt_list_new();
    assert!(c > b, "handle IDs stay monotonic while slab slots are reused");
    assert_eq!((sal_rt_list_len(c), sal_rt_live_allocations()), (0, 2));
    assert_eq!((sal_rt_list_drop_direct(b), sal_rt_list_drop_direct(c)), (1, 1));
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("split and direct frees");
}

#[test]
fn runtime_state_is_per_thread() {
    fresh();
    let mine = sal_rt_list_new();
    assert_eq!(sal_rt_list_push_unique(mine, 42), 1);
    let other = std::thread::spawn(move || {
        assert_eq!(sal_rt_live_allocations(), 0, "a new thread starts empty");
        assert_eq!(sal_rt_list_len(mine), 0, "foreign handles are invalid here");
        assert_ne!(sal_rt_take_arith_error(), 0, "and trap instead of aliasing");
        let theirs = sal_rt_list_new();
        assert_ne!(theirs, mine, "each thread tags its handle IDs (bits 40..)");
        assert_eq!(theirs & 0xFF_FFFF_FFFF, mine & 0xFF_FFFF_FFFF, "each thread's counter starts at 1");
        assert_eq!(sal_rt_list_push_unique(theirs, 7), 1);
        assert_eq!(sal_rt_list_push_unique(theirs, 8), 2);
        assert_eq!(sal_rt_list_drop_direct(theirs), 1);
        sal_rt_live_allocations()
    })
    .join();
    assert_eq!(other.ok(), Some(0));
    assert_eq!((sal_rt_list_len(mine), sal_rt_list_get(mine, 0)), (1, 42));
    assert_eq!(sal_rt_list_drop_direct(mine), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_clean("per-thread ops");
}
