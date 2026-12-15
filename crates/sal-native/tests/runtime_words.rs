//! `SAL-7` multi-word container runtime (`docs/design/SAL_1_1_4_CONTAINERS.md`): every
//! `sal_rt_*_words` op, the child-handle rules R1-R8, and the `sal_container_slots.qnt`
//! invariants (exact word counts, refcount conservation, no use-after-free, no leaked child).

mod common;

use sal_native::runtime::{
    runtime_symbols, sal_rt_list_clone, sal_rt_list_drop, sal_rt_list_get_words, sal_rt_list_len,
    sal_rt_list_new, sal_rt_list_new_words, sal_rt_list_push, sal_rt_list_push_words,
    sal_rt_list_rc, sal_rt_list_set_words, sal_rt_live_allocations, sal_rt_map_get_words,
    sal_rt_map_has_words, sal_rt_map_key_at_words, sal_rt_map_new, sal_rt_map_new_words,
    sal_rt_map_remove_words, sal_rt_map_rc, sal_rt_map_set_words, sal_rt_map_val_at_words,
    sal_rt_pool_alloc_words, sal_rt_pool_capacity_words, sal_rt_pool_free_words,
    sal_rt_pool_get_words, sal_rt_pool_is_live_words, sal_rt_pool_new_words,
    sal_rt_pool_set_words, sal_rt_queue_new_words, sal_rt_queue_peek_words,
    sal_rt_queue_pop_words, sal_rt_queue_push_words, sal_rt_set_contains_words,
    sal_rt_set_get_at_words, sal_rt_set_insert_words, sal_rt_set_new_words,
    sal_rt_set_remove_words, sal_rt_take_arith_error, sal_rt_words_clone, sal_rt_words_drop,
    sal_rt_words_len, sal_rt_words_rc,
};
use std::ptr::{null, null_mut};

const LIST_KIND: [u8; 2] = [0, 1];

fn kp(kinds: Option<&[u8]>) -> *const u8 {
    kinds.map_or(null(), <[u8]>::as_ptr)
}

fn trapped() -> bool {
    sal_rt_take_arith_error() != 0
}

fn push(h: i64, src: &[i64], kinds: Option<&[u8]>) -> i64 {
    unsafe { sal_rt_list_push_words(h, src.as_ptr(), kp(kinds)) }
}

fn set(h: i64, idx: i64, src: &[i64], kinds: Option<&[u8]>) -> i64 {
    unsafe { sal_rt_list_set_words(h, idx, src.as_ptr(), kp(kinds)) }
}

/// Run a read entrypoint into a `-7`-filled buffer of `w` words.
fn read(w: usize, f: impl FnOnce(*mut i64) -> i64) -> (i64, Vec<i64>) {
    let mut out = vec![-7; w];
    let ret = f(out.as_mut_ptr());
    (ret, out)
}

fn list_get(h: i64, idx: i64, w: usize) -> (i64, Vec<i64>) {
    read(w, |out| unsafe { sal_rt_list_get_words(h, idx, out) })
}

/// A single-word child list holding `val`.
fn child(val: i64) -> i64 {
    let c = sal_rt_list_new();
    assert_eq!(sal_rt_list_push(c, val), 1);
    c
}

#[test]
fn list_ops_exact_words_and_traps() {
    let _guard = common::lock_and_reset();
    let l = sal_rt_list_new_words(3);
    assert!(l > 0);
    assert_eq!(push(l, &[1, 2, 3], None), 1);
    assert_eq!(push(l, &[4, i64::MIN, -1], None), 2);
    assert_eq!(sal_rt_words_len(l), 2);
    assert_eq!(list_get(l, 1, 3), (1, vec![4, i64::MIN, -1]));
    assert_eq!(set(l, 0, &[7, 8, 9], None), 1);
    assert_eq!(list_get(l, 0, 3), (1, vec![7, 8, 9]));
    assert!(!trapped());
    // Out of bounds / negative / bad handle reads trap and leave `out` untouched.
    for (h, idx) in [(l, 2), (l, -1), (999, 0)] {
        assert_eq!(list_get(h, idx, 3), (0, vec![-7, -7, -7]));
        assert!(trapped());
    }
    // Out-of-bounds writes fail with `0` and no trap, like single-word `listSet` (P2-17).
    assert_eq!(set(l, 2, &[0, 0, 0], None), 0);
    assert!(!trapped());
    assert_eq!(unsafe { sal_rt_list_get_words(l, 0, null_mut()) }, 0);
    assert!(trapped());
    assert_eq!(unsafe { sal_rt_list_push_words(l, null(), null()) }, 0);
    assert!(trapped());
    assert_eq!(push(l, &[1, 2, 3], Some(&[0, 0, 9])), 0, "kind byte 9 is not a ChildKind");
    assert!(trapped());
    assert_eq!(sal_rt_words_len(l), 2, "failed writes change nothing");
    // Single-word ops see a words handle as invalid, and the reverse.
    assert_eq!(sal_rt_list_len(l), 0);
    let single = sal_rt_list_new();
    assert_eq!(push(single, &[1, 2, 3], None), 0);
    assert_eq!(sal_rt_words_len(single), 0);
    assert_eq!(sal_rt_words_clone(single), 0);
    // Constructor bounds.
    for bad in [0, -1, (1 << 20) + 1] {
        assert_eq!(sal_rt_list_new_words(bad), 0);
        assert_eq!(sal_rt_queue_new_words(bad), 0);
        assert_eq!(sal_rt_set_new_words(bad), 0);
        assert_eq!(sal_rt_map_new_words(bad, 1), 0);
        assert_eq!(sal_rt_pool_new_words(bad, -1), 0);
    }
    assert_eq!(sal_rt_pool_new_words(2, -2), 0);
    assert_eq!(sal_rt_words_drop(l), 1);
    assert_eq!(sal_rt_words_drop(l), 0);
    assert_eq!(sal_rt_list_drop(single), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn child_refcounts_r1_r2_r3_r8() {
    let _guard = common::lock_and_reset();
    let (c1, c2) = (child(10), child(20));
    let l = sal_rt_list_new_words(2);
    // R1: the slot retains its own alias; the caller keeps `c1`.
    assert_eq!(push(l, &[5, c1], Some(&LIST_KIND)), 1);
    assert_eq!(sal_rt_list_rc(c1), 2);
    let (_, stored) = list_get(l, 0, 2);
    assert_ne!(stored[1], c1, "stored word is the runtime's own alias");
    assert_eq!(sal_rt_list_rc(stored[1]), 2);
    // Null child words are plain.
    assert_eq!(push(l, &[6, 0], Some(&LIST_KIND)), 2);
    // R2 self-assignment: write back the borrowed alias.
    assert_eq!(set(l, 0, &stored, Some(&LIST_KIND)), 1);
    assert_eq!(sal_rt_list_rc(c1), 2);
    let (_, again) = list_get(l, 0, 2);
    assert_eq!(sal_rt_list_len(again[1]), 1, "child stays live");
    // R2 overwrite: retain c2, release the old c1 alias.
    assert_eq!(set(l, 0, &[5, c2], Some(&LIST_KIND)), 1);
    assert_eq!((sal_rt_list_rc(c1), sal_rt_list_rc(c2)), (1, 2));
    // A dangling child is rejected atomically (no retain leaks, no change).
    assert_eq!(push(l, &[7, 4242], Some(&LIST_KIND)), 0);
    assert!(trapped());
    assert_eq!(set(l, 1, &[c1, 4242], Some(&[1, 1])), 0);
    assert!(trapped());
    assert_eq!((sal_rt_list_rc(c1), sal_rt_words_len(l)), (1, 2));
    // R8: the final drop releases each child once.
    assert_eq!(sal_rt_words_drop(l), 1);
    assert_eq!(sal_rt_list_rc(c2), 1);
    assert_eq!(sal_rt_list_drop(c1) + sal_rt_list_drop(c2), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn cow_split_r6_r7_and_isolation() {
    let _guard = common::lock_and_reset();
    let c = child(1);
    let l = sal_rt_list_new_words(2);
    assert_eq!(push(l, &[1, c], Some(&LIST_KIND)), 1);
    // R6: clone is an O(1) alias; no child change.
    let alias = sal_rt_words_clone(l);
    assert_eq!((sal_rt_words_rc(l), sal_rt_words_rc(alias)), (2, 2));
    assert_eq!(sal_rt_list_rc(c), 2);
    let before = sal_rt_live_allocations();
    // R7: the first write through `alias` splits and retains the child once more.
    assert_eq!(push(alias, &[2, 0], None), 2);
    assert_eq!((sal_rt_words_rc(l), sal_rt_words_rc(alias)), (1, 1));
    assert_eq!(sal_rt_list_rc(c), 3);
    assert_eq!(sal_rt_live_allocations(), before + 1);
    assert_eq!((sal_rt_words_len(l), sal_rt_words_len(alias)), (1, 2));
    // Out-of-bounds writes on a shared buffer never split.
    let alias2 = sal_rt_words_clone(l);
    assert_eq!(set(alias2, 5, &[0, 0], None), 0);
    assert!(!trapped());
    assert_eq!(sal_rt_words_rc(l), 2);
    for h in [alias2, l, alias] {
        assert_eq!(sal_rt_words_drop(h), 1);
    }
    assert_eq!(sal_rt_list_rc(c), 1);
    assert_eq!(sal_rt_list_drop(c), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn queue_pop_moves_children_r4_and_peek_borrows_r5() {
    let _guard = common::lock_and_reset();
    let c = child(3);
    let q = sal_rt_queue_new_words(2);
    let push_q = |src: &[i64], kinds: Option<&[u8]>| unsafe { sal_rt_queue_push_words(q, src.as_ptr(), kp(kinds)) };
    assert_eq!(push_q(&[11, c], Some(&LIST_KIND)), 1);
    assert_eq!(push_q(&[22, 0], None), 2);
    assert_eq!(sal_rt_list_rc(c), 2);
    let (ok, front) = read(2, |out| unsafe { sal_rt_queue_peek_words(q, out) });
    assert_eq!((ok, front[0]), (1, 11));
    // A bad `out` traps without dequeuing.
    assert_eq!(unsafe { sal_rt_queue_pop_words(q, null_mut()) }, 0);
    assert!(trapped());
    assert_eq!(sal_rt_words_len(q), 2);
    // R4: pop hands the stored alias to the caller; no retain, no release.
    let (ok, popped) = read(2, |out| unsafe { sal_rt_queue_pop_words(q, out) });
    assert_eq!((ok, popped.clone()), (1, front));
    assert_eq!(sal_rt_list_rc(c), 2);
    assert_eq!(sal_rt_list_drop(popped[1]), 1);
    assert_eq!(sal_rt_list_rc(c), 1);
    // R4 through a CoW split: the private copy's alias moves out, the shared original keeps its own.
    assert_eq!(push_q(&[33, c], Some(&LIST_KIND)), 2);
    let alias = sal_rt_words_clone(q);
    let (_, plain) = read(2, |out| unsafe { sal_rt_queue_pop_words(alias, out) });
    assert_eq!(plain, vec![22, 0]);
    assert_eq!(sal_rt_list_rc(c), 3, "split retained the shared child");
    let (_, moved) = read(2, |out| unsafe { sal_rt_queue_pop_words(alias, out) });
    assert_eq!(moved[0], 33);
    assert_eq!(sal_rt_list_drop(moved[1]), 1);
    assert_eq!(read(2, |out| unsafe { sal_rt_queue_pop_words(alias, out) }), (0, vec![-7, -7]));
    assert!(trapped());
    assert_eq!(read(2, |out| unsafe { sal_rt_queue_peek_words(alias, out) }).0, 0);
    assert!(trapped());
    assert_eq!(sal_rt_words_drop(alias) + sal_rt_words_drop(q), 2);
    assert_eq!(sal_rt_list_rc(c), 1);
    assert_eq!(sal_rt_list_drop(c), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn map_words_keys_values_and_child_release() {
    let _guard = common::lock_and_reset();
    let m = sal_rt_map_new_words(2, 2);
    let child_map = sal_rt_map_new();
    let set_m = |k: [i64; 2], v: [i64; 2], kinds: Option<&[u8]>| unsafe {
        sal_rt_map_set_words(m, k.as_ptr(), v.as_ptr(), kp(kinds))
    };
    let get_m = |k: [i64; 2]| read(2, |out| unsafe { sal_rt_map_get_words(m, k.as_ptr(), out) });
    // Int128 keys: (lo, hi) words compare for equality.
    assert_eq!(set_m([1, 0], [10, child_map], Some(&[0, 2])), 1);
    assert_eq!(set_m([1, 1], [20, 0], None), 1);
    assert_eq!(set_m([-1, -1], [30, 0], None), 1);
    assert_eq!(sal_rt_map_rc(child_map), 2);
    assert_eq!(get_m([1, 1]), (1, vec![20, 0]));
    assert_eq!(get_m([2, 0]), (0, vec![-7, -7]));
    assert!(trapped());
    assert_eq!(unsafe { sal_rt_map_has_words(m, [1, 0].as_ptr()) }, 1);
    assert_eq!(unsafe { sal_rt_map_has_words(m, [0, 1].as_ptr()) }, 0);
    // Overwrite keeps the insertion position and releases the old value's child (R2).
    assert_eq!(set_m([1, 0], [11, 0], None), 1);
    assert_eq!(sal_rt_map_rc(child_map), 1);
    let key_at = |i| read(2, |out| unsafe { sal_rt_map_key_at_words(m, i, out) });
    let val_at = |i| read(2, |out| unsafe { sal_rt_map_val_at_words(m, i, out) });
    assert_eq!((key_at(0), val_at(0)), ((1, vec![1, 0]), (1, vec![11, 0])));
    assert_eq!(key_at(3).0 + val_at(-1).0, 0);
    assert!(trapped());
    // R3: remove releases the removed value's child; order of the rest is kept.
    assert_eq!(set_m([1, 1], [21, child_map], Some(&[0, 2])), 1);
    assert_eq!(sal_rt_map_rc(child_map), 2);
    assert_eq!(unsafe { sal_rt_map_remove_words(m, [1, 1].as_ptr()) }, 1);
    assert_eq!(unsafe { sal_rt_map_remove_words(m, [1, 1].as_ptr()) }, 0);
    assert_eq!(sal_rt_map_rc(child_map), 1);
    assert_eq!(key_at(1), (1, vec![-1, -1]));
    assert_eq!(sal_rt_words_len(m), 2);
    // A one-word key with a multi-word value.
    let narrow = sal_rt_map_new_words(1, 3);
    let v = [7, 8, 9];
    assert_eq!(unsafe { sal_rt_map_set_words(narrow, [-5].as_ptr(), v.as_ptr(), null()) }, 1);
    assert_eq!(read(3, |out| unsafe { sal_rt_map_get_words(narrow, [-5].as_ptr(), out) }), (1, v.to_vec()));
    assert_eq!(unsafe { sal_rt_map_set_words(narrow, null(), v.as_ptr(), null()) }, 0);
    assert!(trapped());
    assert_eq!(sal_rt_words_drop(m) + sal_rt_words_drop(narrow), 2);
    assert_eq!(sal_rt_live_allocations(), 1);
    assert_eq!(sal_rt_take_arith_error(), 0);
    assert_eq!(sal_native::runtime::sal_rt_map_drop(child_map), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn set_words_insert_contains_remove_get_at() {
    let _guard = common::lock_and_reset();
    let s = sal_rt_set_new_words(2);
    let ins = |e: [i64; 2]| unsafe { sal_rt_set_insert_words(s, e.as_ptr()) };
    let has = |e: [i64; 2]| unsafe { sal_rt_set_contains_words(s, e.as_ptr()) };
    let get_at = |i| read(2, |out| unsafe { sal_rt_set_get_at_words(s, i, out) });
    assert_eq!((ins([1, 2]), ins([3, 4]), ins([1, 2])), (1, 1, 0));
    assert_eq!((has([1, 2]), has([2, 1])), (1, 0));
    // Present values never split a shared buffer.
    let alias = sal_rt_words_clone(s);
    assert_eq!(ins([3, 4]), 0);
    assert_eq!(sal_rt_words_rc(s), 2);
    assert_eq!(unsafe { sal_rt_set_remove_words(s, [9, 9].as_ptr()) }, 0);
    assert_eq!(sal_rt_words_rc(s), 2);
    assert_eq!(unsafe { sal_rt_set_remove_words(s, [1, 2].as_ptr()) }, 1);
    assert_eq!((sal_rt_words_len(s), sal_rt_words_len(alias)), (1, 2));
    assert_eq!(get_at(0), (1, vec![3, 4]));
    assert_eq!(get_at(1), (0, vec![-7, -7]));
    assert!(trapped());
    assert_eq!(unsafe { sal_rt_set_insert_words(s, null()) }, 0);
    assert!(trapped());
    assert_eq!(unsafe { sal_rt_set_insert_words(424_242, [1, 1].as_ptr()) }, 0);
    assert_eq!(sal_rt_words_drop(s) + sal_rt_words_drop(alias), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn pool_words_generations_capacity_and_children() {
    let _guard = common::lock_and_reset();
    let p = sal_rt_pool_new_words(2, 2);
    assert_eq!(sal_rt_pool_capacity_words(p), 2);
    assert_eq!(sal_rt_pool_capacity_words(sal_rt_pool_new_words(1, -1)), 65_536);
    let c = child(9);
    let alloc = |src: [i64; 2], kinds: Option<&[u8]>| unsafe { sal_rt_pool_alloc_words(p, src.as_ptr(), kp(kinds)) };
    let get = |id| read(2, |out| unsafe { sal_rt_pool_get_words(p, id, out) });
    let a = alloc([1, c], Some(&LIST_KIND));
    let b = alloc([2, 0], None);
    assert_eq!((a & 0xFF_FFFF, b & 0xFF_FFFF), (0, 1));
    assert_eq!(alloc([3, 0], None), -1, "capacity reached");
    assert_eq!(sal_rt_list_rc(c), 2);
    assert_eq!((get(b), sal_rt_words_len(p), sal_rt_words_rc(p)), ((1, vec![2, 0]), 2, 1));
    assert_eq!(sal_rt_words_clone(p), 0, "pools are never aliased");
    // R2 overwrite releases the old child; stale / bad ids are `0` without a trap.
    assert_eq!(unsafe { sal_rt_pool_set_words(p, a, [1, 0].as_ptr(), null()) }, 1);
    assert_eq!(sal_rt_list_rc(c), 1);
    assert_eq!(unsafe { sal_rt_pool_set_words(p, a, [1, c].as_ptr(), LIST_KIND.as_ptr()) }, 1);
    assert_eq!(sal_rt_list_rc(c), 2);
    // R3 free releases; the id goes stale and the slot is recycled with a new generation.
    assert_eq!(sal_rt_pool_free_words(p, a), 1);
    assert_eq!(sal_rt_list_rc(c), 1);
    assert_eq!((sal_rt_pool_free_words(p, a), sal_rt_pool_is_live_words(p, a)), (0, 0));
    assert_eq!(unsafe { sal_rt_pool_set_words(p, a, [0, 0].as_ptr(), null()) }, 0);
    assert!(!trapped());
    assert_eq!(get(a), (0, vec![-7, -7]));
    assert!(trapped());
    assert_eq!(alloc([5, 4242], Some(&LIST_KIND)), -1, "dangling child");
    assert!(trapped());
    let a2 = alloc([4, c], Some(&LIST_KIND));
    assert_eq!((a2 & 0xFF_FFFF, a2 == a), (a & 0xFF_FFFF, false), "same index, next generation");
    assert_eq!(sal_rt_pool_is_live_words(p, a2), 1);
    // R8: dropping the pool releases every live child once.
    assert_eq!(sal_rt_list_rc(c), 2);
    assert_eq!(sal_rt_words_drop(p), 1);
    assert_eq!(sal_rt_list_rc(c), 1);
    assert_eq!(sal_rt_list_drop(c), 1);
    assert_eq!(sal_rt_live_allocations(), 1, "only the default-capacity pool is left");
}

#[test]
fn nested_words_children_release_once_without_recursion() {
    let _guard = common::lock_and_reset();
    let leaf = child(1);
    // A chain of words lists, each holding the previous one as a `List` child.
    let mut prev = sal_rt_list_new_words(2);
    assert_eq!(push(prev, &[0, leaf], Some(&LIST_KIND)), 1);
    for depth in 1..2_000 {
        let next = sal_rt_list_new_words(2);
        assert_eq!(push(next, &[depth, prev], Some(&LIST_KIND)), 1);
        assert_eq!(sal_rt_words_rc(prev), 2);
        assert_eq!(sal_rt_words_drop(prev), 1);
        prev = next;
    }
    assert_eq!(sal_rt_list_rc(leaf), 2);
    assert_eq!(sal_rt_live_allocations(), 2_001);
    assert_eq!(sal_rt_words_drop(prev), 1);
    assert_eq!(sal_rt_list_rc(leaf), 1);
    // A cloned single-word child kept elsewhere survives its container.
    let kept = sal_rt_list_clone(leaf);
    assert_eq!(sal_rt_list_drop(leaf) + sal_rt_list_drop(kept), 2);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn runtime_symbols_register_every_words_entrypoint() {
    let table: std::collections::BTreeMap<&str, *const u8> = runtime_symbols().into_iter().collect();
    let words: Vec<&str> = table.keys().copied().filter(|n| n.contains("words")).collect();
    let fams = ["list_new", "list_push", "list_get", "list_set", "map_new", "map_set", "map_get",
        "map_has", "map_remove", "map_key_at", "map_val_at", "set_new", "set_insert",
        "set_contains", "set_remove", "set_get_at", "queue_new", "queue_push", "queue_pop",
        "queue_peek", "pool_new", "pool_new_bounded", "pool_alloc", "pool_get", "pool_set", "pool_free",
        "pool_is_live", "pool_capacity"];
    let mut want: Vec<String> = fams.iter().map(|f| format!("sal_rt_{f}_words")).collect();
    want.extend(["clone", "drop", "rc", "len"].map(|v| format!("sal_rt_words_{v}")));
    want.sort();
    assert_eq!(words, want);
    assert_eq!(table.get("sal_rt_list_push_words").copied(), Some(sal_rt_list_push_words as *const u8));
    assert_eq!(table.get("sal_rt_words_drop").copied(), Some(sal_rt_words_drop as *const u8));
    for (name, ptr) in &table {
        assert!(!ptr.is_null(), "{name}");
    }
}
