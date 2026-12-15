mod common;

use sal_native::runtime::{
    sal_rt_list_clone, sal_rt_list_drop, sal_rt_list_get, sal_rt_list_len, sal_rt_list_new,
    sal_rt_list_push, sal_rt_list_rc, sal_rt_list_set, sal_rt_live_allocations, sal_rt_map_clone,
    sal_rt_map_drop, sal_rt_map_get, sal_rt_map_has, sal_rt_map_len, sal_rt_map_new,
    sal_rt_map_rc, sal_rt_map_set, sal_rt_pool_alloc, sal_rt_pool_capacity, sal_rt_pool_free,
    sal_rt_pool_get, sal_rt_pool_is_live, sal_rt_pool_len, sal_rt_pool_new,
    sal_rt_pool_new_bounded, sal_rt_pool_set, sal_rt_take_arith_error,
};
use sal_native::{compile_module_native, compile_module_object};
use sal_core::{check_module, parse_module};

#[test]
fn runtime_pool_bounded_oom_and_aba_safety() {
    let _guard = common::lock_and_reset();

    assert_eq!(sal_rt_pool_new_bounded(-1), 0);
    assert_ne!(sal_rt_take_arith_error(), 0, "a negative capacity traps");
    assert_eq!(sal_rt_pool_capacity(0), 0);
    assert_eq!(sal_rt_pool_alloc(0, 1), -1);

    let empty = sal_rt_pool_new_bounded(0);
    assert!(empty >= 1);
    assert_eq!(sal_rt_pool_capacity(empty), 0);
    assert_eq!(sal_rt_pool_len(empty), 0);
    assert_eq!(sal_rt_pool_alloc(empty, 42), -1);
    assert_eq!(sal_rt_pool_len(empty), 0);

    let default_pool = sal_rt_pool_new();
    assert_eq!(sal_rt_pool_capacity(default_pool), 65_536);

    let pool = sal_rt_pool_new_bounded(2);
    assert_eq!(sal_rt_pool_capacity(pool), 2);
    assert_eq!(sal_rt_pool_len(pool), 0);

    let id0 = sal_rt_pool_alloc(pool, 100);
    let id1 = sal_rt_pool_alloc(pool, 200);
    assert!(id0 >= 0 && id1 >= 0 && id0 != id1);
    assert_eq!(sal_rt_pool_len(pool), 2);
    assert_eq!(sal_rt_pool_is_live(pool, id0), 1);
    assert_eq!(sal_rt_pool_is_live(pool, id1), 1);

    // 3rd allocation fails atomically with OutOfMemory (-1), leaving existing slots untouched.
    assert_eq!(sal_rt_pool_alloc(pool, 300), -1);
    assert_eq!(sal_rt_pool_len(pool), 2);
    assert_eq!(sal_rt_pool_get(pool, id0), 100);
    assert_eq!(sal_rt_pool_get(pool, id1), 200);

    // Free slot 0: stale operations and double-free must fail cleanly.
    assert_eq!(sal_rt_pool_free(pool, id0), 1);
    assert_eq!(sal_rt_pool_len(pool), 1);
    assert_eq!(sal_rt_pool_is_live(pool, id0), 0);
    assert_eq!(sal_rt_pool_get(pool, id0), 0);
    assert_eq!(sal_rt_pool_set(pool, id0, 999), 0);
    assert_eq!(sal_rt_pool_free(pool, id0), 0);
    assert_eq!(sal_rt_pool_is_live(pool, id1), 1);
    assert_eq!(sal_rt_pool_get(pool, id1), 200);

    // Reallocate recycled slot 0: same slot index (low 24 bits), strictly new generation.
    let new_id = sal_rt_pool_alloc(pool, 777);
    assert_ne!(new_id, id0);
    assert_eq!(new_id & 0xFF_FFFF, id0 & 0xFF_FFFF);
    assert_eq!(sal_rt_pool_len(pool), 2);
    assert_eq!(sal_rt_pool_is_live(pool, new_id), 1);
    assert_eq!(sal_rt_pool_get(pool, new_id), 777);
    assert_eq!(sal_rt_pool_set(pool, new_id, 888), 1);
    assert_eq!(sal_rt_pool_get(pool, new_id), 888);

    // ABA immunity: stale id0 still fails even though slot 0 is occupied again.
    assert_eq!(sal_rt_pool_is_live(pool, id0), 0);
    assert_eq!(sal_rt_pool_get(pool, id0), 0);
    assert_eq!(sal_rt_pool_set(pool, id0, 555), 0);
    assert_eq!(sal_rt_pool_free(pool, id0), 0);
    assert_eq!(sal_rt_pool_get(pool, new_id), 888);

    // Second recycle advances generation to 2; both prior IDs stay rejected.
    assert_eq!(sal_rt_pool_free(pool, new_id), 1);
    let gen2_id = sal_rt_pool_alloc(pool, 1234);
    assert!(gen2_id != new_id && gen2_id != id0 && gen2_id & 0xFF_FFFF == id0 & 0xFF_FFFF);
    assert_eq!(sal_rt_pool_is_live(pool, id0), 0);
    assert_eq!(sal_rt_pool_is_live(pool, new_id), 0);
    assert_eq!(sal_rt_pool_is_live(pool, gen2_id), 1);
    assert_eq!(sal_rt_pool_get(pool, gen2_id), 1234);
}

#[test]
fn runtime_list_cow_value_semantics_and_zero_leaks() {
    let _guard = common::lock_and_reset();
    assert_eq!(sal_rt_live_allocations(), 0);

    let a = sal_rt_list_new();
    assert_eq!(sal_rt_list_rc(a), 1);
    assert_eq!(sal_rt_live_allocations(), 1);

    // rc == 1 mutates in-place without allocating a new buffer.
    assert_eq!(sal_rt_list_push(a, 10), 1);
    assert_eq!(sal_rt_list_push(a, 20), 2);
    assert_eq!(sal_rt_list_set(a, 0, 15), 1);
    assert_eq!(sal_rt_list_rc(a), 1);
    assert_eq!(sal_rt_live_allocations(), 1);

    // O(1) zero-copy clone bumps rc to 2 without allocating a second buffer.
    let b = sal_rt_list_clone(a);
    assert!(b >= 1 && b != a);
    assert_eq!(sal_rt_list_rc(a), 2);
    assert_eq!(sal_rt_list_rc(b), 2);
    assert_eq!(sal_rt_live_allocations(), 1);

    // Out-of-bounds write fails atomically without splitting the shared buffer.
    assert_eq!(sal_rt_list_set(b, 99, 500), 0);
    assert_eq!(sal_rt_list_rc(a), 2);
    assert_eq!(sal_rt_list_rc(b), 2);
    assert_eq!(sal_rt_live_allocations(), 1);

    // Mutating shared handle b triggers CoW isolation: both drop to rc == 1, a untouched.
    assert_eq!(sal_rt_list_set(b, 0, 99), 1);
    assert_eq!(sal_rt_list_rc(a), 1);
    assert_eq!(sal_rt_list_rc(b), 1);
    assert_eq!(sal_rt_live_allocations(), 2);
    assert_eq!(sal_rt_list_get(a, 0), 15);
    assert_eq!(sal_rt_list_get(b, 0), 99);

    // Pushing onto a cloned handle also isolates without mutating original.
    let c = sal_rt_list_clone(a);
    assert_eq!(sal_rt_list_rc(a), 2);
    assert_eq!(sal_rt_list_rc(c), 2);
    assert_eq!(sal_rt_list_push(c, 30), 3);
    assert_eq!(sal_rt_list_len(a), 2);
    assert_eq!(sal_rt_list_len(c), 3);
    assert_eq!(sal_rt_list_rc(a), 1);
    assert_eq!(sal_rt_list_rc(c), 1);
    assert_eq!(sal_rt_live_allocations(), 3);

    // Dropping a clone restores rc == 1 so subsequent mutation stays in-place.
    let d = sal_rt_list_clone(a);
    assert_eq!(sal_rt_list_rc(a), 2);
    assert_eq!(sal_rt_list_drop(d), 1);
    assert_eq!(sal_rt_list_drop(d), 0);
    assert_eq!(sal_rt_list_clone(d), 0);
    assert_eq!(sal_rt_list_rc(a), 1);
    assert_eq!(sal_rt_list_push(a, 40), 3);
    assert_eq!(sal_rt_live_allocations(), 3);

    // Dropping all remaining handles frees every backing buffer (zero leaks).
    assert_eq!(sal_rt_list_drop(a), 1);
    assert_eq!(sal_rt_list_drop(b), 1);
    assert_eq!(sal_rt_list_drop(c), 1);
    assert_eq!(sal_rt_list_rc(a), 0);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn runtime_map_cow_value_semantics_and_zero_leaks() {
    let _guard = common::lock_and_reset();
    assert_eq!(sal_rt_live_allocations(), 0);

    let m1 = sal_rt_map_new();
    assert_eq!(sal_rt_map_rc(m1), 1);
    assert_eq!(sal_rt_live_allocations(), 1);

    // rc == 1 mutates in-place.
    assert_eq!(sal_rt_map_set(m1, 1, 100), 1);
    assert_eq!(sal_rt_map_set(m1, 2, 200), 1);
    assert_eq!(sal_rt_map_rc(m1), 1);
    assert_eq!(sal_rt_live_allocations(), 1);

    // O(1) zero-copy clone shares the buffer (rc == 2).
    let m2 = sal_rt_map_clone(m1);
    assert!(m2 >= 1 && m2 != m1);
    assert_eq!(sal_rt_map_rc(m1), 2);
    assert_eq!(sal_rt_map_rc(m2), 2);
    assert_eq!(sal_rt_live_allocations(), 1);

    // Mutation on m2 splits CoW buffer; m1 stays isolated.
    assert_eq!(sal_rt_map_set(m2, 1, 999), 1);
    assert_eq!(sal_rt_map_rc(m1), 1);
    assert_eq!(sal_rt_map_rc(m2), 1);
    assert_eq!(sal_rt_live_allocations(), 2);
    assert_eq!(sal_rt_map_get(m1, 1), 100);
    assert_eq!(sal_rt_map_get(m2, 1), 999);
    assert_eq!(sal_rt_map_get(m2, 2), 200);

    // Subsequent mutation on m2 (now rc == 1) happens in-place.
    assert_eq!(sal_rt_map_set(m2, 3, 300), 1);
    assert_eq!(sal_rt_live_allocations(), 2);
    assert_eq!(sal_rt_map_has(m1, 3), 0);
    assert_eq!(sal_rt_map_has(m2, 3), 1);
    assert_eq!(sal_rt_map_len(m1), 2);
    assert_eq!(sal_rt_map_len(m2), 3);

    // Dropping both maps frees all buffers; double drop returns 0.
    assert_eq!(sal_rt_map_drop(m1), 1);
    assert_eq!(sal_rt_map_drop(m1), 0);
    assert_eq!(sal_rt_map_clone(m1), 0);
    assert_eq!(sal_rt_map_drop(m2), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn jit_executes_generational_pool_aba_and_oom() {
    let _guard = common::lock_and_reset();
    let src = r#"
function poolZeroCap() returns Int
  effects [alloc]
do
  let p = poolNewBounded(0)
  let id = poolAlloc(p, 7)
  if id == -1 and poolLength(p) == 0 and poolCapacity(p) == 0
    return 1
  end
  return 0
end

function poolAbaAndOom() returns Int
  effects [alloc]
do
  let p = poolNewBounded(2)
  let id0 = poolAlloc(p, 100)
  let id1 = poolAlloc(p, 200)
  let oom = poolAlloc(p, 300)
  if oom != -1 or poolLength(p) != 2 or poolGet(p, id0) != 100 or poolGet(p, id1) != 200
    return -1
  end
  let freed = poolFree(p, id0)
  let doubleFree = poolFree(p, id0)
  let staleLive = poolIsLive(p, id0)
  let staleSet = poolSet(p, id0, 999)
  if not freed or doubleFree or staleLive or staleSet
    return -2
  end
  let newId = poolAlloc(p, 777)
  if newId == id0 or not poolIsLive(p, newId) or poolGet(p, newId) != 777
    return -3
  end
  if poolIsLive(p, id0) or poolSet(p, id0, 555)
    return -4
  end
  return poolGet(p, newId) + poolGet(p, id1) + poolCapacity(p)
end

function poolStaleGetTraps() returns Int
  effects [alloc]
do
  let p = poolNewBounded(2)
  let id0 = poolAlloc(p, 100)
  let _ = poolFree(p, id0)
  return poolGet(p, id0)
end

function poolAbaGetTraps() returns Int
  effects [alloc]
do
  let p = poolNewBounded(2)
  let id0 = poolAlloc(p, 100)
  let _ = poolFree(p, id0)
  let _ = poolAlloc(p, 777)
  return poolGet(p, id0)
end
"#;
    let module = common::check_sal(src);
    let compiled = compile_module_native(&module).expect("compile pool JIT module");

    assert_eq!(compiled.call_i64("poolZeroCap", &[]).unwrap(), 1);
    assert_eq!(compiled.call_i64("poolAbaAndOom", &[]).unwrap(), 777 + 200 + 2);
    assert!(matches!(
        compiled.call_i64("poolStaleGetTraps", &[]),
        Err(sal_native::JitError::RuntimeTrap { .. })
    ));
    assert!(matches!(
        compiled.call_i64("poolAbaGetTraps", &[]),
        Err(sal_native::JitError::RuntimeTrap { .. })
    ));
}

#[test]
fn jit_executes_cow_list_map_and_zero_leaks() {
    let _guard = common::lock_and_reset();
    let src = r#"
extern function sal_rt_live_allocations() returns Int

function listCowDemo() returns Int
  effects [alloc]
do
  let a = listNew()
  listPush(a, 10)
  listPush(a, 20)
  let allocAfterPush = sal_rt_live_allocations()
  let rc1 = listRefCount(a)
  let b = listClone(a)
  let allocAfterClone = sal_rt_live_allocations()
  let rc2a = listRefCount(a)
  let rc2b = listRefCount(b)
  listSet(b, 0, 99)
  let rcAfterA = listRefCount(a)
  let rcAfterB = listRefCount(b)
  let valA = listGet(a, 0)
  let valB = listGet(b, 0)
  let d1 = listDrop(a)
  let d2 = listDrop(b)
  let finalAlloc = sal_rt_live_allocations()
  if allocAfterPush == 1 and rc1 == 1 and allocAfterClone == 1 and rc2a == 2 and rc2b == 2 and rcAfterA == 1 and rcAfterB == 1 and d1 and d2 and finalAlloc == 0
    return valA * 1000 + valB
  end
  return -1
end

function mapCowDemo() returns Int
  effects [alloc]
do
  let m1 = mapNew()
  mapSet(m1, 5, 50)
  let rc1 = mapRefCount(m1)
  let m2 = mapClone(m1)
  let allocShared = sal_rt_live_allocations()
  let rcShared = mapRefCount(m1) + mapRefCount(m2)
  mapSet(m2, 5, 88)
  let rcSplit = mapRefCount(m1) + mapRefCount(m2)
  let v1 = mapGet(m1, 5)
  let v2 = mapGet(m2, 5)
  let d1 = mapDrop(m1)
  let d2 = mapDrop(m2)
  let finalAlloc = sal_rt_live_allocations()
  if rc1 == 1 and allocShared == 1 and rcShared == 4 and rcSplit == 2 and d1 and d2 and finalAlloc == 0
    return v1 * 1000 + v2
  end
  return -1
end
"#;
    let module = common::check_sal(src);
    let compiled = compile_module_native(&module).expect("compile CoW JIT module");

    assert_eq!(compiled.call_i64("listCowDemo", &[]).unwrap(), 10_099);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert_eq!(compiled.call_i64("mapCowDemo", &[]).unwrap(), 50_088);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn checker_effects_and_aot_object_support_pool_and_cow_builtins() {
    let pure_src = r#"
function pureInspect(p: Pool<Int>, id: Id<Int>, xs: List<Int>, m: Map<Int, Int>) returns Int
do
  let c = poolCapacity(p)
  let live = poolIsLive(p, id)
  let lrc = listRefCount(xs)
  let mrc = mapRefCount(m)
  if live
    return c + lrc + mrc
  end
  return 0
end

function cowLifecycle(xs: List<Int>, m: Map<Int, Int>) returns Int
  effects [alloc]
do
  let xs2 = listClone(xs)
  let lrc = listRefCount(xs2)
  let ld = listDrop(xs2)
  let m2 = mapClone(m)
  let mrc = mapRefCount(m2)
  let md = mapDrop(m2)
  if ld and md
    return lrc + mrc
  end
  return 0
end
"#;
    let pure_mod = common::check_sal(pure_src);
    let obj = compile_module_object(&pure_mod).expect("AOT compile Pool/CoW builtins");
    assert!(obj.object_bytes.len() >= 16);
    assert!(obj.exports.contains(&"pureInspect".to_string()));
    assert!(obj.exports.contains(&"cowLifecycle".to_string()));

    let bad_bounded = "function badPool() returns Int do\n  return poolNewBounded(4)\nend\n";
    let err1 = check_module(&parse_module(bad_bounded).expect("parse")).expect_err("reject pure poolNewBounded");
    assert!(err1.diagnostics.iter().any(|d| d.message.contains("alloc")));

    let bad_free = "function badFree(p: Int, id: Int) returns Bool do\n  return poolFree(p, id)\nend\n";
    let err2 = check_module(&parse_module(bad_free).expect("parse")).expect_err("reject pure poolFree");
    assert!(err2.diagnostics.iter().any(|d| d.message.contains("alloc")));

    for bad_cow in [
        "function badListClone(xs: Int) returns Int do\n  return listClone(xs)\nend\n",
        "function badListDrop(xs: Int) returns Bool do\n  return listDrop(xs)\nend\n",
        "function badMapClone(m: Int) returns Int do\n  return mapClone(m)\nend\n",
        "function badMapDrop(m: Int) returns Bool do\n  return mapDrop(m)\nend\n",
    ] {
        let err = check_module(&parse_module(bad_cow).expect("parse"))
            .expect_err("reject mutating CoW lifecycle builtin in pure fn");
        assert!(err.diagnostics.iter().any(|d| d.message.contains("alloc")));
    }
}
