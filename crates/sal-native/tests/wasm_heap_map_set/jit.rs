//! JIT <-> WASM parity of lowered `Map` / `Set` programs (`common::wasm_parity`).

use super::common::wasm_parity::JitWasmPair;

const MAP_SAL: &str = "\
function mFill(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let m: Map<Int, Int> = mapNew()\n  for i in 0..n\n    mapSet(m, (i * 7919) % 97 - 48, i)\n  end\n\
  var acc = mapLength(m)\n  for i in 0..mapLength(m)\n    acc = (acc * 31 + mapKeyAt(m, i) * 7 + mapValAt(m, i)) % 1000000007\n  end\n\
  mapDrop(m)\n  return acc\nend\n\
function mGet(n: Int, k: Int) returns Int\n  effects [alloc]\ndo\n\
  let m: Map<Int, Int> = mapNew()\n  for i in 0..n\n    mapSet(m, i * 2, i * 10 + 1)\n  end\n  return mapGet(m, k)\nend\n\
function mHas(n: Int, k: Int) returns Int\n  effects [alloc]\ndo\n\
  let m: Map<Int, Int> = mapNew()\n  for i in 0..n\n    mapSet(m, i * 2, i)\n  end\n  var r = 0\n\
  if mapHas(m, k)\n    r = 1\n  end\n  return r\nend\n\
function mRemove(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let m: Map<Int, Int> = mapNew()\n  for i in 0..n\n    mapSet(m, i, i * 3)\n  end\n  var removed = 0\n\
  for i in 0..n + 2\n    if i % 3 != 1\n      if mapRemove(m, i)\n        removed = removed + 1\n      end\n    end\n  end\n\
  var acc = removed * 1000 + mapLength(m)\n  for i in 0..mapLength(m)\n    acc = (acc * 31 + mapKeyAt(m, i) + mapValAt(m, i) * 3) % 1000000007\n  end\n\
  return acc\nend\n\
function mKeyAt(n: Int, i: Int) returns Int\n  effects [alloc]\ndo\n\
  let m: Map<Int, Int> = mapNew()\n  for j in 0..n\n    mapSet(m, 100 - j, j)\n  end\n  return mapKeyAt(m, i) * 1000 + mapValAt(m, i)\nend\n\
function mCow(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let m: Map<Int, Int> = mapNew()\n  mapSet(m, 1, a)\n  mapSet(m, 2, a + 1)\n  let c = mapClone(m)\n\
  let rc2 = mapRefCount(m) * 10 + mapRefCount(c)\n  mapSet(c, 1, a + 50)\n  mapSet(c, 3, 7)\n\
  let rc1 = mapRefCount(m) * 10 + mapRefCount(c)\n  let lens = mapLength(m) * 10 + mapLength(c)\n\
  return rc2 * 100000000 + rc1 * 1000000 + lens * 10000 + mapGet(m, 1) * 100 + mapGet(c, 1)\nend\n";

const SET_SAL: &str = "\
function sFill(n: Int) returns Int\n  effects [alloc]\ndo\n\
  let s: Set<Int> = setNew()\n  var fresh = 0\n  for i in 0..n\n    fresh = fresh + setInsert(s, (i * 13) % 17 - 5)\n  end\n\
  if setRemove(s, 0)\n    fresh = fresh + 100\n  end\n\
  var acc = fresh * 1000 + setLength(s)\n  for i in 0..setLength(s)\n    acc = (acc * 31 + setGetAt(s, i)) % 1000000007\n  end\n\
  if setContains(s, 3)\n    acc = acc + 1\n  end\n  setDrop(s)\n  return acc\nend\n\
function sGetAt(n: Int, i: Int) returns Int\n  effects [alloc]\ndo\n\
  let s: Set<Int> = setNew()\n  for j in 0..n\n    setInsert(s, j * j)\n  end\n  return setGetAt(s, i)\nend\n\
function sCow(a: Int) returns Int\n  effects [alloc]\ndo\n\
  let s: Set<Int> = setNew()\n  setInsert(s, a)\n  let c = setClone(s)\n  let rc2 = setRefCount(s) * 10 + setRefCount(c)\n\
  setInsert(c, a + 1)\n  let rc1 = setRefCount(s) * 10 + setRefCount(c)\n\
  return rc2 * 10000 + rc1 * 100 + setLength(s) * 10 + setLength(c)\nend\n";

/// Lowered `Map` builtins run on the WASM heap exactly like the JIT (values and traps).
#[test]
fn map_programs_match_jit() {
    let pair = JitWasmPair::new(MAP_SAL);
    for n in [0, 1, 2, 5, 40, 97, 300] {
        pair.assert_i64_eq("mFill", &[n]);
        pair.assert_i64_eq("mRemove", &[n]);
    }
    assert_eq!(pair.assert_i64_eq("mGet", &[10, 6]), 31);
    pair.assert_trap("mGet", &[10, 7]);
    pair.assert_trap("mGet", &[0, 0]);
    assert_eq!(pair.assert_i64_eq("mHas", &[10, 18]), 1);
    assert_eq!(pair.assert_i64_eq("mHas", &[10, 20]), 0);
    for i in [0, 3, 9] {
        pair.assert_i64_eq("mKeyAt", &[10, i]);
    }
    pair.assert_trap("mKeyAt", &[10, 10]);
    pair.assert_trap("mKeyAt", &[10, -1]);
    pair.assert_i64_eq("mCow", &[5]);
}

/// Lowered `Set` builtins run on the WASM heap exactly like the JIT (values and traps).
#[test]
fn set_programs_match_jit() {
    let pair = JitWasmPair::new(SET_SAL);
    for n in [0, 1, 4, 17, 40] {
        pair.assert_i64_eq("sFill", &[n]);
    }
    assert_eq!(pair.assert_i64_eq("sGetAt", &[5, 3]), 9);
    pair.assert_trap("sGetAt", &[5, 5]);
    pair.assert_trap("sGetAt", &[0, 0]);
    pair.assert_i64_eq("sCow", &[4]);
}
