//! SAL sources of the `stress_containers_rt` module, one const per bug family (each under the
//! 120-line symbol cap); the driver concatenates them in order.

pub const TYPES: &str = r"
-- Stress Wave 2A regression module (driven by stress_containers_rt.rs).
record Pt
  x: Int
  y: Int32
end

record Row
  fields: List<Int>
end

record H1
  xs: List<Int>
end

choice Slot
  HasList(xs: List<Int>)
  HasMap(m: Map<Int, Int>)
  Plain(x: Int64, y: Int64)
end

record W2
  a: UInt8
  b: Int64
end
";

pub const NESTED: &str = r"
-- P0-13: bare nested containers are retained by their parent and released with it.
function bareListAlias(n: Int) returns Int effects [alloc]
  let outer: List<List<Int>> = listNew()
  let inner: List<Int> = listNew()
  listPush(inner, 1)
  listPush(outer, inner)
  listPush(inner, 2)
  listPush(inner, 3)
  let got = listGet(outer, 0)
  let r = listLength(got) * 10 + listRefCount(inner)
  listDrop(got)
  listDrop(inner)
  listDrop(outer)
  return r
end

function mapValueAlias(n: Int) returns Int effects [alloc]
  let m: Map<Int, List<Int>> = mapNew()
  let inner: List<Int> = listNew()
  listPush(inner, 1)
  mapSet(m, 7, inner)
  listPush(inner, 2)
  let r = listLength(mapGet(m, 7))
  listDrop(inner)
  mapDrop(m)
  return r
end

function queueAlias(n: Int) returns Int effects [alloc]
  let q: Queue<List<Int>> = queueNew()
  let inner: List<Int> = listNew()
  listPush(inner, 1)
  queuePush(q, inner)
  listPush(inner, 2)
  let r = listLength(queuePeek(q))
  listDrop(inner)
  queueDrop(q)
  return r
end

function danglingAfterDrop(n: Int) returns Int effects [alloc]
  let outer: List<List<Int>> = listNew()
  let inner: List<Int> = listNew()
  listPush(inner, 42)
  listPush(outer, inner)
  listDrop(inner)
  let r = listGet(listGet(outer, 0), 0)
  listDrop(outer)
  return r
end

function bareRefCount(n: Int) returns Int effects [alloc]
  let m: Map<UInt64, List<Int>> = mapNew()
  let l: List<Int> = listNew()
  mapSet(m, 1, l)
  let rc = listRefCount(l)
  listDrop(l)
  mapDrop(m)
  return rc
end
";

pub const READS: &str = r"
-- P1-07: transient borrowed reads of handle-carrying slots leak no alias.
function fieldRead(n: Int) returns Int effects [alloc]
  let row: List<Int> = listNew()
  let table: List<Row> = listNew()
  listPush(table, Row(fields: row))
  for i in 0..n
    assert(listLength(listGet(table, 0).fields) == 0)
  end
  let rc = listRefCount(row)
  listDrop(table)
  listDrop(row)
  return rc
end

function matchRead(n: Int) returns Int effects [alloc]
  let rows: List<Option<List<Int>>> = listNew()
  let row: List<Int> = listNew()
  listPush(rows, Some(row))
  match listGet(rows, 0)
    case Some(r)
      assert(listLength(r) == 0)
    case None
      assert(false)
  end
  let rc = listRefCount(row)
  listDrop(rows)
  listDrop(row)
  return rc
end

function listSelfSet(n: Int) returns Int effects [alloc]
  let l: List<Int> = listNew()
  let xs: List<Slot> = listNew()
  listPush(xs, HasList(xs: l))
  for i in 0..n
    listSet(xs, 0, listGet(xs, 0))
  end
  let rc = listRefCount(l)
  listDrop(xs)
  listDrop(l)
  return rc
end

function mapSelfSet(n: Int) returns Int effects [alloc]
  let inner: Map<Int, Int> = mapNew()
  let m: Map<Int, Slot> = mapNew()
  mapSet(m, 7, HasMap(m: inner))
  for i in 0..n
    mapSet(m, 7, mapGet(m, 7))
  end
  let rc = mapRefCount(inner)
  mapDrop(m)
  mapDrop(inner)
  return rc
end

function crossPush(n: Int) returns Int effects [alloc]
  let l: List<Int> = listNew()
  let xs: List<Slot> = listNew()
  let ys: List<Slot> = listNew()
  listPush(xs, HasList(xs: l))
  listPush(ys, listGet(xs, 0))
  let rc = listRefCount(l)
  listDrop(xs)
  listDrop(ys)
  listDrop(l)
  return rc
end
";

pub const SLICES: &str = r"
-- P0-15: asSlice over a multi-word List; P1-21: a 4096-word slot still runs.
function subPt(s: Slice<Pt>) returns Int
  let v = subSlice(s, 1, 3)
  return sliceLength(v) * 1000 + sliceGet(v, 0).x * 10 + (sliceGet(v, 1).y as Int)
end

function sumOpt(s: Slice<Option<Int>>) returns Int
  var t = 0
  for i in 0..sliceLength(s)
    match sliceGet(s, i)
      case Some(v)
        t = t + v
      case None
        t = t + 100
    end
  end
  return t
end

function sumI128(s: Slice<Int128>) returns Int
  var t: Int128 = 0
  for i in 0..sliceLength(s)
    t = t + sliceGet(s, i)
  end
  return t as Int
end

function slicePt(n: Int) returns Int effects [alloc]
  let xs: List<Pt> = listNew()
  for i in 0..n
    listPush(xs, Pt(x: 2 * i + 1, y: (2 * i + 2) as Int32))
  end
  let r = subPt(asSlice(xs))
  listDrop(xs)
  return r
end

function sliceOpt(n: Int) returns Int effects [alloc]
  let xs: List<Option<Int>> = listNew()
  listPush(xs, Some(n))
  listPush(xs, None)
  listPush(xs, Some(3))
  let r = sumOpt(asSlice(xs))
  listDrop(xs)
  return r
end

function sliceI128(n: Int) returns Int effects [alloc]
  let xs: List<Int128> = listNew()
  listPush(xs, 170141183460469231731687303715884105000)
  listPush(xs, -170141183460469231731687303715884104990)
  listPush(xs, n as Int128)
  let r = sumI128(asSlice(xs))
  listDrop(xs)
  return r
end

function sliceOob(n: Int) returns Int effects [alloc]
  let xs: List<Pt> = listNew()
  listPush(xs, Pt(x: 1, y: 2))
  let r = sliceGet(asSlice(xs), n).x
  listDrop(xs)
  return r
end

function bigSlot(n: Int) returns Int effects [alloc]
  var a: Array<Int, 4096> = [0; 4096]
  arraySet(edit a, 4095, n + 1)
  let xs: List<Array<Int, 4096>> = listNew()
  listPush(xs, a)
  let b = listGet(xs, 0)
  listDrop(xs)
  return b[4095]
end
";

pub const MAPS: &str = r"
-- P1-26: tombstoned removal keeps mapKeyAt / mapValAt order and stays linear.
function mapChurnFront(n: Int) returns Int effects [alloc]
  let m: Map<UInt128, Int> = mapNew()
  for i in 0..n
    mapSet(m, (i as UInt128) << 64, i)
  end
  var s = 0
  for i in 0..n
    let k = (i as UInt128) << 64
    s = s + mapGet(m, k)
    let ok = mapRemove(m, k)
  end
  mapDrop(m)
  return s
end

function mapChurnFrontInt(n: Int) returns Int effects [alloc]
  let m: Map<Int, Int> = mapNew()
  for i in 0..n
    mapSet(m, i, i)
  end
  var s = 0
  for i in 0..n
    s = s + mapGet(m, i)
    let ok = mapRemove(m, i)
  end
  mapDrop(m)
  return s
end

function keyAtAfterRemove(n: Int) returns Int effects [alloc]
  let m: Map<Int, Int> = mapNew()
  for i in 0..n
    mapSet(m, i, i * 10)
  end
  let stop = n - 20
  for i in 0..stop
    let ok = mapRemove(m, i)
  end
  let r = mapLength(m) * 1000000 + mapKeyAt(m, 0) * 1000 + mapValAt(m, 19)
  mapDrop(m)
  return r
end

function wordsKeyAt(n: Int) returns Int effects [alloc]
  let m: Map<W2, Int> = mapNew()
  for i in 0..n
    mapSet(m, W2(a: 1, b: i), i * 10)
  end
  let stop = n - 20
  for i in 0..stop
    let ok = mapRemove(m, W2(a: 1, b: i))
  end
  let r = mapLength(m) * 1000000 + mapKeyAt(m, 0).b * 1000 + mapValAt(m, 19)
  mapDrop(m)
  return r
end
";

pub const TRAPS: &str = r"
-- P1-27 / P1-28 / P0-17b: stale handles, bad capacities and foreign Ids trap.
function useAfterDrop(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  let keep = listClone(xs)
  listDrop(xs)
  listPush(xs, 5)
  let r = listLength(xs)
  listDrop(keep)
  return r
end

function doubleDrop(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  let ys = xs
  listDrop(xs)
  listDrop(ys)
  return 7
end

function wordsMapAfterDrop(n: Int) returns Int effects [alloc]
  let m: Map<Int, Pt> = mapNew()
  mapSet(m, 1, Pt(x: 1, y: 2))
  mapDrop(m)
  return mapLength(m)
end

function queuePushAfterDrop(n: Int) returns Int effects [alloc]
  let q: Queue<Int> = queueNew()
  queueDrop(q)
  queuePush(q, 5)
  return queueLength(q)
end
";

pub const POOLS: &str = r"
-- P1-28 / P0-17b: pool capacities, foreign Ids and the cross-thread driver helpers.
function capIntPool(n: Int) returns Int effects [alloc]
  let p: Pool<Int> = poolNewBounded(n)
  let id = poolAlloc(p, 5)
  return poolCapacity(p) * 10 + poolGet(p, id)
end

function capWidePool(n: Int) returns Int effects [alloc]
  let p: Pool<Pt> = poolNewBounded(n)
  let id = poolAlloc(p, Pt(x: 5, y: 6))
  return poolCapacity(p) * 10 + poolGet(p, id).x
end

function crossPoolInt(n: Int) returns Int effects [alloc]
  let a: Pool<Int> = poolNew()
  let b: Pool<Int> = poolNew()
  let ia = poolAlloc(a, 11)
  let ib = poolAlloc(b, 22)
  return poolGet(b, ia)
end

function crossPoolWide(n: Int) returns Int effects [alloc]
  let a: Pool<Pt> = poolNew()
  let b: Pool<Pt> = poolNew()
  let ia = poolAlloc(a, Pt(x: 11, y: 1))
  let ib = poolAlloc(b, Pt(x: 22, y: 2))
  return poolGet(b, ia).x
end

function crossPoolFree(n: Int) returns Int effects [alloc]
  let a: Pool<Int> = poolNew()
  let b: Pool<Int> = poolNew()
  let ia = poolAlloc(a, 11)
  let ib = poolAlloc(b, 22)
  var r = poolGet(b, ib) + poolLength(b) * 100
  if poolFree(b, ia)
    r = -1
  end
  if poolIsLive(b, ia)
    r = -2
  end
  return r + poolGet(b, ib) * 1000
end

function mkList(n: Int) returns List<Int> effects [alloc]
  let xs: List<Int> = listNew()
  for i in 0..n
    listPush(xs, 100 + i)
  end
  return xs
end

function total(xs: List<Int>) returns Int
  var t = 0
  for i in 0..listLength(xs)
    t = t + listGet(xs, i)
  end
  return t
end
";
