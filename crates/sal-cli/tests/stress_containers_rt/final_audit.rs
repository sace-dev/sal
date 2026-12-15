//! SAL sources of the Final Audit Slice 2 regressions in `stress_containers_rt` (Neon Auditor B
//! P0-1 .. P0-4, P2-1 and P2-3), one const per family; the driver appends them to the module.

pub const ALIAS_SEED: &str = r#"
-- Neon B P0-1: a read-only callee binding a `Packet` / `Tag` read from a list must not release
-- the caller's `String` (copied out of the container, so never owned by the alias).
choice Packet
  Msg(s: String)
  Buf(xs: List<Int>)
end

choice Tag
  Only(s: String, xs: List<Int>)
end

function peekPacket(ps: List<Packet>) returns Int
  let p = listGet(ps, 0)
  return match p
    case Msg(s)
      stringLength(s)
    case Buf(xs)
      listLength(xs)
  end
end

function packetMsg(n: Int) returns Int effects [alloc]
  let s = stringConcat("hel", "lo")
  let ps: List<Packet> = listNew()
  listPush(ps, Msg(s: s))
  let a = peekPacket(ps)
  let b = peekPacket(ps)
  let r = a * 100 + b * 10 + stringLength(s)
  listDrop(ps)
  return r + n
end

function peekTag(ts: List<Tag>) returns Int
  let t = listGet(ts, 0)
  return match t
    case Only(s, xs)
      stringLength(s) * 10 + listLength(xs)
  end
end

function tagOnly(n: Int) returns Int effects [alloc]
  let s = stringConcat("ab", "cd")
  let xs: List<Int> = listNew()
  listPush(xs, n)
  let ts: List<Tag> = listNew()
  listPush(ts, Only(s: s, xs: xs))
  let a = peekTag(ts)
  let b = peekTag(ts)
  let r = a * 1000 + b * 10 + stringLength(s)
  listDrop(ts)
  listDrop(xs)
  return r
end
"#;

pub const SCRUTINEE: &str = r"
-- Neon B P0-2: a binding of `match listGet(outer, 0)` that is returned or mutated owns an alias.
function firstList(outer: List<Slot>) returns List<Int> effects [alloc]
  return match listGet(outer, 0)
    case HasList(xs)
      xs
    case HasMap(m)
      listNew()
    case Plain(x, y)
      listNew()
  end
end

function scrutRet(n: Int) returns Int effects [alloc]
  let inner: List<Int> = listNew()
  listPush(inner, n)
  let outer: List<Slot> = listNew()
  listPush(outer, HasList(xs: inner))
  listDrop(inner)
  let got = firstList(outer)
  listDrop(outer)
  return listLength(got) * 10 + listGet(got, 0)
end

function scrutMut(n: Int) returns Int effects [alloc]
  let inner: List<Int> = listNew()
  listPush(inner, n)
  let outer: List<Slot> = listNew()
  listPush(outer, HasList(xs: inner))
  listDrop(inner)
  let outer2 = listClone(outer)
  match listGet(outer, 0)
    case HasList(b)
      listPush(b, 99)
    case HasMap(m)
      assert(false)
    case Plain(x, y)
      assert(false)
  end
  let r = match listGet(outer2, 0)
    case HasList(c)
      listLength(c)
    case HasMap(m)
      0
    case Plain(x, y)
      0
  end
  listDrop(outer)
  listDrop(outer2)
  return r
end
";

pub const HOIST_ORDER: &str = r"
-- Neon B P0-3: a call hoisted out of an expression never runs before the operands left of it.
function bumpAndMake(edit x: Int) returns List<Int> effects [alloc]
  x = 100
  let r: List<Int> = listNew()
  listPush(r, 1)
  return r
end

function pushAndMake(edit xs: List<Int>) returns List<Int> effects [alloc]
  listPush(xs, 5)
  return listNew()
end

function dropAndMake(edit xs: List<Int>) returns List<Int> effects [alloc]
  listDrop(xs)
  let r: List<Int> = listNew()
  listPush(r, 7)
  return r
end

function hoistRead(n: Int) returns Int effects [alloc]
  var x = n
  let r = x + listLength(bumpAndMake(edit x))
  return r
end

function hoistLen(n: Int) returns Int effects [alloc]
  var xs: List<Int> = listNew()
  let r = listLength(xs) + listLength(pushAndMake(edit xs))
  return r * 10 + listLength(xs)
end

function hoistTrap(n: Int) returns Int effects [alloc]
  var xs: List<Int> = listNew()
  listPush(xs, n)
  return listGet(xs, 0) + listLength(dropAndMake(edit xs))
end
";

pub const SLICE_POP: &str = r#"
-- Neon B P0-4: a `sliceGet` of a nested list owns its alias; P2-1: a stale `listSet` traps
-- whatever the index; P2-3: popped nested containers are released, popped strings are not.
function sliceAlias(n: Int) returns Int effects [alloc]
  let inner: List<Int> = listNew()
  listPush(inner, n)
  let outer: List<List<Int>> = listNew()
  listPush(outer, inner)
  listDrop(inner)
  let outer2 = listClone(outer)
  let c = sliceGet(asSlice(outer), 0)
  listPush(c, 99)
  let r = listLength(listGet(outer2, 0))
  listDrop(outer)
  listDrop(outer2)
  return r * 10 + listLength(c)
end

function setDropped(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  listDrop(xs)
  if listSet(xs, n, 5)
    return 1
  end
  return 0
end

function popNested(n: Int) returns Int effects [alloc]
  let q: Queue<List<Int>> = queueNew()
  for i in 0..2 * n
    let xs: List<Int> = listNew()
    listPush(xs, i)
    queuePush(q, xs)
  end
  var t = 0
  for i in 0..n
    let ys = queuePop(q)
    t = t + listLength(ys) + listLength(queuePop(q))
  end
  return t
end

function popStr(n: Int) returns Int effects [alloc]
  let s = stringConcat("ab", "c")
  let q: Queue<String> = queueNew()
  let l: List<String> = listNew()
  queuePush(q, s)
  listPush(l, s)
  let p = queuePop(q)
  let r = stringLength(p) * 10 + stringLength(listGet(l, 0))
  return r + n
end
"#;
