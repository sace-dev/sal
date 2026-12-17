// SAL Wave 3A copy-on-write Own<T> (runtime/own.rs + own_tree.rs, wasm/heap_own.rs + heap_own_tree.rs): refcounted
// boxes holding one word, an optional child link and a Secret mark. clone = O(1) rc += 1; edit = makeUnique (in place
// at rc == 1; otherwise copy ONE node, rc += 1 on its child link, rc -= 1 on the original) then an rc == 1 write;
// drop = an explicit worklist of counted references that frees a box at its last reference (zeroing a Secret box)
// and queues its child. Every local carries a ghost of its logical value: isolation = observation matches the ghost.
module sal_cow_own_core {
  pure val MAX_BOXES = 6
  pure val NOKID = -1
  type Box = { rc: int, word: int, kid: int, live: bool, secret: bool }
  type Val = { word: int, kid: int }
  type Local = { cell: int, ghost: Val, secret: bool }
  type Bugs = { inPlace: bool, skipKidRc: bool, dropSecret: bool }
  type Event = NoEvent | Wrote(int)
  type World = { boxes: int -> Box, locals: List[Local], work: List[int], event: Event }

  pure val noBugs: Bugs = { inPlace: false, skipKidRc: false, dropSecret: false }
  pure val vacant: Local = { cell: -1, ghost: { word: 0, kid: NOKID }, secret: false }
  pure val emptyWorld: World = { boxes: Map(), locals: [vacant, vacant, vacant], work: [], event: NoEvent }
  pure def bigger(a: int, b: int): int = if (a > b) a else b
  pure def observe(bs: int -> Box, c: int): Val = {
    val b = bs.get(c)
    { word: b.word, kid: if (b.kid >= 0) bs.get(b.kid).word else NOKID }
  }
  pure def bump(bs: int -> Box, c: int, d: int): int -> Box = bs.set(c, { ...bs.get(c), rc: bs.get(c).rc + d })
  // sal_rt_own_make_unique: (boxes', handle'). A shared box loses one count to a fresh rc == 1 copy of itself.
  pure def makeUnique(bs: int -> Box, c: int, bug: Bugs): (int -> Box, int) = {
    val b = bs.get(c)
    if (b.rc == 1 or bug.inPlace) (bs, c) else {
      val n = bs.keys().size()
      val copied = bump(bs, c, -1).put(n, { ...b, rc: 1, secret: b.secret and not(bug.dropSecret) })
      (if (b.kid >= 0 and not(bug.skipKidRc)) bump(copied, b.kid, 1) else copied, n)
    }
  }

  var w: World
  action init = w' = emptyWorld
  action upd(boxes: int -> Box, locals: List[Local], work: List[int], event: Event): bool =
    w' = { boxes: boxes, locals: locals, work: work, event: event }
  action idle = upd(w.boxes, w.locals, w.work, NoEvent)
  pure def isFree(l: Local): bool = l.cell < 0
  action newLeaf(i: int, v: int, sec: bool): bool = all { isFree(w.locals[i]), w.boxes.keys().size() < MAX_BOXES, {
    val c = w.boxes.keys().size()
    upd(w.boxes.put(c, { rc: 1, word: v, kid: NOKID, live: true, secret: sec }),
      w.locals.replaceAt(i, { cell: c, ghost: { word: v, kid: NOKID }, secret: sec }), w.work, NoEvent) } }
  // The parent takes over local j's counted reference to a leaf as its child link.
  action newParent(i: int, v: int, j: int): bool = { val k = w.locals[j]
    all { i != j, isFree(w.locals[i]), k.cell >= 0, w.boxes.keys().size() < MAX_BOXES, w.boxes.get(k.cell).kid == NOKID, {
      val c = w.boxes.keys().size()
      upd(w.boxes.put(c, { rc: 1, word: v, kid: k.cell, live: true, secret: false }),
        w.locals.replaceAt(i, { cell: c, ghost: { word: v, kid: k.ghost.word }, secret: false }).replaceAt(j, vacant),
        w.work, NoEvent) } } }
  action clone(i: int, j: int): bool = { val x = w.locals[i]
    all { i != j, x.cell >= 0, isFree(w.locals[j]),
      upd(bump(w.boxes, x.cell, 1), w.locals.replaceAt(j, x), w.work, NoEvent) } }
  action editRoot(i: int, v: int, bug: Bugs): bool = { val x = w.locals[i]
    all { x.cell >= 0, w.boxes.keys().size() + 1 <= MAX_BOXES, {
      val mu = makeUnique(w.boxes, x.cell, bug)
      val t = mu._2
      upd(mu._1.set(t, { ...mu._1.get(t), word: v }), w.locals.replaceAt(i, { ...x, cell: t, ghost: { ...x.ghost, word: v } }),
        w.work, Wrote(mu._1.get(t).rc)) } } }
  // take_child + make_unique on the child + set: path-copies root then child, relinking the root to the copy.
  action editKid(i: int, v: int, bug: Bugs): bool = { val x = w.locals[i]
    all { x.cell >= 0, w.boxes.get(x.cell).kid >= 0, w.boxes.keys().size() + 2 <= MAX_BOXES, {
      val root = makeUnique(w.boxes, x.cell, bug)
      val t = root._2
      val kid = makeUnique(root._1, root._1.get(t).kid, bug)
      val tk = kid._2
      val relinked = kid._1.set(t, { ...kid._1.get(t), kid: tk })
      upd(relinked.set(tk, { ...relinked.get(tk), word: v }), w.locals.replaceAt(i, { ...x, cell: t, ghost: { ...x.ghost, kid: v } }),
        w.work, Wrote(bigger(kid._1.get(t).rc, kid._1.get(tk).rc))) } } }
  action dropLocal(i: int): bool = { val x = w.locals[i]
    all { x.cell >= 0, upd(w.boxes, w.locals.replaceAt(i, vacant), w.work.append(x.cell), NoEvent) } }
  // One iteration of the O(1)-stack drop loop.
  action dropStep: bool = all { w.work.length() > 0, {
    val c = w.work.head()
    val b = w.boxes.get(c)
    if (b.rc > 1) upd(bump(w.boxes, c, -1), w.locals, w.work.tail(), NoEvent)
    else upd(w.boxes.set(c, { ...b, rc: 0, live: false, word: if (b.secret) 0 else b.word }), w.locals,
      if (b.kid >= 0) w.work.tail().append(b.kid) else w.work.tail(), NoEvent) } }

  action stepWith(bug: Bugs): bool = {
    nondet i = 0.to(2).oneOf()
    nondet j = 0.to(2).oneOf()
    nondet v = 1.to(3).oneOf()
    nondet sec = Set(false, true).oneOf()
    any { newLeaf(i, v, sec), newParent(i, v, j), clone(i, j), editRoot(i, v, bug), editKid(i, v, bug), dropLocal(i),
      dropStep, idle }
  }

  pure def holders(x: World, c: int): int = x.locals.indices().filter(k => x.locals[k].cell == c).size()
  pure def links(x: World, c: int): int = x.boxes.keys().filter(p => x.boxes.get(p).live and x.boxes.get(p).kid == c).size()
  pure def queued(x: World, c: int): int = x.work.indices().filter(k => x.work[k] == c).size()
  val InvInPlaceUnique = match w.event { | Wrote(rc) => rc == 1 | _ => true }
  val InvExactRefcounts = w.boxes.keys().forall(c => w.boxes.get(c).rc == holders(w, c) + links(w, c) + queued(w, c))
  val InvNoUseAfterFree = and { w.locals.indices().forall(k => w.locals[k].cell < 0 or w.boxes.get(w.locals[k].cell).live),
    w.work.indices().forall(k => w.boxes.get(w.work[k]).live),
    w.boxes.keys().forall(c => not(w.boxes.get(c).live) or w.boxes.get(c).kid < 0 or w.boxes.get(w.boxes.get(c).kid).live) }
  val InvIsolation = w.locals.indices().forall(k => w.locals[k].cell < 0 or observe(w.boxes, w.locals[k].cell) == w.locals[k].ghost)
  val InvSecretKept = w.locals.indices().forall(k => not(w.locals[k].secret) or w.boxes.get(w.locals[k].cell).secret)
  val InvSecretScrubbed = w.boxes.keys().forall(c => w.boxes.get(c).live or not(w.boxes.get(c).secret) or w.boxes.get(c).word == 0)
  val InvAll = and { InvInPlaceUnique, InvExactRefcounts, InvNoUseAfterFree, InvIsolation, InvSecretKept, InvSecretScrubbed }
}
module sal_cow_own {
  import sal_cow_own_core.*
  action step = stepWith(noBugs)
  run sharedEditCopiesOnePathTest = init.then(newLeaf(0, 1, false)).then(newParent(1, 2, 0)).then(clone(1, 0)).then(editKid(0, 3, noBugs))
    .expect(InvAll and w.boxes.keys().size() == 4 and observe(w.boxes, w.locals[1].cell) == { word: 2, kid: 1 }
      and observe(w.boxes, w.locals[0].cell) == { word: 2, kid: 3 }).then(dropLocal(0)).then(dropLocal(1))
    .then(dropStep).then(dropStep).then(dropStep).then(dropStep).expect(InvAll and w.boxes.keys().forall(c => not(w.boxes.get(c).live)))
  run uniqueEditIsInPlaceTest = init.then(newLeaf(0, 1, false)).then(editRoot(0, 2, noBugs))
    .expect(InvAll and w.boxes.keys().size() == 1 and w.event == Wrote(1))
  run secretCopyKeepsMarkAndScrubsTest = init.then(newLeaf(0, 2, true)).then(clone(0, 1)).then(editRoot(1, 3, noBugs))
    .expect(InvAll and w.boxes.get(1).secret).then(dropLocal(0)).then(dropStep).then(dropLocal(1)).then(dropStep)
    .expect(InvAll and w.work == [] and w.boxes.get(0).word == 0 and w.boxes.get(1).word == 0)
}
