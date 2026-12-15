module sal_container_slots_core {
  // SAL-7 multi-word container slots (docs/design/SAL_1_1_4_CONTAINERS.md section 4): each element is
  // `InlineWords { words: WORDS, has_handles: true }`; word 1 holds a refcounted child `List` while the
  // active variant carries one (kids mask). Container buffers are CoW (`rc` = handle aliases).
  pure val WORDS = 3
  pure val MAX_CHILDREN = 4
  pure val MAX_HANDLES = 5
  pure val MAX_SLOTS = 3

  type Slot = { words: List[int], kids: List[bool] }
  type Buf = { rc: int, slots: List[Slot] }
  type St = { nextChild: int, nextHandle: int, nextBuf: int, childRc: int -> int, ext: int -> int, handles: int -> int, bufs: int -> Buf, lastRead: List[int], lastReadKids: List[int] }
  pure val emptyState: St = { nextChild: 1, nextHandle: 1, nextBuf: 1, childRc: Map(), ext: Map(), handles: Map(), bufs: Map(), lastRead: [], lastReadKids: [] }

  pure def without(m: int -> int, k: int): int -> int = m.keys().exclude(Set(k)).mapBy(x => m.get(x))
  // Canonical packing: zeroed words, the kid bit set iff the active variant stores a child.
  pure def mkSlot(data: int, child: int): Slot = { words: [data, child, data + 1], kids: [false, child != 0, false] }
  // Live child handle words of one slot (the per-word `kinds` metadata the runtime keeps).
  pure def kidsOf(s: Slot): List[int] = range(0, s.words.length()).foldl([], (acc, i) => if (i < s.kids.length() and s.kids[i] and s.words[i] != 0) acc.append(s.words[i]) else acc)
  pure def slotsKids(slots: List[Slot]): List[int] = slots.foldl([], (acc, s) => acc.concat(kidsOf(s)))
  pure def retainAll(rc: int -> int, kids: List[int]): int -> int = kids.foldl(rc, (m, k) => m.set(k, m.get(k) + 1))
  pure def releaseOne(st: St, k: int): St = if (st.childRc.get(k) <= 1) { ...st, childRc: without(st.childRc, k), ext: without(st.ext, k) }
    else { ...st, childRc: st.childRc.set(k, st.childRc.get(k) - 1) }
  pure def releaseAll(st: St, kids: List[int]): St = kids.foldl(st, (s, k) => releaseOne(s, k))
  // `cow_get_mut_isolated`: a shared buffer is copied for `h`, retaining every child of the copy.
  pure def isolate(st: St, h: int): St = {
    val b = st.handles.get(h)
    val buf = st.bufs.get(b)
    if (buf.rc <= 1) st else { ...st, nextBuf: st.nextBuf + 1, handles: st.handles.set(h, st.nextBuf), childRc: retainAll(st.childRc, slotsKids(buf.slots)),
      bufs: st.bufs.set(b, { ...buf, rc: buf.rc - 1 }).put(st.nextBuf, { rc: 1, slots: buf.slots }) }
  }
  pure def occurrences(st: St, c: int): int = st.bufs.keys().fold(0, (acc, b) => acc + slotsKids(st.bufs.get(b).slots).foldl(0, (n, k) => if (k == c) n + 1 else n))
  pure def canStore(st: St, child: int): bool = child == 0 or (child.in(st.ext.keys()) and st.ext.get(child) > 0)
  pure def slotCount(st: St, h: int): int = st.bufs.get(st.handles.get(h)).slots.length()

  var st: St
  action init = st' = emptyState
  // The program allocates a child `List` and holds one external reference to it.
  action newChild = all { st.nextChild <= MAX_CHILDREN, st' = { ...st, nextChild: st.nextChild + 1, childRc: st.childRc.put(st.nextChild, 1), ext: st.ext.put(st.nextChild, 1) } }
  action dropChildRef(c: int): bool = all { c.in(st.ext.keys()), st.ext.get(c) > 0, st' = releaseOne({ ...st, ext: st.ext.set(c, st.ext.get(c) - 1) }, c) }
  // `sal_rt_list_new_words`.
  action newContainer = all { st.nextHandle <= MAX_HANDLES, st' = { ...st, nextHandle: st.nextHandle + 1,
    nextBuf: st.nextBuf + 1, handles: st.handles.put(st.nextHandle, st.nextBuf), bufs: st.bufs.put(st.nextBuf, { rc: 1, slots: [] }) } }
  // `sal_rt_list_clone`: O(1) alias, no child refcount change.
  action cloneContainer(h: int): bool = all { h.in(st.handles.keys()), st.nextHandle <= MAX_HANDLES, {
    val b = st.handles.get(h)
    st' = { ...st, nextHandle: st.nextHandle + 1, handles: st.handles.put(st.nextHandle, b),
      bufs: st.bufs.set(b, { ...st.bufs.get(b), rc: st.bufs.get(b).rc + 1 }) } } }
  // `sal_rt_list_push_words`: the caller keeps its child reference; the slot retains its own.
  action pushWords(h: int, data: int, child: int): bool = all { h.in(st.handles.keys()), canStore(st, child), slotCount(st, h) < MAX_SLOTS, {
    val s1 = isolate(st, h)
    val b = s1.handles.get(h)
    st' = { ...s1, childRc: retainAll(s1.childRc, kidsOf(mkSlot(data, child))), lastRead: [], lastReadKids: [],
      bufs: s1.bufs.set(b, { ...s1.bufs.get(b), slots: s1.bufs.get(b).slots.append(mkSlot(data, child)) }) } } }
  // `sal_rt_list_set_words`: retain the new children before releasing the overwritten ones.
  action setWords(h: int, idx: int, data: int, child: int): bool = all { h.in(st.handles.keys()), canStore(st, child),
    idx >= 0, idx < slotCount(st, h), {
    val s1 = isolate(st, h)
    val b = s1.handles.get(h)
    val buf = s1.bufs.get(b)
    val slot = mkSlot(data, child)
    val s2 = { ...s1, childRc: retainAll(s1.childRc, kidsOf(slot)), lastRead: [], lastReadKids: [],
      bufs: s1.bufs.set(b, { ...buf, slots: buf.slots.replaceAt(idx, slot) }) }
    st' = releaseAll(s2, kidsOf(buf.slots[idx])) } }
  // `sal_rt_list_get_words`: copies WORDS words out; children stay buffer-owned (borrowed until the next mutation/drop).
  action getWords(h: int, idx: int): bool = all { h.in(st.handles.keys()), idx >= 0, idx < slotCount(st, h), {
    val s = st.bufs.get(st.handles.get(h)).slots[idx]
    st' = { ...st, lastRead: s.words, lastReadKids: kidsOf(s) } } }
  // `sal_rt_list_drop`: the final alias of a buffer releases every stored child exactly once.
  action dropContainer(h: int, bugSkipChildRelease: bool): bool = all { h.in(st.handles.keys()), {
    val b = st.handles.get(h)
    val buf = st.bufs.get(b)
    val s1 = { ...st, handles: without(st.handles, h), lastRead: [], lastReadKids: [] }
    if (buf.rc > 1) st' = { ...s1, bufs: s1.bufs.set(b, { ...buf, rc: buf.rc - 1 }) }
    else {
      val freed = { ...s1, bufs: s1.bufs.keys().exclude(Set(b)).mapBy(x => s1.bufs.get(x)) }
      st' = if (bugSkipChildRelease) freed else releaseAll(freed, slotsKids(buf.slots))
    } } }
  action stepWith(bugSkipChildRelease: bool): bool = {
    nondet h = 1.to(MAX_HANDLES).oneOf()
    nondet c = 0.to(MAX_CHILDREN).oneOf()
    nondet d = 1.to(3).oneOf()
    nondet i = 0.to(MAX_SLOTS - 1).oneOf()
    any { newChild, dropChildRef(c), newContainer, cloneContainer(h), pushWords(h, d, c), setWords(h, i, d, c), getWords(h, i), dropContainer(h, bugSkipChildRelease) }
  }

  val InvExactWordCount = and {
    st.bufs.keys().forall(b => st.bufs.get(b).slots.foldl(true, (ok, s) => ok and s.words.length() == WORDS and s.kids.length() == WORDS)),
    st.lastRead.length() == 0 or st.lastRead.length() == WORDS,
  }
  val InvRefcountConservation = and {
    st.childRc.keys() == st.ext.keys(),
    st.childRc.keys().forall(c => st.childRc.get(c) == st.ext.get(c) + occurrences(st, c)),
  }
  val InvNoUseAfterFree = and {
    st.handles.keys().forall(h => st.handles.get(h).in(st.bufs.keys())),
    st.bufs.keys().forall(b => slotsKids(st.bufs.get(b).slots).foldl(true, (ok, k) => ok and k.in(st.childRc.keys()))),
    st.lastReadKids.foldl(true, (ok, k) => ok and k.in(st.childRc.keys())),
  }
  val InvNoLeakedChild = st.childRc.keys().forall(c => st.ext.get(c) + occurrences(st, c) > 0)
  val InvBufferRc = st.bufs.keys().forall(b => st.bufs.get(b).rc >= 1 and st.bufs.get(b).rc == st.handles.keys().filter(h => st.handles.get(h) == b).size())
  val InvAll = and { InvExactWordCount, InvRefcountConservation, InvNoUseAfterFree, InvNoLeakedChild, InvBufferRc }
}

module sal_container_slots {
  import sal_container_slots_core.*
  action step = stepWith(false)
  run cowSplitRetainsChildrenTest = init.then(newChild).then(newContainer).then(pushWords(1, 7, 1)).then(cloneContainer(1))
    .then(pushWords(2, 9, 0)).expect(InvAll and st.childRc.get(1) == 3 and st.bufs.keys().size() == 2)
    .then(dropContainer(1, false)).then(dropContainer(2, false)).expect(InvAll and st.childRc.get(1) == 1 and st.bufs == Map())
    .then(dropChildRef(1)).expect(InvAll and st.childRc == Map() and st.ext == Map())
  run setReleasesOverwrittenChildTest = init.then(newChild).then(newChild).then(newContainer).then(pushWords(1, 3, 1))
    .then(dropChildRef(1)).expect(InvAll and st.childRc.get(1) == 1 and st.ext.get(1) == 0)
    .then(getWords(1, 0)).expect(InvAll and st.lastRead == [3, 1, 4] and st.lastReadKids == [1])
    .then(setWords(1, 0, 5, 2)).expect(InvAll and not(1.in(st.childRc.keys())) and st.childRc.get(2) == 2)
    .then(dropContainer(1, false)).then(dropChildRef(2)).expect(InvAll and st.childRc == Map())
  run plantedLeakIsDetectedTest = init.then(newChild).then(newContainer).then(pushWords(1, 1, 1))
    .then(dropContainer(1, true)).expect(not(InvRefcountConservation) and InvExactWordCount and InvNoUseAfterFree)
}
