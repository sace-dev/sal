// SAL 1.1.4 direct ownership: the OwnState lattice of crates/sal-mir/src/mir/own_state.rs (1:1) over cells with
// a direct rc + slice-borrow count. Only Exclusive reuses in place / frees directly; the rest keeps the rc check.
// Shared is live; a CoW op on a MaybeNull (null) handle, or a no-op one (!splits: dup insert, absent remove, OOB
// set, empty pop; only list_push / map_set / queue_push split) on an rc > 1 cell, changes no cell.
module sal_direct_own_core {
  pure val MAX_CELLS = 5
  type OwnState = Exclusive | Shared | MaybeNull | Borrowed | Moved | Uninit
  type MutAction = InPlaceReuse | CowClone | TrapUseAfterMove | RejectBorrowed
  type DropAction = DirectFree | DecRefOrFree | NoOp
  type Local = { cell: int, st: OwnState, saved: OwnState, aliased: bool }
  type Cell = { rc: int, borrows: int, live: bool }
  type Probe = { rc: int, borrows: int, live: bool }
  type Event = NoEvent | InPlace(Probe) | DirectFreed(Probe) | Released(Probe)
  type World = { cells: int -> Cell, locals: List[Local], event: Event }

  pure def joinBranch(a: OwnState, b: OwnState): OwnState =
    if (a == b) a else if (a == Borrowed or b == Borrowed) Borrowed
    else if (Set(a, b) == Set(Moved, Uninit)) Moved else if (Set(a, b) == Set(Exclusive, Shared)) Shared else MaybeNull
  pure def copySrc(s: OwnState): OwnState = match s { | Exclusive => Shared | _ => s }
  pure def copyDst(s: OwnState): OwnState = match s { | Exclusive => Shared | Borrowed => MaybeNull | _ => s }
  pure def canMove(s: OwnState): bool = s == Exclusive or s == Shared or s == MaybeNull
  pure def endBorrowState(saved: OwnState, aliased: bool): OwnState = if (aliased) joinBranch(saved, Shared) else saved
  pure def planMutation(s: OwnState): MutAction =
    match s { | Exclusive => InPlaceReuse | Shared => CowClone | MaybeNull => CowClone | Borrowed => RejectBorrowed | _ => TrapUseAfterMove }
  pure def afterMutation(s: OwnState, splits: bool): OwnState = if (s == Shared and splits) Exclusive else s
  pure def planDrop(s: OwnState): DropAction = match s { | Exclusive => DirectFree | Shared => DecRefOrFree | MaybeNull => DecRefOrFree | _ => NoOp }
  pure val vacant: Local = { cell: -1, st: Uninit, saved: Uninit, aliased: false }
  pure val emptyWorld: World = { cells: Map(), locals: [vacant, vacant, vacant, vacant], event: NoEvent }
  pure val nullProbe: Probe = { rc: 0, borrows: 0, live: false }
  pure def isFree(l: Local): bool = l.cell < 0 and (l.st == Moved or l.st == Uninit)
  pure def probe(w: World, c: int): Probe =
    if (c.in(w.cells.keys())) { val x = w.cells.get(c) { rc: x.rc, borrows: x.borrows, live: x.live } } else nullProbe
  pure def bump(w: World, c: int, d: int): int -> Cell = w.cells.set(c, { ...w.cells.get(c), rc: w.cells.get(c).rc + d })
  var w: World
  action init = w' = emptyWorld
  action upd(cells: int -> Cell, locals: List[Local], event: Event): bool = w' = { cells: cells, locals: locals, event: event }
  action idle = upd(w.cells, w.locals, NoEvent)
  action alloc(i: int): bool = all { isFree(w.locals[i]), w.cells.keys().size() < MAX_CELLS, {
    val c = w.cells.keys().size()
    upd(w.cells.put(c, { rc: 1, borrows: 0, live: true }), w.locals.replaceAt(i, { ...vacant, cell: c, st: Exclusive }), NoEvent) } }
  // Copy (rc += 1) or move i -> j; a branch variant runs it on one CFG arm only, then joins.
  action transfer(i: int, j: int, copy: bool, branch: bool, taken: bool, bugKeepExclusive: bool): bool = {
    val x = w.locals[i]
    val src = if (not(copy)) Moved else if (bugKeepExclusive and x.st == Exclusive) Exclusive else copySrc(x.st)
    val dst = if (copy) copyDst(x.st) else x.st
    val srcSt = if (branch) joinBranch(src, x.st) else src
    val dstSt = if (branch) joinBranch(dst, Uninit) else dst
    val ran = not(branch) or taken
    all { i != j, isFree(w.locals[j]), x.cell >= 0, if (copy) x.st != Moved and x.st != Uninit else canMove(x.st),
      upd(if (copy and ran) bump(w, x.cell, 1) else w.cells,
        w.locals.replaceAt(i, { ...x, cell: if (ran and not(copy)) -1 else x.cell, st: srcSt, aliased: x.aliased or (copy and x.st == Borrowed) })
          .replaceAt(j, { ...vacant, cell: if (ran) x.cell else -1, st: dstSt }), NoEvent) }
  }

  action borrow(i: int): bool = { val x = w.locals[i] all { canMove(x.st), x.cell >= 0, {
    val cl = w.cells.get(x.cell)
    upd(w.cells.set(x.cell, { ...cl, borrows: cl.borrows + 1 }), w.locals.replaceAt(i, { ...x, st: Borrowed, saved: x.st, aliased: false }), NoEvent) } } }
  action endBorrow(i: int): bool = { val x = w.locals[i] all { x.st == Borrowed, x.cell >= 0, {
    val cl = w.cells.get(x.cell)
    upd(w.cells.set(x.cell, { ...cl, borrows: cl.borrows - 1 }), w.locals.replaceAt(i, { ...x, st: endBorrowState(x.saved, x.aliased), saved: Uninit, aliased: false }), NoEvent) } } }

  action mutate(i: int, splits: bool, bugPromote: bool): bool = {
    val x = w.locals[i]
    val st = if (bugPromote) Exclusive else afterMutation(x.st, splits)
    match planMutation(x.st) {
      | InPlaceReuse => upd(w.cells, w.locals, InPlace(probe(w, x.cell)))
      | CowClone =>
        if (x.cell < 0) upd(w.cells, w.locals.replaceAt(i, { ...x, st: st }), NoEvent)
        else if (w.cells.get(x.cell).rc == 1) upd(w.cells, w.locals.replaceAt(i, { ...x, st: st }), InPlace(probe(w, x.cell)))
        else if (not(splits)) upd(w.cells, w.locals.replaceAt(i, { ...x, st: st }), NoEvent)
        else all { w.cells.keys().size() < MAX_CELLS, { val c = w.cells.keys().size()
          upd(bump(w, x.cell, -1).put(c, { rc: 1, borrows: 0, live: true }), w.locals.replaceAt(i, { ...x, cell: c, st: st }), NoEvent) } }
      | _ => all { false, idle }
    }
  }

  action dropLocal(i: int): bool = {
    val x = w.locals[i]
    val rest = w.locals.replaceAt(i, vacant)
    all { x.st != Borrowed, not(isFree(x)), match planDrop(x.st) {
      | DirectFree => upd(w.cells.set(x.cell, { ...w.cells.get(x.cell), rc: 0, live: false }), rest, DirectFreed(probe(w, x.cell)))
      | DecRefOrFree => if (x.cell < 0) upd(w.cells, rest, NoEvent) else { val cl = w.cells.get(x.cell)
          upd(w.cells.set(x.cell, { ...cl, rc: cl.rc - 1, live: cl.rc > 1 }), rest, Released(probe(w, x.cell))) }
      | NoOp => upd(w.cells, rest, NoEvent) } }
  }

  action stepWith(bugKeepExclusive: bool, bugPromote: bool): bool = {
    nondet i = 0.to(3).oneOf()
    nondet j = 0.to(3).oneOf()
    nondet copy = Set(false, true).oneOf()
    nondet branch = Set(false, true).oneOf()
    nondet taken = Set(false, true).oneOf()
    any { alloc(i), transfer(i, j, copy, branch, taken, bugKeepExclusive), borrow(i), endBorrow(i), mutate(i, taken, bugPromote), dropLocal(i), idle }
  }

  pure def exclusiveSafe(p: Probe): bool = p.live and p.rc == 1 and p.borrows == 0
  val InvInPlaceExclusive = match w.event { | InPlace(p) => exclusiveSafe(p) | _ => true }
  val InvDirectFreeExclusive = match w.event { | DirectFreed(p) => exclusiveSafe(p) | _ => true }
  val InvNoDoubleFree = match w.event { | DirectFreed(p) => p.live | Released(p) => p.live | _ => true }
  val InvNoUseAfterFree = w.locals.indices().forall(k => w.locals[k].cell < 0 or probe(w, w.locals[k].cell).live)
  val InvExactRefcounts = w.cells.keys().forall(c => w.cells.get(c).rc == w.locals.indices().filter(k => w.locals[k].cell == c).size())
  val InvExclusiveUnique = w.locals.indices().forall(k => w.locals[k].st != Exclusive or exclusiveSafe(probe(w, w.locals[k].cell)))
  val InvAll = and { InvInPlaceExclusive, InvDirectFreeExclusive, InvNoDoubleFree, InvNoUseAfterFree, InvExactRefcounts, InvExclusiveUnique }
}
module sal_direct_own {
  import sal_direct_own_core.*
  action step = stepWith(false, false)
  run copyThenMutateClonesTest = init.then(alloc(0)).then(transfer(0, 1, true, false, false, false)).then(mutate(0, true, false))
    .expect(InvAll and w.locals[0].st == Exclusive and w.locals[0].cell == 1 and w.cells.get(0).rc == 1)
  run branchMoveDropsConditionallyTest = init.then(alloc(0)).then(transfer(0, 1, false, true, false, false))
    .expect(InvAll and w.locals[0].st == MaybeNull and w.locals[1].st == MaybeNull).then(dropLocal(0)).then(dropLocal(1)).expect(InvAll and not(w.cells.get(0).live))
  run borrowAliasDowngradesTest = init.then(alloc(0)).then(borrow(0)).then(transfer(0, 1, true, false, false, false))
    .then(endBorrow(0)).expect(InvAll and w.locals[0].st == Shared).then(dropLocal(1)).then(mutate(0, true, false))
    .expect(InvAll and w.event == InPlace({ rc: 1, borrows: 0, live: true }))
  run noOpCowStaysSharedTest = init.then(alloc(0)).then(transfer(0, 1, true, false, false, false)).then(mutate(0, false, false))
    .expect(InvAll and w.locals[0].st == Shared and w.cells.get(0).rc == 2).then(mutate(1, true, false))
    .expect(InvAll and w.locals[1].st == Exclusive and w.locals[1].cell == 1)
  run maybeNullNeverPromotesTest = init.then(alloc(0)).then(transfer(0, 1, false, true, false, false)).then(mutate(1, true, false))
    .expect(InvAll and w.locals[1].st == MaybeNull and w.locals[1].cell < 0)
}
