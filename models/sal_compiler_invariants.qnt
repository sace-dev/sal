module sal_compiler_invariants {
  import sal_compiler_types.* from "./sal_compiler_types"
  import sal_compiler_machine.* from "./sal_compiler_machine"

  val InvNoStalePublishedArtifact = and {
    sched.published.keys().forall(s => {
      val art = sched.published.get(s)
      val mustBeFresh = not(s.in(sched.pendingWork)) or art.rev == sched.rev
      and {
        art.symId == s,
        art.rev <= sched.rev,
        mustBeFresh implies art.key == currentContentKey(sched.symbols, s),
      }
    }),
    before.published.keys().forall(s =>
      s.in(sched.published.keys()) and sched.published.get(s).rev >= before.published.get(s).rev
    ),
  }

  val InvScheduleDeterminism = and {
    sched.cache.keys().forall(k => sched.cache.get(k) == buildArtifact(k)),
    sched.published.keys().forall(s => {
      val art = sched.published.get(s)
      art.symId == s and { ...art, rev: 0 } == buildArtifact(art.key)
    }),
  }

  val InvZeroDuplicateWorkOnCacheHit = and {
    sched.compileCount == sched.cache.keys().size(),
    WORKERS.forall(w1 => WORKERS.forall(w2 =>
      w1 != w2 implies match sched.workers.get(w1) {
        | Idle => true
        | Compiling(j1) => match sched.workers.get(w2) {
          | Idle => true
          | Compiling(j2) => j1.symId != j2.symId
        }
      }
    )),
  }

  val InvCycleSafeNoDeadlock =
    invCycleSafeNoDeadlock(hasCycle(sched.symbols), sched.pendingWork, readySymbols(sched))

  val InvBodyEditO1Work = invBodyEditO1Work(
    lastAction, sched.invalidatedCount, sched.pendingWork, before.pendingWork,
    sched.published == before.published, sched.cache == before.cache,
  )

  val InvAll = and {
    InvNoStalePublishedArtifact,
    InvScheduleDeterminism,
    InvZeroDuplicateWorkOnCacheHit,
    InvCycleSafeNoDeadlock,
    InvBodyEditO1Work,
  }
}
