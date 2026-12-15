// Shared types and pure predicates for both the simulator and Apalache BMC compiler scheduler models.
module sal_compiler_common {
  type SymId = S0 | S1 | S2
  type WorkerId = W0 | W1
  type ActionKind =
    | Init
    | BodyEdit(SymId)
    | ContractEdit(SymId)
    | ContractRejected(SymId)
    | WorkerClaim((WorkerId, SymId))
    | WorkerCacheHit((WorkerId, SymId))
    | WorkerPublish((WorkerId, SymId))
    | WorkerDiscard((WorkerId, SymId))

  pure val ALL_SYMS: Set[SymId] = Set(S0, S1, S2)
  pure val WORKERS: Set[WorkerId] = Set(W0, W1)

  pure def symTag(s: SymId): int = match s {
    | S0 => 1
    | S1 => 2
    | S2 => 3
  }

  pure def artifactCodeHash(symId: SymId, bodyVer: int, contractVer: int, cHash: int): int =
    symTag(symId) * 10000 + bodyVer * 1000 + contractVer * 100 + cHash

  pure def invCycleSafeNoDeadlock(cyclic: bool, pendingWork: Set[SymId], ready: Set[SymId]): bool =
    and {
      not(cyclic),
      pendingWork != Set() implies ready != Set(),
    }

  pure def invBodyEditO1Work(
    lastAction: ActionKind,
    invalidatedCount: int,
    pendingWork: Set[SymId],
    beforePending: Set[SymId],
    publishedUnchanged: bool,
    cacheUnchanged: bool,
  ): bool = match lastAction {
    | BodyEdit(s) => and {
      invalidatedCount == 1,
      pendingWork == beforePending.union(Set(s)),
      publishedUnchanged,
      cacheUnchanged,
    }
    | _ => true
  }
}
