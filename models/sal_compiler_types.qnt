module sal_compiler_types {
  import sal_compiler_common.* from "./sal_compiler_common"
  export sal_compiler_common.*

  type SymbolDef = { bodyVer: int, contractVer: int, refs: Set[SymId] }
  type ContentKey = {
    symId: SymId,
    bodyVer: int,
    contractVer: int,
    calleeContracts: SymId -> int,
  }
  type Artifact = { symId: SymId, key: ContentKey, rev: int, codeHash: int }
  type CompileJob = { symId: SymId, key: ContentKey, startedRev: int }
  type WorkerState = Idle | Compiling(CompileJob)
  type Scheduler = {
    rev: int,
    symbols: SymId -> SymbolDef,
    published: SymId -> Artifact,
    cache: ContentKey -> Artifact,
    workers: WorkerId -> WorkerState,
    pendingWork: Set[SymId],
    compileCount: int,
    cacheHitCount: int,
    cycleRejected: bool,
    invalidatedCount: int,
  }

  pure val initialScheduler: Scheduler = {
    rev: 0,
    symbols: Map(
      S0 -> { bodyVer: 0, contractVer: 0, refs: Set(S1) },
      S1 -> { bodyVer: 0, contractVer: 0, refs: Set(S2) },
      S2 -> { bodyVer: 0, contractVer: 0, refs: Set() }
    ),
    published: Map(),
    cache: Map(),
    workers: Map(W0 -> Idle, W1 -> Idle),
    pendingWork: ALL_SYMS,
    compileCount: 0,
    cacheHitCount: 0,
    cycleRejected: false,
    invalidatedCount: 0,
  }

  pure def calleeHash(cc: SymId -> int): int =
    ALL_SYMS.fold(0, (acc, s) =>
      if (s.in(cc.keys())) acc + symTag(s) * 100 + cc.get(s) * (symTag(s) * 7) else acc
    )

  pure def currentContentKey(syms: SymId -> SymbolDef, s: SymId): ContentKey = {
    val defn = syms.get(s)
    {
      symId: s,
      bodyVer: defn.bodyVer,
      contractVer: defn.contractVer,
      calleeContracts: defn.refs.mapBy(r => syms.get(r).contractVer),
    }
  }

  pure def buildArtifact(key: ContentKey): Artifact = {
    symId: key.symId,
    key: key,
    rev: 0,
    codeHash: artifactCodeHash(key.symId, key.bodyVer, key.contractVer, calleeHash(key.calleeContracts)),
  }

  pure def stepReach(syms: SymId -> SymbolDef, frontier: Set[SymId]): Set[SymId] =
    frontier.fold(Set(), (acc, s) => acc.union(syms.get(s).refs))

  pure def reachableFrom(syms: SymId -> SymbolDef, start: SymId): Set[SymId] = {
    val h1 = syms.get(start).refs
    val h2 = stepReach(syms, h1)
    val h3 = stepReach(syms, h2)
    h1.union(h2).union(h3)
  }

  pure def hasCycle(syms: SymId -> SymbolDef): bool =
    ALL_SYMS.exists(s => s.in(reachableFrom(syms, s)))

  pure def directCallers(syms: SymId -> SymbolDef, target: SymId): Set[SymId] =
    ALL_SYMS.filter(c => target.in(syms.get(c).refs))

  pure def readySymbols(state: Scheduler): Set[SymId] =
    state.pendingWork.filter(s => state.symbols.get(s).refs.intersect(state.pendingWork) == Set())

  pure def inFlightSyms(state: Scheduler): Set[SymId] =
    WORKERS.fold(Set(), (acc, w) => match state.workers.get(w) {
      | Idle => acc
      | Compiling(job) => acc.union(Set(job.symId))
    })
}
