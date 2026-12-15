module sal_compiler_types {
  import sal_compiler_common.* from "../sal_compiler_common"
  export sal_compiler_common.*

  type Refs = { s0: bool, s1: bool, s2: bool }
  type SymbolDef = { bodyVer: int, contractVer: int, refs: Refs }
  type ContentKey = {
    symId: SymId,
    bodyVer: int,
    contractVer: int,
    hasS0: bool, hasS1: bool, hasS2: bool,
    versionS0: int, versionS1: int, versionS2: int,
  }
  type Artifact = { symId: SymId, key: ContentKey, rev: int, codeHash: int }
  type CompileJob = { symId: SymId, key: ContentKey, startedRev: int }
  type WorkerState = Idle | Compiling(CompileJob)
  type Scheduler = {
    rev: int,
    symbols: SymId -> SymbolDef,
    published: SymId -> Artifact,
    cache: int -> Artifact,
    cacheSize: int,
    workers: WorkerId -> WorkerState,
    pendingWork: Set[SymId],
    compileCount: int,
    cacheHitCount: int,
    cycleRejected: bool,
    invalidatedCount: int,
  }

  // One slot per distinct compiled key, with no eviction. A new job reserves a slot.
  pure val CACHE_CAPACITY = 6
  pure val CACHE_SLOTS = Set(0, 1, 2, 3, 4, 5)
  pure val emptyArtifact: Artifact = {
    symId: S0, rev: 0, codeHash: 0,
    key: {
      symId: S0, bodyVer: 0, contractVer: 0,
      hasS0: false, hasS1: false, hasS2: false, versionS0: 0, versionS1: 0, versionS2: 0,
    },
  }

  pure val initialScheduler: Scheduler = {
    rev: 0,
    symbols: Map(
      S0 -> { bodyVer: 0, contractVer: 0, refs: { s0: false, s1: true, s2: false } },
      S1 -> { bodyVer: 0, contractVer: 0, refs: { s0: false, s1: false, s2: true } },
      S2 -> { bodyVer: 0, contractVer: 0, refs: { s0: false, s1: false, s2: false } }
    ),
    published: ALL_SYMS.mapBy(_ => emptyArtifact.with("rev", -1)),
    cache: CACHE_SLOTS.mapBy(_ => emptyArtifact),
    cacheSize: 0,
    workers: Map(W0 -> Idle, W1 -> Idle),
    pendingWork: ALL_SYMS,
    compileCount: 0,
    cacheHitCount: 0,
    cycleRejected: false,
    invalidatedCount: 0,
  }

  pure def calleeHash(key: ContentKey): int =
    (if (key.hasS0) 100 + key.versionS0 * 7 else 0) +
    (if (key.hasS1) 200 + key.versionS1 * 14 else 0) +
    (if (key.hasS2) 300 + key.versionS2 * 21 else 0)

  pure def currentContentKey(syms: SymId -> SymbolDef, s: SymId): ContentKey = {
    val defn = syms.get(s)
    val refs = defn.refs
    {
      symId: s, bodyVer: defn.bodyVer, contractVer: defn.contractVer,
      hasS0: refs.s0, hasS1: refs.s1, hasS2: refs.s2,
      versionS0: if (refs.s0) syms.get(S0).contractVer else 0,
      versionS1: if (refs.s1) syms.get(S1).contractVer else 0,
      versionS2: if (refs.s2) syms.get(S2).contractVer else 0,
    }
  }

  pure def buildArtifact(key: ContentKey): Artifact = {
    symId: key.symId,
    key: key,
    rev: 0,
    codeHash: artifactCodeHash(key.symId, key.bodyVer, key.contractVer, calleeHash(key)),
  }

  pure def inFlightSyms(state: Scheduler): Set[SymId] =
    WORKERS.fold(Set(), (acc, w) => match state.workers.get(w) {
      | Idle => acc
      | Compiling(job) => acc.union(Set(job.symId))
    })
}
