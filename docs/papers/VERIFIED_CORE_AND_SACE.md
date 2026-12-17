<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Verified Mutable Value Semantics, Symbol-Addressed Locality, and Defense-in-Depth Oracles in SAL

**Target System:** SAL Core Language · SACE Symbol Graph · 20 Lean 4.36 Suites · 14 Quint Models · 4-Layer Oracle
**Verified Corpus:** `proofs/SAL/` (206 files, 768 theorems, 0 `sorry`; 188 audited `SAL.*` modules, 8,663 decls, 476 lake jobs) · `models/check.sh` (14 models, 71 named invariants / 70 in `InvAll`, 33 planted bugs)

## Abstract

Conventional systems languages couple program modularity to textual source files and couple memory
mutation to shared aliasing. The first choice forces whole-file invalidation and order-dependent
compilation; the second forces either garbage collection, lifetime-annotated borrow checkers, or
separating-logic proof obligations that scale poorly across module boundaries.

This monograph presents SAL's **verified core architecture**, which decouples language semantics
from both source files (via SACE, a typed symbol-addressed dependency graph) and mutable aliasing
(via Mutable Value Semantics, MVS). We formalize and machine-check 20 Lean 4.36 suites comprising
**206 files and 768 theorems** (188 audited `SAL.*` modules, 8,663 declarations, 476 lake jobs)—covering core type/effect/linearity/`Secret<T>` soundness, Phase 1
structured cancellation, `may_suspend` polymorphism, task-scoped regions, and post-quantum policy
enforcement; observational equivalence between refcounted Copy-on-Write (CoW) and deep-copy value
semantics; $O(1)$-symbol edit locality, epoch-pinned live hot-swap, and WASM/WGSL refinement. Because
`0 sorry` is necessary but insufficient, SAL pairs kernel-level axiom auditing (`sal-axiom-audit`)
and fresh `leanchecker --fresh` replay (with 5 adversarial negative probes, including a zero-axiom
`debug.skipKernelTC` proof of `False`) with **14 Quint models, 71 named invariants (70 in `InvAll`), and 33 planted
negative bugs**, plus a four-layer differential execution oracle (compiled `sal-lean-oracle`
answering 10,003 queries in 22 ms, Quint ITF trace replay, Decimal128/multi-target voting, and
metamorphic determinism). Validated across 96-core AWS burn-in Runs 1–4, this defense-in-depth stack
drove unique bugs from 43 (Run 1) to **0** across all 10 live execution targets in Run 4.

## 1. Introduction

Verification and incremental compilation fail for the same structural reason in mainstream languages:
non-local coupling. When an edit inside a function body can alter aliasing invariants across callers
or re-order file-level declarations, both compilers and theorem provers must re-analyze transitive
closures. SAL addresses both problems simultaneously through two orthogonal principles:
1. **Mutable Value Semantics (MVS) with disjoint field-path exclusivity** turns in-place mutation
   into locally reasoned value transformations, enabling zero-GC refcounted Copy-on-Write (CoW) and
   LLVM `noalias` without Rust `'a` lifetime syntax.
2. **Symbol-Addressed Compilation (SACE)** stores typed symbols and explicit contracts in a canonical
   graph rather than files, isolating contract-preserving body edits to a single symbol for both
   recompilation and live epoch-pinned hot-swap.

To ensure formal proofs do not drift from the compiler or silently rest on vacuous invariants, SAL
organizes assurance into three mutually reinforcing layers (Figure 1): unbounded Lean 4.36 theorems
verified by kernel replay, bounded Quint/Apalache state-machine models hardened by planted negative
bugs, and a four-layer execution oracle linking Lean, Quint ITF traces, and live multi-target
binaries.

```mermaid
flowchart TB
  lean_suites["20 Lean 4.36 Suites<br/>206 Files · 768 Theorems · 0 sorry"] --> axiom_gate["Axiom Audit + leanchecker --fresh<br/>Std3 Only · 5 Negative Probes"]
  quint_models["14 Quint State-Machine Models<br/>71 Invariants · 33 Planted Bugs"] --> apalache_bmc["Apalache BMC + Simulation<br/>1.12M Traces · 38/38 Depth Checks"]
  lean_suites --> lean_oracle["Compiled sal-lean-oracle<br/>BatchChecker · BatchPolicy · 10k/22ms"]
  quint_models --> itf_replay["Quint ITF Trace Replay<br/>quint_trace_replay.rs"]
  lean_oracle --> itf_replay
  sal_interp["Layer 1: sal-interp<br/>Checked AST Reference"] --> oracle_vote["4-Layer Differential Oracle<br/>Decimal128 · 10 Live Targets + LLVM/Lean"]
  lean_oracle --> oracle_vote
  meta_checks["Layer 4: Metamorphic &amp; Determinism<br/>128/128 Round-Trip · 8/8 SACE Order"] --> oracle_vote
  oracle_vote --> aws_burnin["96-Core AWS Burn-In (Run 4)<br/>0 Unique Bugs · 687.3M Concurrent Ops"]
```

## 2. Core Soundness, Effects, Linearity, and Phase 1 Extensions

### 2.1 Core Type, Effect, Secret, and Linear Obligation Metatheory

`proofs/SAL/CoreSoundness.lean` and `proofs/SAL/Safety.lean` formalize SAL's terminating first-order
expression core with explicit effect budgets, unit-tagged integers, linear `must` obligations, and
`Secret<T>` taint labels under typing judgment $\text{HasType}(B, \Gamma_{\text{in}}, e, \tau,
\Gamma_{\text{out}})$. Seven headline theorems establish end-to-end semantic invariants:
- **Progress, preservation, and effect containment:** `type_soundness` proves every well-typed
  expression evaluates to a valid value, valid store, and balanced obligation ledger;
  `effect_soundness` proves every emitted trace event lies within the declared `budget` $B$.
- **Host-independent purity:** `pure_determinism` proves that under an empty budget ($B = []$),
  `evalHost` returns identical values, stores, and ledgers across arbitrary host oracles
  $\text{host}_1, \text{host}_2$ and initial host states $h_1, h_2$, leaving both host states
  untouched (extended in `HostEvalProof.lean` and `HostReadProof.lean`).
- **Information flow and linear conservation:** `secret_sink_nonflow` proves no audited sink effect
  (`entry.effect.isSink = true`) ever receives a `Secret<T>` payload; `erasure_preserves_semantics`
  proves ghost types and labels erase without altering execution; and `linear_must_total_conservation`
  proves exact linear accounting for every obligation identifier $k$ whenever $\Gamma_{\text{out}}$
  has no live `must` bindings and $\tau$ is copyable:
  $$\text{count}(\text{consumed}, k) =
    \begin{cases}
      \text{Store.owns}(k, \sigma) & \text{if } k < L.\text{next} \\
      1 & \text{if } L.\text{next} \le k < L'.\text{next} \\
      0 & \text{otherwise}
    \end{cases}$$
- **Algorithmic checker equivalence:** `proofs/SAL/Check.lean` (`Check/Sound.lean`,
  `Check/Complete.lean`) proves `check_iff_hasType`, `compile_checked_sound`, and
  `compile_closed_sound`, linking the executable type/effect checker directly to declarative `HasType`.

### 2.2 Phase 1 Concurrency, Regions, Post-Quantum Crypto, and Arenas

`proofs/SAL/Phase1.lean` (8 files, 30 theorems) and `proofs/SAL/ChoiceAndArena.lean` (9 files, 27
theorems) extend the verified metatheory to SAL's Phase 1 language mechanisms:
- **Closures and structured cancellation (`ClosuresCancel.lean`, `CancelSafety.lean`):**
  `closure_capture_exclusivity` and `no_edit_alias` forbid aliased `edit` captures across concurrent
  or nested closures; `cancel_transit_outcome`, `cancel_leaves_no_orphan`, `no_double_consume`,
  `cancel_preserves_must_conservation`, and `must_unique_owner` guarantee that cancelling an in-flight
  structured task transfers or finalizes every linear `must` obligation exactly once.
- **Suspension and effect polymorphism (`SuspendPoly.lean`):** `non_suspending_never_suspends`
  proves functions lacking `may_suspend` never yield; `higher_order_effect_soundness` proves
  polymorphic higher-order functions propagate callback effect and suspension budgets soundly.
- **Task-scoped regions (`RegionsModel.lean`, `SymbolicRegions.lean`):** `region_non_escape` proves
  no region-allocated reference outlives its owning task scope (`ancestor_depth_le`,
  `shared_region_shallower`), while `collective_reclaim_safe` proves $O(1)$ bulk arena reclamation
  leaves no dangling pointers.
- **Secret scrubbing and post-quantum negotiation (`CryptoSecret.lean`):** `secret_scrubbed_on_drop`
  and `secret_scrubbed_on_reclaim` guarantee zeroization of `Secret<T>` storage on drop and region
  reclamation; `strict_policy_non_downgrade` and `hybrid_prefers_post_quantum` enforce
  `PostQuantumStrict` non-downgrade and hybrid ML-KEM/post-quantum preference.
- **Exhaustive `choice` and generational pools (`Choice/`):** `MatchProgress.lean:exhaustive_match_progress`
  justifies LLVM's `switch ... default unreachable` lowering; `PoolGuarantees.lean:pool_bounds_and_oom_atomicity`
  and `PoolSteps.lean:pool_generational_aba_safety` prove OOM atomicity and ABA-free 32-bit
  generation-indexed handles.

## 3. Mutable Value Semantics and Copy-on-Write Equivalence

SAL's memory model (`proofs/SAL/MvsMemory.lean` and 26 modules under `proofs/SAL/Mvs/`, including
`CowOwn*`, totaling 107 theorems) proves that value-semantic mutation can execute in-place with zero garbage collection and
zero `'a` lifetime annotations.

**Copy-on-Write Observational Simulation.** The formal model pairs a high-level deep-copy value
semantics $\Downarrow_{\text{val}}$ with a low-level reference-counted heap semantics
$\Downarrow_{\text{cow}}$. Let $\mathcal{R}(\sigma_{\text{val}}, \sigma_{\text{cow}})$ denote the
heap-abstraction relation mapping live refcounted cells to logical values. `Mvs/Simulation.lean:simulate`
and `MvsMemory.lean:mvs_cow_value_semantics` establish lockstep observational equivalence:
$$\mathcal{R}(\sigma_{\text{val}}, \sigma_{\text{cow}}) \;\wedge\;
  \langle e, \sigma_{\text{val}} \rangle \Downarrow_{\text{val}} \langle v, \sigma'_{\text{val}} \rangle
  \implies \exists \sigma'_{\text{cow}},\;
  \langle e, \sigma_{\text{cow}} \rangle \Downarrow_{\text{cow}} \langle v, \sigma'_{\text{cow}} \rangle
  \;\wedge\; \mathcal{R}(\sigma'_{\text{val}}, \sigma'_{\text{cow}})$$
`mvs_cow_inplace_or_clone` proves mutation overwrites uniquely owned buffers ($\text{rc} = 1$) in
place and clones shared buffers ($\text{rc} > 1$) before writing. Companion theorems
`mvs_no_aliasing`, `mvs_zero_gc_memory_safety`, and `closed_scope_frees_all` guarantee zero leaks at
scope exit, while `mvs_must_payload_conservation`, `mvs_must_cannot_drop`, `mvs_must_cannot_copy`,
and `mvs_must_unique_ref` prove linear `must` payloads always maintain $\text{rc} = 1$.

**Disjoint Field-Path Exclusivity and `noalias`.** Instead of borrow lifetimes, SAL checks call
arguments via structural field-path prefix disjointness. Two accesses $(m_1, p_1)$ and $(m_2, p_2)$
conflict iff at least one is mutating (`edit` or `take`) and one path is a prefix of the other:
$$\text{conflict}\big((m_1, p_1), (m_2, p_2)\big) \iff
  (m_1 \neq \texttt{read} \vee m_2 \neq \texttt{read}) \;\wedge\;
  (p_1 \preceq p_2 \vee p_2 \preceq p_1)$$
`Mvs/Exclusivity.lean:{exclusive_pairwise,WellTyped.exclusive,isolate_frame}` and
`Mvs/Isolation.lean:{Accounts.isolate,Accounts.edit}` prove disjoint paths frame independent storage,
and `Oracle/BatchCheckerProofs.lean` proves exact decidable conformance for the executable oracle:

| Call Argument Pair | Verdict | Machine-Checked Theorem (`Oracle/BatchCheckerProofs.lean`) |
| --- | --- | --- |
| `edit s.a`, `edit s.b` (sibling fields) | **Accepted** | `mvs_disjoint_accepts_siblings` (`sibling_paths_disjoint`) |
| `read s.a`, `edit s.a.x` (prefix overlap) | **Rejected** (`aliasConflict`) | `mvs_rejects_prefix_overlap` |
| `take s`, `read s.a` (root move vs. field) | **Rejected** (`aliasConflict`) | `mvs_take_conflicts_with_sibling_field` |
| `take s.a` (partial dotted move) | **Rejected** (`partialMove`) | `mvs_take_dotted_invalid` |

This static exclusivity invariant directly justifies emitting LLVM `noalias` and `readonly` on
aggregate parameters in pure SAL kernels without lifetime annotations.

## 4. Symbol-Addressed Locality, Hot-Swap, and WASM/GPU Refinement

**SACE $O(1)$ Edit Locality and Compiler Complexity.** `proofs/SAL/SaceLocality.lean` (9 files in
`Sace/`, 29 theorems) and `proofs/SAL/CompilerComplexity.lean` (6 files in `Complexity/`, 20
theorems) formalize SAL's symbol-addressed store and reverse caller index. Let $\mathcal{G}$ be a
symbol graph with reverse index $\text{Callers}(s)$ maintained incrementally (`Sace/IndexMaint.lean:applyEdit_preserves_indexExact`).
When an edit modifies symbol $s$ without changing its contract signature, `Sace/Locality.lean` proves:
$$|\text{WorkSet}(\mathcal{G}, s)| = 1 \quad (\texttt{body\_edit\_locality\_o1},\;
  \texttt{applyEdit\_body\_locality\_o1})$$
When a contract changes, `contract_edit_exact_impact` bounds recompilation precisely to
$\{s\} \cup \text{Callers}(s)$ (`Sace/Impact.lean:impact_planning_bound`). Globally,
`incremental_implies_global_soundness`, `Sace/Artifacts.lean:incremental_artifacts_eq_full`, and
`Sace/Order.lean:order_independence` prove incremental builds match clean builds regardless of
symbol insertion order. `CompilerComplexity.lean` elevates this to explicit cost bounds:
`body_edit_single_symbol_linear` proves a body edit costs $O(|s|)$ work, and
`cache_hit_zero_compile_work` proves unchanged subgraphs perform zero compilation work.

**Epoch-Pinned Live Hot-Swap and Unified Inter-Symbol Soundness.** Three suites—`proofs/SAL/HotSwap/`
(10 files, 31 theorems), `proofs/SAL/Calls/` (23 files, 83 theorems), and
`proofs/SAL/Unified/` (18 files, 56 theorems)—unify SACE edits with live runtime code replacement.
Active call frames pin their executing code epoch (`Calls/PinLemmas.lean`); a contract-preserving
body edit stages a new page (`stageSwap`), commits the dispatch swing atomically in $O(1)$
(`tryCommitStagedSwap`, `HotSwap/SwapProof.lean:hotswap_o1_contract_preserving`), and permits
reclamation of page $p_{\text{old}}$ only under the epoch-safety guard:
$$\text{canRetire}(p_{\text{old}}) \iff
  p_{\text{old}} \notin \text{range}(\text{dispatch}) \;\wedge\; \text{pins}(p_{\text{old}}) = 0$$

```mermaid
flowchart LR
  edit_sym["SACE Body Edit<br/>Same ABI Contract"] --> stage_pg["stageSwap(p_new)<br/>Verify ABI &amp; Capacity"]
  stage_pg -->|"ABI mismatch / OOM"| abort_rb["Atomic Rollback<br/>unified_contract_edit_rollback"]
  stage_pg -->|"Valid"| commit_sw["tryCommitStagedSwap<br/>O(1) Dispatch -> p_new"]
  commit_sw --> active_pin["In-Flight Calls on p_old<br/>Epoch pins(p_old) > 0"]
  active_pin -->|"finishCall drops pins to 0"| retire_pg["retireCode(p_old)<br/>Safe Page Reclamation"]
```

Premature retirement is provably rejected (`HotSwap/RetireProof.lean:retireCode_premature_of_pinned`,
`HotSwap/Safety.lean:{hotswap_epoch_code_safety,hotswap_must_conservation}`). `Calls/Soundness.lean`
(`inter_symbol_call_sound`) and `Calls/HotSwapBridge.lean` (`hotswap_preserves_caller_soundness`)
compose cross-symbol calls with linear `must` transfer (`Calls/MustTransfer.lean`), while
`UnifiedSoundness.lean` proves `unified_body_edit_hotswap_sound`,
`unified_contract_edit_rollback_and_impact`, and `unified_execute_and_retire_sound`.

**WASM Codegen Refinement and GPU Shader Safety.** `proofs/SAL/CodegenRefinement.lean` (7 files, 11
theorems) proves forward simulation from erased SAL evaluation to a modeled WebAssembly stack
machine: `wasm_refines_evalErased`, `wasm_sp_conservation`, `wasm_stack_discipline`, and
`checked_source_to_wasm_sound`. For WebGPU compute shaders, `proofs/SAL/GpuShader.lean` (3 files, 11
theorems) proves `gpu_shader_zero_alloc`, `gpu_shader_race_free_lanes`,
`gpu_shader_terminating_call_depth` (acyclic rank-bounded call graph, `gpu_shader_no_self_recursion`),
and `gpu_shader_deterministic`.

## 5. Kernel-Level Axiom Auditing and Planted-Bug Model Checking

### 5.1 Why `0 sorry` Is Insufficient: Axiom Auditing and `leanchecker --fresh`

Text-based `grep sorry` checks fail against subtle soundness holes in Lean 4: tactics such as
`native_decide` and `bv_decide` inject `Lean.ofReduceBool` / `Lean.trustCompiler` without writing
`sorry`, cached `.olean` axiom summaries can lag, and an elaborator metaprogram using
`set_option debug.skipKernelTC true` can insert an ill-typed proof of `False` that reports **zero**
axioms under `#print axioms`:

```lean
-- Negative probe in burnin/lean_kernel_check.sh (compiles with 0 axioms, rejected by leanchecker)
set_option debug.skipKernelTC true in
run_meta addDecl (.thmDecl { name := `SALKernelProbe.probe, levelParams := [],
  type := mkConst ``False, value := mkConst ``True.intro })
theorem SALKernelProbe.falseProof : False := SALKernelProbe.probe
```

SAL defeats all three vectors in `burnin/lean_verify.sh` and `burnin/lean_kernel_check.sh`:
1. **Direct body-walking axiom audit (`proofs/SAL/AxiomAudit.lean`):** `lake exe sal-axiom-audit`
   ignores `.olean` axiom summaries and transitively walks the raw `type` and `value` expressions of
   every declaration under `SAL` (8,663 declarations across 188 audited `SAL.*` modules and 476
   `lake` jobs; up from 7,736 declarations / 169 modules in the Run 4 snapshot), failing if any axiom leaves $\{\texttt{propext}, \texttt{Classical.choice},
   \texttt{Quot.sound}\}$. Every run self-tests against **4 compiled negative probes** (`NativeDecide`,
   `BvDecide`, `Sorry`, `CustomAxiom`) and fails if any probe is not rejected with `AXIOM_AUDIT FAIL`.
2. **Independent fresh kernel replay (`burnin/lean_kernel_check.sh`):** Aggregates all SAL modules
   into `SALKernelAll.lean` and replays `Init`, `Std`, and all of `SAL` (plus every `lean_exe` root)
   through `leanchecker --fresh`. The **5th negative probe** (`SkipKernelTC.lean` above) must be
   rejected by both the forbidden-token scanner and `leanchecker` with
   `(kernel) declaration type mismatch`.

### 5.2 Fourteen Quint Models, 71 Named Invariants, and 33 Planted Negative Bugs

Formal state-machine specs are prone to vacuous invariants that pass only because transitions are
over-constrained. `models/check.sh` therefore enforces a **planted-bug contract**: every one of
SAL's 14 Quint models pairs its safety invariants with concrete mutated bug modules (`*_bug.qnt`)
that break one specific guard and must trigger `error: Invariant violated` with the exact expected
`❌ Inv*` counterexample trace.

| # | Quint Model (`models/*.qnt`) | Invs | Planted Bugs (`models/check.sh`) | Key Broken Safety Invariants Caught |
| --- | --- | --- | --- | --- |
| 1 | `sal_allocator_budget.qnt` | 7 | 2 (`budget_bug`, `alias_bug`) | `InvZeroLeaksAtTopLevel`, `InvExactRefcounts`, `InvNoAliasedEdit` |
| 2 | `sal_capability_sandbox.qnt` | 4 | 1 (`sandbox_bug`) | `InvLinearTokenNoReplay` (+ `InvPureIsolation`, `InvSecretNonFlow`) |
| 3 | `sal_hotswap.qnt` | 9 | 3 (`bug`, `rollback_bug`, `pin_bug`) | `InvNoCodeUseAfterFree`, `InvStagedRollbackClean`, `InvEpochPinsExact` |
| 4 | `sal_dst_interleaving.qnt` | 5 | 1 (`interleaving_bug`) | `InvNoDuplicateExecution` (+ `InvMustNoDoubleSpend`, `InvMonotonicClock`) |
| 5 | `sal_compiler_scheduler.qnt` | 5 | 3 (`stale_bug`, `cycle_bug`, `dupwork_bug`) | `InvNoStalePublishedArtifact`, `InvCycleSafeNoDeadlock`, `InvZeroDuplicateWorkOnCacheHit` |
| 6 | `sal_decimal_scope.qnt` | 4 | 1 (`scope_bug`) | `InvNoUseAfterFree`, `InvEditParamPreserved` |
| 7 | `sal_gpu_shader.qnt` | 4 | 1 (`shader_bug`) | `InvNoOutOfBoundsAccess` (+ `InvNoWriteRace`, `InvBoundedFuel`) |
| 8 | `sal_closures_regions.qnt` | 6 | 6 (`alias`, `cancel_must`, `suspend_poly`, `effect_poly`, `region_escape`, `region_reclaim`) | `InvCaptureExclusivity`, `InvMustConservation`, `InvNonSuspendingNeverSuspends`, `InvEffectPolymorphism`, `InvRegionNonEscape`, `InvCollectiveReclaim` |
| 9 | `sal_crypto_policy.qnt` | 3 | 3 (`downgrade`, `nonce`, `keyring`) | `InvStrictNoDowngrade`, `InvNonceSingleUse`, `InvKeyRingAtomic` |
| 10 | `sal_proof_cache.qnt` | 4 | 5 (`stale`, `callee`, `export`, `desync`, `forgery`) | `InvNoStaleProof`, `InvElidedRequiresHold`, `InvNoDesyncedVerdict`, `InvNoForgedProof` |
| 11 | `sal_container_slots.qnt` | 5 | 1 (`bug`) | `InvRefcountConservation` (+ `InvExactWordCount`, `InvNoUseAfterFree`, `InvNoLeakedChild`, `InvBufferRc`) |
| 12 | `sal_direct_own.qnt` | 6 | 2 (`bug`, `noop_bug`) | `InvExclusiveUnique` (+ `InvInPlaceExclusive`, `InvDirectFreeExclusive`, `InvNoDoubleFree`, `InvExactRefcounts`) |
| 13 | `sal_cow_own.qnt` | 6 | 3 (`inplace_bug`, `kidrc_bug`, `secret_bug`) | `InvInPlaceUnique`, `InvExactRefcounts`, `InvSecretKept` (+ `InvIsolation`, `InvSecretScrubbed`) |
| 14 | `sal_itf_vault.qnt` | 3 (2 in `InvAll`) | 1 (`overdraft_bug`) | `InvNoOverdraft` (+ `InvTotalMatchesSlots`, `InvTotalFitsInt32`) |
| | **Total** | **71 (70 in `InvAll`)** | **33 nondeterministic planted bugs** | **All 14 models + 33/33 bugs verified; 38/38 Apalache depth checks (`NoError`)** |

**BMC Encoding Lesson.** Under Apalache symbolic model checking (`burnin/quint_burnin.sh`), dynamic
`.indices()` calls and maps nested inside map keys caused >35-minute solver timeouts on
`sal_allocator_budget` (depth 5) and `sal_compiler_scheduler` (depth 4). Rewriting those encodings
in `models/bmc/` and checking invariants in parallel dropped solving time from **>35 minutes to
28–76 s**, yielding `NoError` across all 38/38 Phase 0 named-invariant depth checks and 1.12M
simulation traces.

## 6. Four-Layer Differential Execution Oracles and Empirical Burn-In

Proofs over formal models cannot catch codegen bugs in Rust emitters or platform ABIs. SAL bridges
models and binaries through a four-layer execution oracle (`docs/explanation/FORMAL_VERIFICATION.md`):
1. **Checked AST Reference (`crates/sal-burnin/src/sal_interp.rs`):** Evaluates type-checked SAL
   directly as the ground-truth operational baseline for compiled execution and fault parity.
2. **Compiled Lean Executable Oracle (`proofs/SAL/BatchOracleMain.lean`):** Compiles Lean's numeric,
   Decimal128, generational pool, and static checker models (`BatchChecker`, `BatchMust`,
   `BatchFlow`, `BatchPolicy`, `BatchClosures`, `BatchLedger`, `BatchSuspend`) into native binary
   `sal-lean-oracle`, answering **10,003 queries in 22 ms**. Crucially,
   `crates/sal-burnin/tests/quint_trace_replay.rs` parses live Quint ITF traces from
   `sal_closures_regions.qnt` and `sal_crypto_policy.qnt`—including planted bug counterexamples—and
   replays them directly against `sal-lean-oracle`, binding the Quint and Lean semantics together.
3. **Independent Decimal128 and Multi-Target Voting:** Cross-checks exact decimal arithmetic against
   Python's independent Decimal128 implementation (`sal_interp_oracle.rs`) and runs differential
   parity across SAL's 10 runtime/host/device targets (`TargetId` in `crates/sal-mir/src/targets.rs`:
   Cranelift JIT, Cranelift AOT, WASM, C11, Rust, Swift 6, Kotlin/JVM, JS/V8, IEC 61131-3 ST, and
   WGSL) alongside the LLVM, Lean 4, Quint (`EmitTarget::Quint`), and GLSL ES 3.00 (`glsl.rs`) backends/extractors.
4. **Metamorphic and Determinism Oracles (`metamorphic.rs`, `quality_suites/roundtrip.rs`):**
   Checks algebraic equivalences, formatter round trips (**128/128** with execution parity), and
   SACE insertion-order determinism (**8/8** emitted artifacts byte-identical under reversed order).

**96-Core AWS Burn-In Runs 1–4 (`c8id.24xlarge`, 96 vCPU, 192 GB RAM).** Executing
`burnin/run_bigbox.sh` drove defects from **43 bug entries** (Run 1) and **11** (Wave 5) to
**`unique_bugs: 0`** in Run 4 (commit `2c93bfc`, 20m 34s, ~$1.82):

| Run 4 Workload | Volume Executed | Observed Result |
| --- | --- | --- |
| Concurrent runtime & hostile inputs | **687,291,018** concurrent ops · **20,295,547** hostile parser/IR inputs | 0 races, 0 leaks, 0 crashes |
| Decimal128 & native execution | **1,629,936** Decimal128 · **142,296** JIT · **92,386** WASM · **5,049** AOT | 0 bugs, full oracle parity |
| Host emitters (C11, Rust, Swift, Kotlin, JS) | **4,380** each (C11/Rust/Swift 6) · **2,192** Kotlin · **2,019** JS/V8 | 0 bugs across live toolchains |
| Device targets (WGSL Vulkan, PLC ST) | **12,936/12,936** LavaPipe WGSL · **842/842** `iec2c` PLC binaries | 0 bugs, `SAL_FAULT` parity |
| 50k-symbol SACE graph stress | **34,541** edits on 50,000-symbol SACE graphs | **35.9 ms p50**, **65.6 ms p99**, 0 bugs |

Four empirical lessons emerged: (i) large-RAM ASLR exposed an x86-64 Cranelift 32-bit relocation
overflow invisible on laptops; (ii) live third-party toolchains (`naga`, `matiec`/`iec2c`, `kotlinc`,
`swiftc`, GCC) exposed target faults such as Kotlin's `Long.MIN_VALUE` and PLC `END_STRUCT;`;
(iii) widening *what* the oracle checks (formatter round trips, SACE ordering, fault parity) caught
silent failures in seconds after >30,000 happy-path runs missed them; and (iv) random fuzzing
saturated in 30–120 s (~10 min on 96 cores was the practical sweet spot), making blind three-stage
red-team review and oracle expansion far higher-yield than multi-hour fuzzing.

## 7. TCB, Threats to Validity, Theorem Inventory, and Related Work

### 7.1 TCB, Model-to-Implementation Gap, and Threats to Validity

| Assurance Layer | What It Guarantees | Remaining Gap / Unverified TCB |
| --- | --- | --- |
| **Lean 4.36 Metatheory** (`206 files / 768 thms`) | Unbounded semantic properties under model hypotheses; replayed by `leanchecker --fresh` | Model-to-Rust gap; Lean 4.36 kernel & `leanchecker` binary |
| **Executable Bridges** (`sal-lean-oracle`, `quint_trace_replay`) | Differential conformance of Rust checkers & Quint ITF traces against compiled Lean models | Finite sampled queries/traces; does not exhaust all Rust control paths |
| **Quint + Apalache BMC** (`14 models / 71 invs / 33 bugs`) | State-machine safety at configured BMC depths (4–6) and 1.12M traces; non-vacuity via planted bugs | Bounded depth & finite domain encodings (`models/bmc/`) |
| **4-Layer Oracle & AWS Run 4** (`0 bugs`, 10 live targets) | End-to-end execution parity across live toolchains on tested Phase 0 core | Untested inputs, Phase 1+ live runtimes, external compilers (`rustc`/LLVM/Cranelift) |

SAL narrows—without claiming to erase—the model-to-implementation gap via `lean_checker_oracle.rs`,
`p113_lean_checker_parity.rs`, `quint_trace_replay.rs`, and `SAL.Extract.RtBridge`.

### 7.2 Complete 20-Suite Lean 4.36 Theorem Inventory (`206 Files / 768 Theorems`)

| Verification Suite Group (`proofs/SAL/...`) | Files | Theorems | Headline Kernel-Checked Results (`0 sorry`, Std3 Axioms) |
| --- | ---: | ---: | --- |
| Core Semantics & Safety (`CoreSoundness`, `Safety`, `Host*`) | 15 | 47 | `type_soundness`, `effect_soundness`, `pure_determinism`, `secret_sink_nonflow`, `linear_must_total_conservation` |
| Algorithmic Type/Effect Checker (`Check/`) | 7 | 13 | `check_iff_hasType`, `compile_checked_sound`, `compile_closed_sound` |
| Mutable Value Semantics & CoW (`MvsMemory`, `Mvs/`) | 27 | 107 | `simulate`, `mvs_cow_value_semantics`, `mvs_zero_gc_memory_safety`, `exclusive_pairwise`, `CowOwn*` |
| SACE Locality & Complexity (`Sace/`, `Complexity/`) | 17 | 49 | `body_edit_locality_o1`, `contract_edit_exact_impact`, `order_independence`, `body_edit_single_symbol_linear` |
| Exhaustive `choice` & Gen. Pool (`ChoiceAndArena`, `Choice/`) | 9 | 27 | `exhaustive_match_progress`, `pool_bounds_and_oom_atomicity`, `pool_generational_aba_safety` |
| WASM Codegen Refinement (`CodegenRefinement`, `Codegen/`) | 7 | 11 | `wasm_refines_evalErased`, `wasm_sp_conservation`, `checked_source_to_wasm_sound` |
| Hot-Swap, Inter-Symbol Calls & Unified (`HotSwap`, `Calls`, `Unified`) | 54 | 170 | `hotswap_epoch_code_safety`, `inter_symbol_call_sound`, `unified_body_edit_hotswap_sound` |
| Numeric & Decimal128 Semantics (`Numeric/`) | 9 | 60 | Exact 8-width checked arithmetic, narrowing casts, and Decimal128 operational laws |
| WGSL GPU Shader Safety (`GpuShader*`) | 3 | 11 | `gpu_shader_zero_alloc`, `gpu_shader_race_free_lanes`, `gpu_shader_terminating_call_depth` |
| Phase 1 Extensions (`Phase1/`) | 8 | 30 | `closure_capture_exclusivity`, `cancel_leaves_no_orphan`, `non_suspending_never_suspends`, `region_non_escape`, `secret_scrubbed_on_drop` |
| Lean Extraction Prelude & Bridge (`Extract/Rt*`) | 25 | 162 | 8-width `SalRt` ↔ `SAL.Numeric` ops, 56 casts, plus `Decimal`, `Seq`, and `OwnAdt` bridges |
| `sal prove` Soundness (`Prove/`) | 7 | 22 | `tier0_sound`, `enc_correct`, `vc_sound`, `elide_sound`, `lookup_sound`, `calleeBodyFree_sound` |
| Executable Batch Oracle & Audit (`Oracle/`, `AxiomAudit`, `SAL`) | 18 | 59 | `mvs_disjoint_accepts_siblings`, `captureCheck_sound`, `ledgerRun_conserved`, `policyList_strict_non_downgrade` |
| **Total (20 root imports in `proofs/SAL.lean`)** | **206** | **768** | **188 audited `SAL.*` modules, 8,663 decls, 476 lake jobs; 0 `sorry`, 5 probes rejected** |

### 7.3 Related Work

| System | Memory / Aliasing Model | Code Organization | Formal Verification Strategy |
| --- | --- | --- | --- |
| **Hylo (Val)** | Mutable Value Semantics (`let`/`inout`/`sink`) | File/module-based | Informal / surface-level semantics |
| **RustBelt / Stacked Borrows** | Shared/mutable refs + `unsafe` interiors | File/crate-based | Iris/Coq semantic soundness of Rust & Miri |
| **Unison** | Pure functional (GC) | Content-addressed AST hashes | Static typing; no verified systems hot-swap |
| **IronFleet** | Managed C# / Dafny verification | File-based | TLA-style refinement + Dafny/Z3 proofs |
| **TLA+ / Apalache** | Protocol-level state machines | Specification modules | Symbolic BMC / TLC; separate from compiler |
| **SAL (this work)** | **Verified MVS + CoW (`MvsMemory.lean`)** | **SACE symbol graph + epoch hot-swap** | **768 Lean 4 thms + 14 Quint (33 bugs) + 4-layer oracle** |

**Hylo** pioneered practical MVS projections to avoid borrow-checker lifetimes; SAL adds a
machine-checked CoW observational simulation (`MvsMemory.lean`), linear `must` conservation across
structured cancellation, and proof-carrying LLVM elision. **RustBelt** and **Stacked Borrows**
formalize Rust's reference aliasing and `unsafe` interiors in Iris/Coq; SAL forbids shared mutable
pointers and `unsafe` in its core, yielding simpler disjoint-path proofs and direct `noalias`
emission. **Unison** introduced content-addressed codebases; SACE adapts symbol-addressed
compilation to systems code with contract-boundary locality (`body_edit_locality_o1`) and
epoch-pinned hot-swap (`UnifiedSoundness.lean`). **IronFleet** and **TLA+/Apalache** established
state-machine refinement and symbolic BMC; SAL pairs Quint/Apalache with mandatory planted negative
bugs (33/33 caught) and direct Quint ITF trace replay against its compiled Lean 4 oracle.
