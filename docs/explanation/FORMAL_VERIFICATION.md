<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Formal Verification in SAL

SAL verifies both its **language & runtime core** and **user programs** through a **5-layer verification architecture**:

1. **Lean 4.36 metatheory & full kernel replay gate** — machine-checked semantics and prover soundness.
2. **Quint & Apalache planted-bug model checking** — concurrency, memory, crypto, proof-cache, and ITF replay state machines.
3. **Native `law` property testing (`sal-prop` / `sal test`)** — exhaustive small-domain checks, `requires`-guided and boundary-biased fuzzing, and a 5 ms prover pre-filter.
4. **Multi-tier program proving (`sal prove` + `FIR` 3.3 + Lean extraction)** — `WideInt` intervals → dual-solver SMT with sequence & refinement encoding and concrete replay → Lean 4.36 kernel theorems.
5. **Authenticated proof cache, shared proof seam & Fast-Path Firewall** — HMAC-SHA256 signed `ProvedFacts` consumed via `crates/sal-mir/src/elide/` across all 10 targets only under `--release` / `--size` / `--proofs`.

For hands-on commands, see the [Proving and Testing Guide](../guides/PROVING_AND_TESTING.md). For deep formal and empirical treatments, see [Proof-Carrying Compilation](../papers/PROOF_CARRYING_COMPILATION.md) and [Verified Core and SACE](../papers/VERIFIED_CORE_AND_SACE.md). For how certified proofs translate into faster machine code, see [Safety Drives Speed](SAFETY_DRIVES_SPEED.md).
## 1. Lean 4.36 Metatheory & Kernel Replay Gate

SAL's formal semantics live in **20 top-level suites, 206 `.lean` files, and 768 proved `theorem`s** (**188 audited `SAL.*` modules, 8,663 declarations, 476 lake jobs**; [`proofs/SAL.lean`](../../proofs/SAL.lean)). Suites cover core type soundness, MVS copy-on-write memory (`CowOwn*`), SACE locality, choice/arena layout, WASM codegen refinement, epoch hot-swap, compiler complexity, host evaluation and reads, exact numeric semantics (`DecimalConverse`/`DecimalIff`), inter-symbol calls, GPU shaders, Phase 1 concurrency and crypto, Lean runtime extraction (`SAL.Extract.Rt` including `Rt/List`, and `RtBridge` including `RtBridge/Seq` and `RtBridge/OwnAdt`), and prover soundness (`SAL.Prove.*`).

- **Zero shortcuts:** Every theorem compiles with **0 `sorry`, 0 `admit`, and 0 custom axioms**, depending strictly on Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`.
- **Direct-body axiom audit:** `lake exe sal-axiom-audit` ([`proofs/SAL/AxiomAudit.lean`](../../proofs/SAL/AxiomAudit.lean)) walks the raw type and value expression of every audited declaration transitively instead of consulting `.olean` summaries.
- **4 planted axiom probes:** [`burnin/lean_verify.sh`](../../burnin/lean_verify.sh) compiles and audits four external probes (`native_decide`, `bv_decide`, `sorry`, and a custom `axiom`), failing the gate unless all four are rejected.
- **Full kernel replay + `skipKernelTC` probe:** [`burnin/lean_kernel_check.sh`](../../burnin/lean_kernel_check.sh) replays every SAL `.olean` module sequentially through `leanchecker --fresh`, and self-tests against a planted zero-axiom `debug.skipKernelTC` proof of `False` that both the forbidden-token scanner and `leanchecker` must reject.
- **Executable specification oracle:** `lake exe sal-oracle` ([`proofs/SAL/BatchOracleMain.lean`](../../proofs/SAL/BatchOracleMain.lean)) evaluates compiled Lean semantics directly against Rust execution (answering 10,003 batch queries in 22 ms).
## 2. Quint & Apalache Planted-Bug Model Checking

Protocol and state-machine invariants are checked across **14 Quint models, 71 named invariants (70 in `InvAll`), and 33 nondeterministic planted negative bugs** across **88 `.qnt` files** ([`models/check.sh`](../../models/check.sh)):

| Domain | Models | Planted negative bugs |
| --- | --- | --- |
| Core runtime & compiler (7 models) | Allocator budgets, capability sandbox, epoch hot-swap, multi-actor DST interleaving, parallel compiler/cache scheduler, Decimal128 frame scoping, WGSL GPU shaders | 12 (leaks, alias edits, token replay, code UAF, stale cache, deadlock, duplicate work, decimal UAF, GPU OOB) |
| Closures & task-scoped regions | `sal_closures_regions.qnt` (captures, cancellation, `may_suspend`, regions) | 6 (`InvCaptureExclusivity`, `InvMustConservation`, `InvNonSuspendingNeverSuspends`, `InvEffectPolymorphism`, `InvRegionNonEscape`, `InvCollectiveReclaim`) |
| Post-quantum cryptography | `sal_crypto_policy.qnt` (`CryptoPolicy`, `KeyRing`, `EphemeralNonce`) | 3 (`InvStrictNoDowngrade`, `InvNonceSingleUse`, `InvKeyRingAtomic`) |
| Proof pipeline & elision | `sal_proof_cache.qnt` (proof cache, check elision, solver protocol) | 5 (stale key, omitted callee hash, exported `requires` elision, solver desync, forged cache entry) |
| Multi-word container slots | `sal_container_slots.qnt` (child-handle ownership & refcount conservation) | 1 (`InvRefcountConservation`) |
| Direct ownership & uniqueness | `sal_direct_own.qnt` (exclusive unique ownership) | 2 (`InvExclusiveUnique` — leak & noop) |
| Copy-on-write `Own<T>` | `sal_cow_own.qnt` (`O(1)` clone, `rc == 1` in-place mutation, child refcounts, secrets) | 3 (`InvInPlaceUnique`, `InvExactRefcounts`, `InvSecretKept`) |
| ITF trace replay vault | `sal_itf_vault.qnt` (Quint-to-SAL trace replay) | 1 (`InvNoOverdraft`) |

Every planted bug must actively violate its expected invariant under simulation (`run_bug`), proving that no invariant is vacuous. Apalache bounded model checking ([`burnin/quint_burnin.sh`](../../burnin/quint_burnin.sh)) exhaustively explores state spaces up to configured depths. SAL also bridges models and executable code via `sal emit quint` and `sal test --replay <trace.itf.json>`, which replays Quint/Apalache ITF traces directly against SAL functions.
## 3. Native `law` Property Testing (`sal-prop` / `sal test`)

First-class `law` declarations execute directly on the native JIT via `sal-prop` (`crates/sal-prop/`) and `sal test`:

- **Exhaustive small-domain enumeration:** Small domains (`Bool`, `Int8`/`UInt8`, compact enums and records) are enumerated exhaustively up to `--exhaustive-limit`.
- **Boundary-biased `SplitMix64` sampling:** Larger domains draw deterministic cases (`--prop-cases`) biased toward `0`, `±1`, width extrema, and edge lengths.
- **`requires`-guided `law` sampling:** `crates/sal-cli/src/test_guided.rs` steers input generation using `requires` preconditions so `law` tests focus their budget on valid states rather than discarded inputs.
- **Site-preserving shrinking & regression replay:** Counterexamples shrink while preserving the exact failing obligation site and persist in a regression replay cache (`crates/sal-prop/src/regressions.rs`).
- **5 ms pre-filter & soundness tripwire:** Inside `sal prove`, `sal-prop` runs a 5 ms pre-filter (`crates/sal-prove/src/prefilter.rs`) that refutes broken laws or contracts immediately before invoking SMT or Lean. If any concrete execution ever traps a site marked proved, `sal prove` records a soundness error and disables check elision.
## 4. Multi-Tier Program Proving (`sal prove` + `FIR` 3.3 + Lean Extraction)

Pure `effects none` functions and `law`s lower through canonical **`FIR` 3.3** (`crates/sal-mir/src/fir/` — covering 3.1 `Decimal128`/`sliceSet`, 3.2 `List`/`Bytes`/`String`, and 3.3 copy-on-write `Own<T>` recursive ADTs lowered to Lean `inductive` types + `OwnAdt.lean`) into one ordered list of obligation sites (`SiteId` — arithmetic overflow, casts, division/remainder, shift/rotate counts, array/slice bounds, `requires`, and `ensures`). `sal prove` (`crates/sal-prove/`) cascades obligations across three tiers:

1. **Tier 0 — `WideInt` interval prover:**
   - Fast in-process interval and known-bits engine (`tier0.rs`, `tier0_iv.rs`), formalized in [`proofs/SAL/Prove/Interval.lean`](../../proofs/SAL/Prove/Interval.lean).
2. **Tier 1 — Persistent SMT worker pool (`bitwuzla` / `z3` / `--solver=cross`):**
   - Encodes obligations — including sequence operations (`crates/sal-prove/src/smt/encode_seq.rs`) and refinement predicates — into bit-exact `QF_ABV` and `QF_LIA` (`crates/sal-prove/src/smt/`), guarded by an encoder differential check (`smt/diffcheck.rs`).
   - Every solver counterexample undergoes **mandatory concrete replay** on both the `FIR` interpreter and native JIT (`replay.rs`).
   - VC generation soundness is proved in [`proofs/SAL/Prove/SmtVcSoundness.lean`](../../proofs/SAL/Prove/SmtVcSoundness.lean).
3. **Tier 2 — Lean 4.36 kernel extraction (`sal prove --lean` / `sal emit lean --prove`):**
   - Slices each obligation's `FIR` against the verified runtime (`SalRt` / `RtBridge`, `sal_ok` / `sal_bits`, `RtBridge/Seq`, `RtBridge/OwnAdt`).
   - Synthesizes inductive `for`-loop invariants via Houdini base/step pruning (`crates/sal-emit/src/emit/lean_goal_loop.rs`) and composes cross-function contracts modularly.
   - Judges every theorem in the isolated `«$SalProof»` namespace via `(← getEnv).toKernelEnv` and `collectAxioms` (`crates/sal-cli/src/lean_check.rs`), rejecting timed-out elaborations and non-standard axioms.
## 5. Authenticated Proof Cache & Fail-Closed `ProvedFacts`

- **Split shallow/deep HMAC-SHA256 proof cache:** `crates/sal-prove/src/cache/` caches verdicts keyed by canonical `FIR` hashes of the target function and all transitive callees plus prover build identity. Cache lookup soundness and negative counterexamples (`contractOnlyKey_unsound`) are proved in [`proofs/SAL/Prove/ProofCacheSoundness.lean`](../../proofs/SAL/Prove/ProofCacheSoundness.lean) and model-checked in `models/sal_proof_cache.qnt`.
- **Signed `sal-proved-facts/1` artifacts:** `sal prove --lean --emit-facts <path>` writes canonical per-site certificates (`crates/sal-mir/src/facts.rs`) authenticated with a domain-separated HMAC-SHA256 (`SAL-FACTS-MAC `, `crates/sal-prove/src/facts_sig.rs`).
- **Shared proof seam across all 10 targets:** `crates/sal-mir/src/elide/` (`mod.rs`, `contracts.rs`, `body.rs`, `total.rs`) validates the MAC, prover build ID, recomputed transitive `FIR` hash, and exact `SiteId`/`SiteKind` walk once in `SAL-MIR` before feeding **all 10 targets** (LLVM, Cranelift JIT/AOT, WASM/web, C11, Rust, Swift 6, Kotlin, ES2022 JS, PLC ST, WGSL; [`proofs/SAL/Prove/CheckElisionSoundness.lean`](../../proofs/SAL/Prove/CheckElisionSoundness.lean)). Functions whose obligations are all certified earn `ProofLink::is_total`, enabling proved-total `abort` elimination. Any edit, tampering, or alignment mismatch fails closed and retains every runtime trap.
- **Fast-Path Firewall:** Proof consumption and Wave 4 release thinning run strictly behind `ThinProfile::thins()` (`--release` / `--size` / `--proofs`, enforced by `crates/sal-cli/tests/ci_budgets.rs`), keeping `sal check`, `sal run`, `sal test`, and dev builds free of optimizer overhead.
## Differential Oracles & Burn-In Evidence

### Four layers compare execution

| Layer | Oracle & verification scope |
| --- | --- |
| 1 · Checked AST | `sal-interp` evaluates checked programs directly as the reference oracle ([`sal_interp.rs`](../../crates/sal-burnin/src/sal_interp.rs)). |
| 2 · Executable specification | Compiled Lean batch oracle cross-checks supported operations ([`BatchOracleMain.lean`](../../proofs/SAL/BatchOracleMain.lean)). |
| 3 · Independent arithmetic & targets | Python Decimal128 reference arithmetic and parity voting across all 10 live target paths ([`cross_target_parity.rs`](../../crates/sal-burnin/tests/cross_target_parity.rs)). |
| 4 · Metamorphic & reproducibility | SACE insertion-order determinism (8/8 byte-identical targets), metamorphic transforms, and formatter round-trip parity ([`roundtrip.rs`](../../crates/sal-burnin/src/quality_suites/roundtrip.rs)). |

### 96-core AWS burn-in

#### AWS Run 4

Run 4 tested commit `2c93bfc` on an AWS `c8id.24xlarge` (**96 vCPU, 192 GB RAM, 20m 34s, ~$1.82**; [`burnin/run_bigbox.sh`](../../burnin/run_bigbox.sh)) and recorded **`unique_bugs: 0` across all 10 live targets**:

- **Runtime & fuzzing:** 687.3M concurrent runtime ops (0 races/leaks), 20.3M hostile parser/checker/IR inputs (0 crashes), 1.63M Decimal128 oracle ops.
- **Native, host, GPU & PLC parity:** 142.3k JIT, 92.4k WASM, and 5.0k native AOT binaries; 17.4k host-emitter runs (C11, Rust, Swift 6, Kotlin/JVM, JS/V8); 12,936 live Vulkan WGSL shaders on LavaPipe; 842 live PLC Structured Text binaries.
- **Scale & integration:** 34,541 edits on 50k-symbol SACE graphs (35.9 ms p50 / 65.6 ms p99) and 37/37 stable integration suites across all 15 toolchains.

See [Verified Core and SACE](../papers/VERIFIED_CORE_AND_SACE.md) for the complete Runs 1–4 empirical analysis and lessons learned.

## Trust Levels & Verification Boundaries

| Trust level | What checked it | Elides release checks? | TCB / verification scope |
| --- | --- | --- | --- |
| `kernel` | Lean 4.36 kernel (`toKernelEnv` + `collectAxioms`, std 3 axioms only) | Yes (default) | Lean kernel, `FIR` → Lean extraction, `RtBridge` |
| `tier0` | In-process `WideInt` interval & known-bits prover (`Interval.lean`) | Yes (default) | Prover Rust code matching `SAL.Prove.Interval` |
| `smt2` | Both `bitwuzla` and `z3` independently returned `unsat` | Opt-in (`--elide=smt`) | Both solvers + `SMT-LIB` encoder (`SmtVcSoundness.lean`) |
| `smt` (`smt1`) | Single SMT solver (`bitwuzla` or `z3`) returned `unsat` | Never | Single solver + `SMT-LIB` encoder |
| `tested` | `sal-prop` exhaustive enumeration or `SplitMix64` sampling | Never | Concrete inputs executed; never a mathematical proof |

Compiler-trust Lean tactics (`native` — `bv_decide`, `native_decide`) are rejected by `sal-axiom-audit` and never certify SAL builds.

**What remains outside formal proofs:**

- `extern` C/FFI function bodies (hardened at the C ABI boundary for slice bounds, overlap, and `Bool` canonicalization, but not proved internally).
- Host OS, libc, LLVM backend lowering, and physical hardware execution.
- Unmodeled I/O behavior and untested inputs outside the hypotheses of the formal models.
