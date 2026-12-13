<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Formal Verification in SAL

SAL verifies both its **language & runtime core** and **user programs** through a **5-layer verification architecture**:

1. **Lean 4.36 metatheory & full kernel replay gate** — machine-checked semantics and prover soundness.
2. **Quint & Apalache planted-bug model checking** — concurrency, memory, crypto, and proof-cache state machines.
3. **Native `law` property testing (`sal-prop` / `sal test`)** — exhaustive small-domain checks, boundary-biased fuzzing, and a 5 ms prover pre-filter.
4. **Multi-tier program proving (`sal prove` + `FIR` v2.5 + Lean extraction)** — `WideInt` intervals → dual-solver SMT with replay → Lean 4.36 kernel theorems.
5. **Authenticated proof cache & fail-closed `ProvedFacts`** — HMAC-SHA256 signed certificates driving release-mode LLVM check elision.

For hands-on commands, see the [Proving and Testing Guide](../guides/PROVING_AND_TESTING.md). For deep formal and empirical treatments, see [Proof-Carrying Compilation](../papers/PROOF_CARRYING_COMPILATION.md) and [Verified Core and SACE](../papers/VERIFIED_CORE_AND_SACE.md). For how certified proofs translate into faster machine code, see [Safety Drives Speed](SAFETY_DRIVES_SPEED.md).

## 1. Lean 4.36 Metatheory & Kernel Replay Gate

SAL's formal semantics live in **20 top-level suites, 191 `.lean` files, and 717 proved `theorem`s** ([`proofs/SAL.lean`](../../proofs/SAL.lean)). Suites cover core type soundness, MVS copy-on-write memory, SACE locality, choice/arena layout, WASM codegen refinement, epoch hot-swap, compiler complexity, host evaluation and reads, exact numeric semantics, inter-symbol calls, GPU shaders, Phase 1 concurrency and crypto, Lean runtime extraction (`SAL.Extract.Rt` / `RtBridge`), and prover soundness (`SAL.Prove.*`).

- **Zero shortcuts:** Every theorem compiles with **0 `sorry`, 0 `admit`, and 0 custom axioms**, depending strictly on Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`.
- **Direct-body axiom audit:** `lake exe sal-axiom-audit` ([`proofs/SAL/AxiomAudit.lean`](../../proofs/SAL/AxiomAudit.lean)) walks the raw type and value expression of every audited declaration transitively instead of consulting `.olean` summaries.
- **4 planted axiom probes:** [`burnin/lean_verify.sh`](../../burnin/lean_verify.sh) compiles and audits four external probes (`native_decide`, `bv_decide`, `sorry`, and a custom `axiom`), failing the gate unless all four are rejected.
- **Full kernel replay + `skipKernelTC` probe:** [`burnin/lean_kernel_check.sh`](../../burnin/lean_kernel_check.sh) replays every SAL `.olean` module sequentially through `leanchecker --fresh`, and self-tests against a planted zero-axiom `debug.skipKernelTC` proof of `False` that both the forbidden-token scanner and `leanchecker` must reject.
- **Executable specification oracle:** `lake exe sal-oracle` ([`proofs/SAL/BatchOracleMain.lean`](../../proofs/SAL/BatchOracleMain.lean)) evaluates compiled Lean semantics directly against Rust execution (answering 10,003 batch queries in 22 ms).

## 2. Quint & Apalache Planted-Bug Model Checking

Protocol and state-machine invariants are checked across **10 Quint models, 51 named invariants, and 26 planted negative bugs** ([`models/check.sh`](../../models/check.sh)):

| Domain | Models | Planted negative bugs |
| --- | --- | --- |
| Core runtime & compiler (7 models) | Allocator budgets, capability sandbox, epoch hot-swap, multi-actor DST interleaving, parallel compiler/cache scheduler, Decimal128 frame scoping, WGSL GPU shaders | 12 (leaks, alias edits, token replay, code UAF, stale cache, deadlock, duplicate work, decimal UAF, GPU OOB) |
| Closures & task-scoped regions | `sal_closures_regions.qnt` (captures, cancellation, `may_suspend`, regions) | 6 (`InvCaptureExclusivity`, `InvMustConservation`, `InvNonSuspendingNeverSuspends`, `InvEffectPolymorphism`, `InvRegionNonEscape`, `InvCollectiveReclaim`) |
| Post-quantum cryptography | `sal_crypto_policy.qnt` (`CryptoPolicy`, `KeyRing`, `EphemeralNonce`) | 3 (`InvStrictNoDowngrade`, `InvNonceSingleUse`, `InvKeyRingAtomic`) |
| Proof pipeline & elision | `sal_proof_cache.qnt` (proof cache, check elision, solver protocol) | 5 (stale key, omitted callee hash, exported `requires` elision, solver desync, forged cache entry) |

Every planted bug must actively violate its expected invariant under simulation (`run_bug`), proving that no invariant is vacuous. Apalache bounded model checking ([`burnin/quint_burnin.sh`](../../burnin/quint_burnin.sh)) exhaustively explores state spaces up to configured depths.

## 3. Native `law` Property Testing (`sal-prop` / `sal test`)

First-class `law` declarations execute directly on the native JIT via `sal-prop` (`crates/sal-prop/`) and `sal test`:

- **Exhaustive small-domain enumeration:** Small domains (`Bool`, `Int8`/`UInt8`, compact enums and records) are enumerated exhaustively up to `--exhaustive-limit`.
- **Boundary-biased `SplitMix64` sampling:** Larger domains draw deterministic cases (`--prop-cases`) biased toward `0`, `±1`, width extrema, and edge lengths.
- **Site-preserving shrinking & regression replay:** Counterexamples shrink while preserving the exact failing obligation site and persist in a regression replay cache (`crates/sal-prop/src/regressions.rs`).
- **5 ms pre-filter & soundness tripwire:** Inside `sal prove`, `sal-prop` runs a 5 ms pre-filter (`crates/sal-prove/src/prefilter.rs`) that refutes broken laws or contracts immediately before invoking SMT or Lean. If any concrete execution ever traps a site marked proved, `sal prove` records a soundness error and disables check elision.

## 4. Multi-Tier Program Proving (`sal prove` + `FIR` v2.5 + Lean Extraction)

Pure `effects none` functions and `law`s lower through canonical **`FIR` v2.5** (`crates/sal-mir/src/fir/`) into one ordered list of obligation sites (`SiteId` — arithmetic overflow, casts, division/remainder, shift/rotate counts, array/slice bounds, `requires`, and `ensures`). `sal prove` (`crates/sal-prove/`) cascades obligations across three tiers:

1. **Tier 0 — `WideInt` interval prover:**
   - Fast in-process interval and known-bits engine (`tier0.rs`, `tier0_iv.rs`), formalized in [`proofs/SAL/Prove/Interval.lean`](../../proofs/SAL/Prove/Interval.lean).
2. **Tier 1 — Persistent SMT worker pool (`bitwuzla` / `z3` / `--solver=cross`):**
   - Encodes obligations into bit-exact `QF_ABV` and `QF_LIA` (`crates/sal-prove/src/smt/`), guarded by an encoder differential check (`smt/diffcheck.rs`).
   - Every solver counterexample undergoes **mandatory concrete replay** on both the `FIR` interpreter and native JIT (`replay.rs`).
   - VC generation soundness is proved in [`proofs/SAL/Prove/SmtVcSoundness.lean`](../../proofs/SAL/Prove/SmtVcSoundness.lean).
3. **Tier 2 — Lean 4.36 kernel extraction (`sal prove --lean` / `sal emit lean --prove`):**
   - Slices each obligation's `FIR` against the verified runtime (`SalRt` / `RtBridge`, `sal_ok` / `sal_bits`).
   - Synthesizes inductive `for`-loop invariants via Houdini base/step pruning (`lean_goal_loop.rs`) and composes cross-function contracts modularly.
   - Judges every theorem in the isolated `«$SalProof»` namespace via `(← getEnv).toKernelEnv` and `collectAxioms` (`crates/sal-cli/src/lean_check.rs`), rejecting timed-out elaborations and non-standard axioms.

## 5. Authenticated Proof Cache & Fail-Closed `ProvedFacts`

- **Split shallow/deep HMAC-SHA256 proof cache:** `crates/sal-prove/src/cache/` caches verdicts keyed by canonical `FIR` hashes of the target function and all transitive callees plus prover build identity. Cache lookup soundness and negative counterexamples (`contractOnlyKey_unsound`) are proved in [`proofs/SAL/Prove/ProofCacheSoundness.lean`](../../proofs/SAL/Prove/ProofCacheSoundness.lean) and model-checked in `models/sal_proof_cache.qnt`.
- **Signed `sal-proved-facts/1` artifacts:** `sal prove --lean --emit-facts <path>` writes canonical per-site certificates (`crates/sal-mir/src/facts.rs`) authenticated with a domain-separated HMAC-SHA256 (`SAL-FACTS-MAC\0`, `crates/sal-prove/src/facts_sig.rs`).
- **Fail-closed LLVM consumption:** `sal build --release --proofs <path>` validates the MAC, prover build ID, recomputed transitive `FIR` hash, and exact `SiteId`/`SiteKind` walk before eliding any runtime check ([`proofs/SAL/Prove/CheckElisionSoundness.lean`](../../proofs/SAL/Prove/CheckElisionSoundness.lean)). Any edit, tampering, or alignment mismatch silently retains every runtime trap for that function.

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
