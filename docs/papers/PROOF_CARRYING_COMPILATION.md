<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Proof-Carrying Compilation in SAL: From Imperative Mutable Value Semantics to Kernel-Checked Lean 4 Proofs and Zero-Overhead Multi-Target Codegen

**Target System:** SAL Compiler · Functional IR (`FIR` 3.3) · Lean 4.36.0 · Bitwuzla / Z3 · Shared MIR Proof Seam (10 Targets)
**Verified Suites:** `proofs/SAL/Prove/` (7 files, 22 theorems) · `proofs/SAL/Extract/` (25 files, 162 theorems) · `models/sal_proof_cache.qnt` (4 invariants, 5 planted bugs)

## Abstract

Systems languages that enforce memory safety and checked arithmetic face a longstanding performance
tax: retaining overflow, bounds, cast, and contract checks in release binaries degrades inner-loop
throughput, whereas disabling them (as in `rustc -O`) silently reintroduces wraparound bugs and
undefined behavior. Deductive verifiers remove such checks only by demanding hand-written proof
scripts or by trusting opaque SMT solvers whose encodings can drift from executable machine code.

This paper presents SAL's **proof-carrying compilation pipeline**, which connects imperative Mutable
Value Semantics (MVS) source code to Lean 4.36 kernel-checked certificates and zero-overhead
multi-target codegen. A single pure A-normal intermediate representation (`FIR` 3.3) feeds every
verification tier: a 5 ms JIT property pre-filter with a soundness tripwire, sound Tier 0 interval
abstract interpretation, a persistent Bitwuzla/Z3 SMT worker pool with differential encoder
self-checking and mandatory concrete replay, and automated Lean 4.36 extraction with Houdini
inductive loop synthesis and recursive ADT support. Discharged obligations serialize as
HMAC-SHA256–authenticated `sal-proved-facts/1` artifacts bound to transitive canonical `FIR` digests
(`fir_fn_hash`) and `prover_build_id()`. A shared MIR proof seam
(`crates/sal-mir/src/elide/{mod,body,contracts,total}.rs`) consumes these certificates fail-closed
for **all 10 targets** (LLVM, Cranelift JIT, WASM, and 7 source emitters) to elide `requires`,
`ensures`, and exact body trap sites, emit per-call-site `f$proved` clones, eliminate `abort` in
proved-total functions, drive Wave 4 MIR thinning passes and LLVM `WideInt` `nsw`/`nuw` unrolling,
and isolate foreign C-ABI callers behind descriptor and overlap validators. On
`worth-authz` and `worth-signal`, SAL certifies 39/39 and 184/184 core obligations at Lean kernel
trust, runs at `0.43×–0.79×` the time of `rustc -O` on ARM64 and x86-64, and compiles unchanged to
`1,772 B` of `.text` at `29.5` cycles/check on bare-metal ESP32-P4 RISC-V.

## 1. Introduction and Thesis

Safe systems compilers historically choose among three compromises: (i) retain runtime arithmetic and
contract checks everywhere and pay branch, code-size, and register-pressure overhead; (ii) disable
overflow checks in release builds and trade soundness for throughput; or (iii) maintain an external
formal model in a proof assistant and risk specification-to-code drift. SAL resolves this trilemma
around one engineering thesis: **making pointer aliasing, hidden effects, and unchecked faults
impossible at compile time enables automated kernel-checked proofs that directly unlock
multi-target optimizations unavailable to unchecked code.**

Three architectural invariants make automated proof-carrying compilation practical without manual
proof scripts:
1. **Mutable Value Semantics (MVS) eliminates heap aliasing.** Local mutations and `edit` parameters
   obey strict exclusivity, so imperative SAL functions lower losslessly into pure functional state
   transitions without separating-logic heap frames or lifetime annotations.
2. **One pure Functional IR (`FIR`) serves every verification tier.** Property testing (`sal-prop`),
   interval analysis (`tier0`), SMT encoding (`QF_ABV` / `QF_LIA`), and Lean 4.36 extraction
   (`sal emit lean`) all execute over the same expression AST and deterministic `SiteId` table.
3. **Fail-closed cryptographic certificates guard every elision.** The shared MIR proof seam drops a
   runtime check across all 10 targets only when an HMAC-authenticated `sal-proved-facts/1` artifact
   matches the recomputed transitive `FIR` hash, build identity, trust level, and lockstep
   executable `SAL-MIR` site sequence.

```mermaid
flowchart LR
  sal_src["SAL Source<br/>MVS + requires / ensures / law"] --> sal_mir["Monomorphized SAL-MIR<br/>Deterministic SiteId Walk"]
  sal_mir --> fir_ir["Shared Pure FIR 3.3<br/>Check(SiteId, cond, FaultKind)"]
  fir_ir --> prop_pre["5 ms JIT Pre-Filter<br/>sal-prop + Tripwire"]
  fir_ir --> tier0_ai["Tier 0 Interval AI<br/>SAL.Prove.Interval"]
  fir_ir --> smt_pool["Bitwuzla / Z3 / cross<br/>QF_ABV + QF_LIA + Replay"]
  fir_ir --> lean_ker["Lean 4.36 Extraction<br/>SalRt + Houdini + lean_adt"]
  tier0_ai --> cache_db["Split Shallow / Deep<br/>HMAC-SHA256 Proof Cache"]
  smt_pool --> cache_db
  lean_ker --> cache_db
  cache_db --> facts_art["Signed sal-proved-facts/1<br/>fir_fn_hash + SAL-FACTS-MAC"]
  facts_art --> mir_seam["Shared MIR Proof Seam<br/>elide/{mod,body,contracts,total}.rs"]
  sal_mir --> mir_seam
  mir_seam --> targets["All 10 Targets<br/>LLVM · JIT · WASM · 7 Source Emitters"]
  targets --> c_abi["C-ABI Edge Hardening<br/>slice_entry + Bool != 0"]
  c_abi --> native_bin["Verified Outputs<br/>ARM64 / x86-64 / RISC-V / WASM / Host"]
```

## 2. Shared Functional IR (FIR 3.3) and Deterministic Site Identity

Post-monomorphization, post-optimization `SAL-MIR` lowers into `FIR` (`crates/sal-mir/src/fir.rs`),
a pure A-normal expression language shared by `sal emit lean`, `sal-prove`, and `sal-prop`. Every
potentially faulting operation is factored into an explicit `FirExpr::Check` node guarding total
primitive operations (`FirPrim`):
$$\llbracket \texttt{Check}(s, c, k, e) \rrbracket_\rho =
  \begin{cases}
    \llbracket e \rrbracket_\rho & \text{if } \llbracket c \rrbracket_\rho = \texttt{Ok}(\texttt{true}) \\
    \texttt{Fault}(s, k) & \text{if } \llbracket c \rrbracket_\rho = \texttt{Ok}(\texttt{false}) \\
    \texttt{Fault}(s', k') & \text{if } \llbracket c \rrbracket_\rho = \texttt{Fault}(s', k')
  \end{cases}$$
Primitive integer arithmetic in `FirPrim` wraps in two's complement and division truncates toward
zero, but every partial operator sits beneath its explicit side-condition predicate (`AddOk`,
`SubOk`, `MulOk`, `NegOk`, `NonZero`, `DivOk`, `CountOk`, `CastOk`, `IndexOk`, `SliceIndexOk`,
`SubSliceOk`), so wrapped or out-of-bounds intermediates are never observable. `FaultKind::of_site`
maps every `SiteKind` to the exact native `TRAP_*` fault code (`Overflow`, `DivZero`, `Cast`,
`Bounds`, `Contract`, `Assert`).

Lowering translates imperative MVS constructs into total functional forms while preserving exact
evaluation order and short-circuiting (`a and b` becomes `Ite(a, b, false)` so checks in `b` remain
guarded by `a`):
- **Exclusive `edit` scalars and slices:** An `edit` parameter enters by value and returns packed
  into `FirExpr::Ret(Tuple([result, edit_1, ..]))`. Mutable slice writes lower to pure
  `FirPrim::SliceSet`, and record field updates lower to functional updates (`FirExpr::With`).
- **Annotated loops and early exits:** `for` and `while` loops lower to `FirExpr::ForRange` and
  `FirExpr::While` folds carrying explicit `state`, `init`, `invariants`, `clause_sites`, and
  optional `decreases` expressions. Loops with `break` or early `return` encode an explicit state
  machine via unary constructors `FirPrim::{LoopNext, LoopBreak, LoopReturn}`.
- **Wide integers, quantifiers, and FIR 3.1–3.3 types:** 128-bit arithmetic (`Int128`/`UInt128`,
  backed by exact `WideInt` in `crates/sal-core/src/numeric/wide.rs`), bounded quantifiers
  (`FirExpr::Forall`, `FirExpr::Exists`), `Decimal128` + `sliceSet` (FIR 3.1), value-semantic
  sequences `List`/`Bytes`/`String` (FIR 3.2), and erased CoW `Own<T>` recursive ADTs (FIR 3.3) are
  native `FIR` nodes. Features outside FIR 3.3 (floats, `extern`, unannotated `while`) fail closed
  with `FirError::Unsupported` rather than approximating.

Soundness of downstream elision depends on two deterministic identities. First,
`crates/sal-mir/src/mir/sites.rs` assigns every `ObligationSite` a unique `SiteId` via one canonical
walk shared by spec `FIR` and executable `SAL-MIR`. Second, `print_fir_fn`
(`crates/sal-mir/src/fir/print.rs`) prints an alpha-normalized s-expression (`v0`, `v1`, ... in
binding order, appending reachable nominal records and choices sorted by name). Transitive
dependency hashing (`crates/sal-mir/src/facts.rs`) binds each function $f$ to its entire pure call
closure $\text{Callees}^*(f)$:
$$\text{fir\_fn\_hash}(f) = \text{SHA-256}\!\left(\text{print\_fir\_fn}(f) \;\Vert\;
  \bigoplus_{g \in \text{Callees}^*(f)} \text{print\_fir\_fn}(g)\right)$$
Any semantic edit to $f$ or a transitive callee changes $\text{fir\_fn\_hash}(f)$, invalidating all
stale proofs automatically.

## 3. Automated Lean 4.36 Extraction and Kernel Synthesis

### 3.1 Embedded `SalRt`, Kernel Tactics, Houdini Synthesis, and Modular Calls

`sal emit lean` (`crates/sal-emit/src/emit/lean.rs`) generates a self-contained Lean 4.36 file with
zero `sorry`, `native_decide`, or `bv_decide`. Its `SalRt` runtime prelude is embedded directly via
`LEAN_RT_PARTS`, which `include_str!`s the checked-in Lean sources `proofs/SAL/Extract/Rt/*.lean`
themselves (no second copy can drift); `crates/sal-emit/tests/lean_rt_embed.rs` pins the
inlining order to `proofs/SAL/Extract/Rt.lean`'s imports and audits every part. Crucially, `proofs/SAL/Extract/RtBridge.lean` proves across all 8
integer widths (`Int8`..`UInt64`) that `SalRt`'s checked `add`, `sub`, `mul`, `div`, and `rem` agree
with `SAL.Numeric.checkedAdd`..`checkedRem`, and that all 56 checked casts (`cast_I8I16` through
`cast_U64I64`) agree with `SAL.Numeric.narrow` on both exact values and `SalFault` tags.

Every extracted function has total type `Except SalRt.SalFault T`, sequenced via explicit
`SalRt.bind` (never `do`, `partial`, or `unsafe`). Obligations discharge using two kernel-only
tactics (`proofs/SAL/Extract/Rt/Tactic.lean`):
- **`sal_ok`:** Alternates `SalRt.bind` / `SalRt.holds` normalization (`bind_ok`, `bind_assoc`,
  `holds_ok`) with branch splitting and `grind` / `omega`. Check predicates (`addOk*`, `inRange*`,
  `divOk*`) carry `[local irreducible]` during normalization so 64-bit bounds never exhaust kernel
  recursion depth, and are unfolded by name only at the arithmetic closers.
- **`sal_bits`:** Reduces 32/64-bit shift-and-mask equalities to per-bit arithmetic via
  `BitVec.eq_of_getLsbD_eq`, `SalRt.byteMask`, `SalRt.wordMask`, and `grind`.

Two synthesis passes scale automation across loops and multi-function call graphs:
1. **Houdini inductive loop synthesis (`crates/sal-emit/src/emit/lean_goal_loop.rs`):** For any
   callee `requires` or body trap inside `for i in start..end`, SAL builds an initial candidate set
   $I_0$ from callee `requires` clauses, literal fields of record initializers, and loop-carried
   leaf bounds ($\text{leaf} \le i - \text{start}$ and $\text{leaf} \le \text{leaf}_0 + (i -
   \text{start})$). Each conjunct $c \in I_k$ receives independent `Base` (entry state) and `Step`
   (one iteration) Lean theorems. Pruning any failing conjunct iterates to an inductive fixed point:
   $$I_{k+1} = \{\, c \in I_k \mid \vdash_{\text{kernel}} \text{Base}(c) \;\wedge\;
     \vdash_{\text{kernel}} I_k \Rightarrow \text{Step}(c) \,\}, \qquad I^* = \text{lfp}(I_k)$$
   The site theorem `f::sal_loop<n>_site<s>` is certified iff every surviving `Base` and `Step`
   kernel-checks and $I^*$ entails the site check; any unprovable function degrades to `Unknown`
   without poisoning sibling functions in the module.
2. **Modular call composition (`crates/sal-emit/src/emit/lean_call.rs`):** Instead of assuming
   unproven callee specs, each caller synthesizes a local rule `have «$calli»` backed by
   `SalRt.exitWP` and the callee's preceding kernel-proved `noFault` / `«$total»` and
   `ensures_j_holds` theorems.
3. **Recursive ADTs and erased CoW `Own<T>` (`crates/sal-emit/src/emit/lean_adt.rs`):** Lowers
   recursive `choice`/`record` graphs over `Own<T>` to value-level Lean `inductive`/`mutual` types,
   emits `termination_by structural` on structurally recursive functions, and closes recursive
   proofs by `induction p`.

### 3.2 Fail-Closed Kernel Gate and Worked Example

`#print axioms` is unsafe as an automated gate: it resolves shadowed names and reports timed-out
theorems as axiom-free. `crates/sal-cli/src/lean_check.rs` therefore places every emitted theorem
under `«$SalProof»` (unreachable from SAL identifiers), runs Lean inside a fresh `0o700` scratch
directory (`LeanScratch`), and appends a post-module inspection script querying
`(← getEnv).toKernelEnv` (never the elaborator environment). A theorem counts as proved iff:
1. `lean --json` reports zero errors inside the theorem's line span and zero errors outside all
   theorems (prelude, definitions, and goal functions);
2. `(← getEnv).toKernelEnv` contains the constant specifically as a `theorem`; and
3. `collectAxioms` returns a subset of $\{\texttt{propext}, \texttt{Classical.choice},
   \texttt{Quot.sound}\}$ tagged with the run's fresh marker.

**Worked Example (SAL → FIR → Lean 4).** Consider a verified ring-buffer slot calculation:

```sal
function ringSlot(cap: Int, seq: Int) returns Int
  requires cap > 0
  requires seq >= 0
  ensures result >= 0 and result < cap
  return seq % cap
end
```

Lowering produces canonical alpha-normalized `FIR` with explicit sites `s0` (`RemZero`), `s1`
(`DivOverflow`), and `s2` (`Ensures`):

```lisp
(fn ringSlot ((v0 Int64) (v1 Int64)) -> Int64
  (requires 0 (gt.int64 v0 0)) (requires 1 (ge.int64 v1 0))
  (ensures 0 (ite (ge.int64 res 0) (lt.int64 res v0) false))
  (check s0 (non-zero.int64 v0) DivZero
    (check s1 (div-ok.int64 v1 v0) Overflow (ret (rem.int64 v1 v0)))))
```

`sal emit lean` emits total Lean definitions and kernel-checked `«$SalProof»` theorems:

```lean
def ringSlot (cap seq : Int64) : Except SalRt.SalFault Int64 :=
  SalRt.bind (SalRt.remI64 seq cap) (fun r => .ok r)

theorem «$SalProof».ringSlot.noFault (cap seq : Int64)
    (h0 : SalExtract.ringSlot.requires_0 cap seq = .ok true)
    (h1 : SalExtract.ringSlot.requires_1 cap seq = .ok true) :
    (SalExtract.ringSlot cap seq).isOk = true := by
  unfold SalExtract.ringSlot SalExtract.ringSlot.requires_0
         SalExtract.ringSlot.requires_1 at *; sal_ok

theorem «$SalProof».ringSlot.ensures_0_holds (cap seq : Int64)
    (h0 : SalExtract.ringSlot.requires_0 cap seq = .ok true)
    (h1 : SalExtract.ringSlot.requires_1 cap seq = .ok true) :
    SalRt.holds (SalExtract.ringSlot cap seq) (fun r => SalExtract.ringSlot.ensures_0 cap seq r) := by
  unfold SalExtract.ringSlot SalExtract.ringSlot.requires_0
         SalExtract.ringSlot.requires_1 SalExtract.ringSlot.ensures_0 at *; sal_ok
```

## 4. Multi-Tier Verification (`sal prove`) and Authenticated Caching

`crates/sal-prove/src/engine.rs` orchestrates verification across progressively stronger engines so
false contracts refute in milliseconds while true ones discharge and cache cleanly:

1. **5 ms JIT Pre-Filter and Soundness Tripwire (`prefilter.rs`):** Before any solver runs,
   `sal-prop` tests up to `PREFILTER_CASES = 256` generated inputs per `law` within a `5 ms` budget
   on the Cranelift JIT (skipping unbounded `While`/`Forall`/`Exists` bodies that cannot be
   preempted mid-case). Counterexamples shrink to minimal SAL literals and replay on the `FIR`
   interpreter (`replay_fir`) to attribute traps to the exact `(owner, SiteId, FaultKind)`.
   `engine_tripwire` cross-checks every final verdict: if any tier claims `Proved` for a site that
   the pre-filter concretely trapped, the entire run aborts with a soundness error.
2. **Tier 0 Interval Abstract Interpretation (`tier0.rs`, `tier0_iv.rs`, `tier0_walk.rs`):** A
   zero-dependency interval pass proves bounded arithmetic and range checks directly in Rust.
   `proofs/SAL/Prove/Interval.lean:tier0_sound` proves (over `add_sound`, `sub_sound`, `mul_sound`,
   `clamp_sound`) that for every width $w$ and concrete environment $\text{env} \in \rho$:
   $$\text{absEval}(w, \rho, e) = \texttt{some } i \implies
     \exists v,\; \text{eval}(w, \text{env}, e) = \texttt{some } v \;\wedge\; v \in i$$
3. **Persistent SMT Pool, Differential Self-Check, and Replay (`smt/`):** Open obligations run on a
   persistent worker pool (`smt/pool.rs`) supporting `--solver auto|rust|bitwuzla|z3|cross` over
   `QF_ABV` (`encode_bv.rs`, using $w+1$ / $2w$-bit exact extensions) and `QF_LIA` (`encode_lia.rs`).
   Under `cross`, an obligation earns `SmtChecked` (`smt2`) trust only when both Bitwuzla and Z3
   independently return `unsat`. To catch encoding mistakes (e.g., Euclidean vs. truncating
   division, modulo shift counts, or eager `and`), `smt/diffcheck.rs` evaluates unabstracted SMT
   formulas in-process (`eval_script`) against `replay_fir` on concrete inputs. Every `sat` model
   must replay on the `FIR` interpreter (and JIT for `ensures`) under `REPLAY_VERSION = "sal-replay/2"`
   (`replay.rs`) before surfacing as a counterexample. `proofs/SAL/Prove/SmtVcSoundness.lean`
   proves the biconditional `enc_correct`:
   $$\text{eval}(w, \text{env}, e) = \texttt{some } v \iff \text{okE}(w, \text{env}, e) \;\wedge\; v = \text{exact}(\text{env}, e)$$
   yielding both `vc_sound` ($\text{unsat}(\text{pre} \wedge \neg\text{okE})$ proves trap-freedom)
   and `model_replays` (every unabstracted `sat` model traps concretely).

**Split Shallow/Deep Authenticated Proof Cache.** `crates/sal-prove/src/cache/` authenticates cached
verdicts with per-user HMAC-SHA256 (`cache/hmac.rs`) under `KEY_SCHEMA = "sal-proof-key/2"`
(`cache/key.rs`). Keys hash tagged, length-prefixed canonical fields—never `Debug` strings—binding
the owner `FIR`, transitive callees, solver identity, `prover_build_id()` (crate, Tier 0, replay,
and encoder versions), and `lean_prelude_id()` (SHA-256 of `SalRt`). Keys split by proof dependence:
- **Shallow keys** hash contract-bearing opaque callees by contract `FIR` only (with contract-free
  callees and spec helpers hashed in full). `ProofCacheSoundness.lean:calleeBodyFree_sound` proves
  this sound for modular Tier 0 and SMT proofs.
- **Deep keys** hash every transitive callee body in full, as required for Lean kernel proofs and
  concrete refutations. `ProofCacheSoundness.lean:contractOnlyKey_unsound` constructs an explicit
  counterexample showing why contract-only keys are unsound when a verdict reads a callee body.

Framing injectivity (`encodeFields_injective`, `encode_injective`) and lookup validity
(`lookup_sound`, parameterized by hash injectivity rather than axiomatizing collision resistance)
are proved in Lean, and the full cache/elision/solver state machine is verified in
`models/sal_proof_cache.qnt` (4 invariants, 5 planted bugs—stale key, omitted callee, exported
elision, solver desync, and forged MAC—all caught).

## 5. Shared MIR Proof Seam, Multi-Target Elision, and C-ABI Hardening

### 5.1 Signed Facts, `f$proved` Specialization, and Exact Body-Site Elision

`sal prove --lean --emit-facts f.facts` writes discharged sites in `sal-proved-facts/1` format
(`crates/sal-mir/src/facts.rs`), authenticated by `crates/sal-prove/src/facts_sig.rs`:
$$\text{mac} = \text{HMAC-SHA256}\!\left(K_{\text{user}},\; \texttt{"SAL-FACTS-MAC\textbackslash 0"}
  \;\Vert\; \text{schema} \;\Vert\; \{\text{fn}, \text{fir\_fn\_hash}, \text{site}, \text{trust}\}
  \;\Vert\; \text{prover\_build\_id}()\right)$$
Facts carry one of three `FactTrust` levels: `Certified` (Lean kernel or Tier 0; elided by default),
`CertifiedByte` (`Certified` cast plus a kernel proof that its operand fits `UInt8`, i.e.,
$[0, 255]$), or `SmtChecked` (dual-solver `cross`; requires explicit `--elide=smt` for contracts and
is never admitted for body-site elision). Any missing, tampered, or cross-build MAC fails closed and
elides nothing.

Rather than duplicating elision logic per backend, the shared MIR proof seam
(`crates/sal-mir/src/elide/{mod,body,contracts,total}.rs`) computes verified elision plans once and
feeds **all 10 targets**: `llvm/proof_seam.rs`, `jit/proofs.rs`, `wasm/proofs.rs`, and the 7
source-emitter proof modules (`c_proved`, `rust_proofs`, `swift_proofs`, `kotlin_proved`,
`js_proofs`, `st_proofs`, `wgsl_proofs`). It operates at three progressively finer granularities:
1. **Contract-clause elision (`elide/contracts.rs`):** Drops `ensures` clause $i$ iff every site of
   that clause is certified, and drops `requires` clause $i$ of an internal (non-`--entry`) function
   iff every call site's `requires i of f` obligation and the clause's own well-definedness are
   certified. `proofs/SAL/Prove/CheckElisionSoundness.lean` proves `elide_sound`, `elide_keeps_post`,
   and `elide_requires_sound`, while `requires_elision_needs_internal` proves that exported entry
   points must always retain `requires` against arbitrary foreign callers.
2. **Per-call-site `f$proved` specialization (`elide/contracts.rs`, `elide/body.rs`):** When a single
   unproved caller prevents dropping `f`'s `requires` globally, backends emit an internal
   `requires`-free clone `f$proved` (requiring `--entry` resolution and `Certified` well-definedness
   of each kept clause) and rewire every aligned call site whose `requires i of f` obligations are
   `Certified` to call `f$proved`, leaving unproved sibling calls on the checked `f`.
3. **Exact body-site elision (`elide/body.rs`):** For any current non-generic function with no
   runtime `ensures` remaining, the seam verifies that its executable `SAL-MIR` site list equals its
   kept `requires` prefix sites (each followed by its `Contract` trap) plus its spec body sites in
   exact lockstep—count, order, `SiteKind`, callee, and clause. Only matched `Certified` arithmetic,
   cast, division, shift, rotate, and bounds sites (`SiteNode`) lower to unchecked target ops; any
   alignment mismatch disables body elision for the entire function.

### 5.2 `WideInt` Range Propagation, Trap-Safe `select`, and C-ABI Isolation

Certified facts compose directly with LLVM's sound `WideInt` interval analysis (`llvm/range.rs`,
`range_field.rs`, `range_loop.rs`, `range_refine.rs`). A `CertifiedByte` cast intersects its target
interval with $[0, 255]$; MVS exclusivity enables path-sensitive tracking of record fields
(`ring.cap`, `plan.last`) and inductive loop-head bounds across record-returning kernels. Proved
non-overflowing operations emit `add nsw` / `add nuw` (`llvm/checked.rs`), slice lengths and
popcounts attach `!range` metadata (`llvm/view.rs`, `bitwise.rs`), non-negative signed divisions
lower to `udiv`/`urem`, and bounded accumulators version into a 4× unrolled `forfast` loop guarded
by an exact pre-loop headroom test (`llvm/control.rs`). Meanwhile, `llvm/select.rs` performs
if-conversion only when both diamond values are pure scalar trees proved non-trapping at the common
predecessor, preventing speculative execution from introducing spurious faults.

Because MVS guarantees non-aliasing only inside SAL, `llvm/slice_entry.rs` splits exported functions
with slice or `edit` aggregate parameters into two definitions: an internal `.sal.body.<f>` carrying
full `noalias readonly nocapture nonnull dereferenceable(N)` attributes for zero-overhead internal
SAL calls, and a public C-ABI wrapper with no pointer attributes that validates every foreign slice
descriptor (alignment, non-negative length, byte-span overflow), rejects pairwise overlapping `edit`
spans, and canonicalizes foreign `Bool` words via `!= 0` (`crates/sal-native/tests/rt4_ffi_hardening.rs`)
so exhaustive `switch ... default unreachable` lowering remains sound across FFI.

### 5.3 Proved-Total `abort` Elimination and Wave 4 MIR Thinning

- **Proved-total `abort` elimination (`crates/sal-mir/src/elide/total.rs`):** When every fault site
  in a pure function's transitive call closure is certified (leaving zero reachable traps), the seam
  marks the function total so LLVM omits trap stubs and drops the `abort` symbol import altogether.
- **Wave 4 MIR thinning passes:** Before target lowering (`--release`, `--size`, `--proofs`), six
  MIR passes exploit MVS exclusivity and proved ranges across backends: `variant_thin` (tag/payload
  compaction), `stack_promo` (stack promotion of non-escaping aggregates), `excl_cow` (in-place CoW
  for uniquely owned values), `int_narrow` (proven-range width narrowing), `specialize` (hot-path
  specialization), and `fuse` (loop/pipeline fusion).

## 6. Trusted Computing Base (TCB) and Soundness Boundaries

Table 1 delineates what is machine-checked inside Lean's kernel, what relies on independent solvers
or bounded model checking, and what remains in the unverified TCB.

| Pipeline Component | Assurance Tier | Ground-Truth Artifact / Boundary |
| --- | --- | --- |
| Tier 0 interval soundness & SMT VC / replay equivalence | **Lean 4.36 Kernel-Proved** | `SAL.Prove.Interval:tier0_sound`, `SmtVcSoundness:{enc_correct,vc_sound,model_replays}` |
| Contract elision & proof-cache key framing / soundness | **Lean 4.36 Kernel-Proved** | `CheckElisionSoundness:{elide_sound,requires_elision_needs_internal}`, `ProofCacheSoundness:{lookup_sound,calleeBodyFree_sound}` |
| `SalRt` ↔ `SAL.Numeric` arithmetic, casts & FIR 3.1–3.3 bridges | **Lean 4.36 Kernel-Proved** | `SAL.Extract.RtBridge.{Signed,Unsigned,Cast*,Decimal*,Seq,OwnAdt}` |
| Extracted program `noFault`, `ensures`, `law`, loop & ADT goals | **Lean 4.36 Kernel-Proved** | `lean_check.rs`: `(← getEnv).toKernelEnv`, axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ |
| Dual-solver `SmtChecked` obligations (`--elide=smt`) | **Two Independent SMT Solvers** | Bitwuzla + Z3 `unsat` agreement + `smt/diffcheck.rs` + `replay.rs` |
| Cache invalidation, MAC forgery & export elision protocol | **Quint Bounded / Sim Checked** | `models/sal_proof_cache.qnt` (4 invariants, 5 planted bugs caught) |
| `SAL-MIR` ↔ `FIR` lowering, `elide/{mod,body,contracts,total}.rs` & 10 target seams | **Unverified TCB (Tested)** | Mitigated by lockstep `SiteKind` matching, `engine_tripwire`, and parity suites |
| `rustc`, LLVM optimizer/backend, `clang`, Lean 4.36 kernel | **Unverified TCB** | Standard toolchain trust; SAL `.olean` proofs replayed by `leanchecker --fresh` |
| `extern` FFI bodies, OS/hardware, local HMAC key storage | **Unverified TCB** | Isolated at C-ABI edge by `slice_entry.rs` & `Bool != 0` canonicalization |

**Threats to Validity.** Three boundaries warrant explicit scrutiny:
1. **Model-to-implementation gap:** `SAL.Prove` proves the soundness of the interval, VC, elision,
   and cache *algorithms* in Lean 4, while the Rust compiler crates (`sal-mir`, `sal-prove`,
   `sal-native`) are unverified Rust code mitigated by differential replay (`engine_tripwire`,
   `diffcheck.rs`) and adversarial negative tests (`llvm_proved_elision.rs`, `prove_loop_cli.rs`).
2. **Backend lowering trust:** Unlike CompCert, SAL relies on LLVM for instruction selection and
   optimization; any LLVM miscompilation of `nsw`/`nuw` or `!range` falls inside the TCB.
3. **Symmetric authentication scope:** `HMAC-SHA256` guards local artifacts against tampering and
   cross-build reuse under a per-user key; cross-organization supply-chain attestation requires
   wrapping `sal-proved-facts/1` in an asymmetric signature.

## 7. Empirical Evaluation and Related Work

### 7.1 Verified Benchmarks and Proof Throughput

All measurements below are recorded in `docs/explanation/SAFETY_DRIVES_SPEED.md` against `rustc -O`
(overflow checks disabled) and `rustc -O -C overflow-checks=on`:

| Benchmark / Target | Verification Result | Performance vs. `rustc -O` | Code Size / Memory |
| --- | --- | --- | --- |
| **`worth-authz` ARM64** (10M checks, median of 5) | 36/36 Lean theorems; **39/39 `kernel`** in ~4.3 s (~160 ms cached) | Const **`0.48×–0.59×`** (up to 2.1× faster); Dyn **`0.72×–0.79×`** | `__TEXT` **`1,600 B`** (160 B smaller total) |
| **`worth-authz` x86-64** (10M checks) | Same certified module; 17,757/17,757 oracle parity | Const **`0.43×`** (2.3× faster); Dyn **`0.57×`** (77% faster) | Const `1,676 B` (`3,464→1,676 B`); Dyn `8,259 B` |
| **`worth-authz` ESP32-P4** (360 MHz `rv32imafc`, `esp-clang 20.1.1 -O3`) | Exact 10M checksums (`46874998` / `26875002`) | **82.0 ns/check** (`12.20M/s` const, `5.07M/s` dyn; **29.5 cycles**) | **`1,772 B` `.text`**, `0 B` `.data`/`.bss` |
| **`worth-signal` Court + 6 Benches** (Apple Silicon, `--proofs`, median of 7) | **184/184 `kernel`** court in 7.3 s; 263/391 total (224 `kernel`) | `hot_loop` **`0.43×`**, `marks` **`0.45×`**, `cone` **`0.47×`**, `check` **`0.75×`**, `swap_remove` **`0.96×`**, `window` **`1.05×`** (`0.92×` vs. checked Rust) | **0 heap allocs** (vs. Rust 2 `Vec` allocs); **44% smaller `__TEXT`** (`3,428 B` vs. `6,148 B`); `--size` `3,136 B` |

Per-call-site `f$proved` specialization also eliminated the multi-export regression in
`worth-signal`'s combined six-benchmark object (`allx`): `check` improved from `0.97×` to
**`0.74×`** (`0.91 → 0.71 ns`) and `window` from `1.37×` to **`1.06×`** (`1.09 → 0.83 ns`, `0.92×`
vs. checked Rust), matching solo builds. Two CI budget gates pin cross-target regressions:
`ci_budgets/proofs_wasm.rs` enforces `>= 40%` `.wasm` shrinkage (`MIN_WASM_SHRINK_PCT = 40`) and
`0 B` added static memory under Tier-0 `--proofs` on `proofs_math.sal`, while
`ci_budgets/proofs_total.rs` enforces that Lean-certified `--release --proofs` on `proofs_total.sal`
drops the `abort` import and shrinks both object and `.text` size with exact runtime parity.

### 7.2 Exact Theorem Ledger (`SAL.Prove` and `SAL.Extract.RtBridge`)

| Lean Module (`proofs/SAL/...`) | Key Kernel-Checked Theorems (`0 sorry`, `{propext, Classical.choice, Quot.sound}`) |
| --- | --- |
| `Prove/Interval.lean` | `add_sound`, `sub_sound`, `mul_sound`, `clamp_sound`, `tier0_sound` |
| `Prove/SmtVcSoundness.lean` | `enc_correct`, `vc_sound`, `model_replays` |
| `Prove/CheckElisionSoundness.lean` | `elide_sound`, `elide_keeps_post`, `elide_requires_sound`, `requires_elision_needs_internal` |
| `Prove/ProofCacheSoundness.lean` | `encodeFields_injective`, `encode_injective`, `lookup_sound`, `calleeBodyFree_sound`, `contractOnlyKey_unsound` |
| `Extract/RtBridge/{Signed,Unsigned,Cast*}.lean` | 8-width arithmetic bridges (`add_I8`..`rem_U64`) and 56 checked cast bridges (`cast_I8I16`..`cast_U64I64`) to `SAL.Numeric` |
| `Extract/RtBridge/Decimal{,Converse,Iff}.lean` | `decAdd_bridge`, `decSub_bridge`, `decMul_bridge`, `decAdd_ok_iff`, `valid_of_decFits` (`Decimal128` ↔ `SalRt`) |
| `Extract/RtBridge/Seq.lean` | `seqLen_array`, `seqGet_checked`, `seqSet_in_range`, `seqSlice_checked`, `seqGetD_set_eq` (`List`/`Bytes`/`String`) |
| `Extract/RtBridge/OwnAdt.lean` | `decode_unique`, `decode_exists`, `cowClone_decode`, `cowEdit_decode`, `ptree_edit_val` (erased CoW `Own<T>` ADTs) |

### 7.3 Related Work

| System | Proof Foundation | Loop Automation | Proof-Driven Codegen | Backend / C-ABI Boundary |
| --- | --- | --- | --- | --- |
| **CompCert** | Coq kernel (verified C compiler) | External | Verified middle/back end | Minimal TCB; preserves C UB |
| **Verus / Kani / Creusot** | Z3 / CBMC / Why3 (SMT TCB) | Manual invariants | Static verification only | Standard `rustc` / LLVM |
| **Dafny** | Boogie + Z3 (SMT TCB) | Manual invariants | Ghost erasure | C#/Go/C++ runtimes |
| **F\* / HACL\*** | F\* + Z3 (SMT TCB) | Manual / SMT | Low\* → C extraction | Hand-audited C boundary |
| **Vale** | Lean / F\* / Dafny on ASM | Manual ASM proofs | Verified assembly | Direct assembly ABI |
| **SAL (this work)** | **Lean 4.36 kernel** (+ optional `cross` SMT) | **Houdini `Base`/`Step` + `lean_adt`** | **Shared MIR proof seam (10 targets) + `f$proved` + `total`** | **10 targets + `slice_entry.rs` C-ABI hardening** |

**CompCert** achieves a far smaller compiler TCB than LLVM but neither verifies source-level
functional contracts nor matches LLVM's aggressive unrolling and vectorization. **Verus**, **Kani**,
and **Creusot** verify Rust code via SMT solvers without feeding authenticated kernel certificates
back into LLVM check elision. **Dafny** and **F\*/HACL\*** deliver high-assurance libraries (such as
verified cryptography in Low\*), yet keep Z3 inside the proof TCB and rely heavily on manual loop
invariants and ghost annotations. **Vale** attains verified assembly speed by working directly at
assembly level. SAL occupies a complementary point: it pairs a shared MIR proof seam across 10 targets (LLVM, JIT,
WASM, and 7 source emitters) with automated Lean 4.36 kernel synthesis over MVS and fail-closed
proof-carrying check and `abort` elision.
