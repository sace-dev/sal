<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL roadmap

Phase 0 gives you a checked compiler core and ten compilation paths, hardened across 15 real-world programs on ESP32-P4 RISC-V, NVIDIA RTX 4060 Ti, Apple Metal, ARM64, JVM, and MatIEC PLC.

| Phase | Status | Outcome |
| --- | --- | --- |
| 0 · Foundation and verification | Complete | Check, run, build, and emit prototype programs across 10 targets. |
| Stage A · Stress-suite bug-fix sweep | Complete | Closed all 8 P0 and targeted P1/P2 GPU, emitter, contract, keyword, and OOB trap bugs; verified live across all 5 hardware platforms. |
| 1.0 · `SAL-MIR`, target tiers & formal models | Complete | Land structured typed `SAL-MIR` + LLVM IR `--release`/`--size`, per-symbol capability tiers, `SalStore v1` fields, and Quint/Lean models in parallel. |
| 1.1 · Real programs, Stdlib v1 & native PQC | In progress | Write applications with `Slice<T>`/`StrSlice`, bitwise ops, `Option`/`Result`/`try`, proof-to-code oracle, collections, closures, direct ownership, solid FFI/debugging, and PQ-first Stdlib v1. |
| 2 · Daily-driver tooling and native SACE | Planned | Navigate, build, and test symbol-addressed packages with refined bounded integer types (`UInt24`/`Int24`), zero-`#ifdef` `target(...)` overrides, and SACE Core in SAL. |
| 3 · Structured concurrency and platform bridges | Planned | Ship fibers/DST, `Atomic<T>`, `Mmio<T>`/`flags`, `align(N)`, memory-space slices, SIMD, AI low-precision & composable `BlockQuant`, 4-backend GPU compute (`nvptx64`/`amdgcn`/`Metal`/`WGSL`), multi-GPU collectives, and packaged platform hosts. |
| 4 · Optimization and public v0.1 | Planned | Ship Tensor Core / MFMA / `simdgroup_matrix` lowering, async HBM→SRAM pipelining (TMA), static GPU graphs, HBM arena planning + certified kernel fusion, roofline inspection, and packaged toolchains. |

## Verification track · Phases 0–4B shipped

These milestones are independent of the platform phases below.

- Standalone `sal prove` checks contracts and safety obligations with Tier 0 reasoning and Z3/Bitwuzla SMT. Its content-addressed cache authenticates results with HMAC. No SACE server is required.
- `sal emit lean --prove` checks generated proofs with the Lean 4.36 kernel. Laws can also name companion theorems with `proof lean A.B.name`. `sal test` property-tests laws; passing samples are not proofs.
- `sal prove --lean --emit-facts f.facts` feeds `sal build --release --proofs f.facts`. Certified checks can disappear; stale or unmatched facts keep their checks. SMT-only elision requires an explicit opt-in. [Evidence and limits](explanation/SAFETY_DRIVES_SPEED.md)

## Data-type roadmap (core stays small, hardware stays fast)

| Category | Shipped (Phase 0–1.1) | Planned (Phase 2–3) |
| --- | --- | --- |
| Core scalars | `Bool`, `Unit`, `Int8/16/32/64`, `UInt8/16/32/64`, `Float32/64`, `Decimal` (128-bit exact) | `Int128`, `UInt128`, `Char` |
| Bounded / domain ints | Contract `requires` bounds | **Refined bounded integer types** (`type UInt24 = UInt32 where self <= 0xFFFFFF`; stdlib `UInt24`, `Int24`, `UInt48`, `Port`) — zero extra backend primitives, exact `ByteBuf` wire packing |
| Memory, views & ownership | `String`, `Bytes`, `Array<T, N>`, `Slice<T>`, `edit Slice<T>`, `StrSlice`, `List`, `Map`, `Set`, `Queue`, `Pool`, `Option`, `Result`, `Own<T>`, `Secret<T>`, `record`, `must record`, `choice`, physical `unit`s | `align(N)` cache/Tensor alignment, distinct memory spaces (`DeviceSlice<T>`, `WorkgroupSlice<T>`, `PinnedSlice<T>`), zero-copy strided `TensorView<T, Rank>` |
| Hardware & concurrency | — | `Atomic<T>`, `Mmio<T>`, typed `flags` bitmasks |
| CPU SIMD | LLVM auto-vectorization | `Vec2f`..`Vec4i`, generic `Simd<T, N>` (Apple NEON, x86 AVX2/AVX-512, ARM SVE, RISC-V RVV) |
| AI / ML & quantization | `Float32`, `Float64` | `Float16`, `BFloat16`, `Float8E4M3`, `Float8E5M2`, `Float6` (`E2M3`/`E3M2`), `Float4` (`E2M1`), `PackedInt4`/`PackedInt2`, composable `BlockQuant<Elem, Scale, GroupSize>` (OCP `MXFP8`/`MXFP6`/`MXFP4`, Blackwell `NVFP4`, GPTQ/AWQ/GGUF), explicit mixed-precision accumulators (`Float32`/`Int32`) |
| 256-bit+ / crypto / DSP | `Array<UInt8, 32>` & `record`s | Stdlib value `record`s (`UInt256`, `Hash256`, `Complex<T>`) — no compiler primitive bloat |

## Phase 0 Foundation and verification

The Rust compiler implements parsing, formatting, and local checks for types, nominal units, MVS exclusivity, effect budgets, `must` obligations, use after move, covered secret flows, and exhaustive statement `match`. The prototype CLI works with text projections. The `SalAdapter` library supports import and scoped validation over SACE snapshots.

Try the [quick start](../README.md#quick-start), see the [target list](../README.md#how-one-core-reaches-10-targets), and review the [verification evidence](explanation/FORMAL_VERIFICATION.md) and [architecture decisions](explanation/ARCHITECTURE_DECISIONS.md).

## Stage A · Stress-suite bug-fix sweep

Completed and verified across Apple Metal, NVIDIA RTX 4060 Ti, MatIEC PLC, Kotlin/JVM 21, Clang `-Wall -Wextra -Werror`, Rust 2024 `-D warnings`, Cranelift JIT/AOT, WASM, Lean 4, and `sal-burnin`:

- **WGSL GPU portability.** Division-free 16-bit split `u32` `sal_mul_i32` (fixing NVIDIA NVVM loop crashes and Apple Metal silent overflow UB), `sal_rem_i32` via `a - (a / b) * b` (fixing NVIDIA negative `%`), `u`-suffixed `UInt32` literals, and fast-math-safe `sal_div_f32`.
- **Emitter hygiene, escaping, and speed.** Complete reserved-keyword escaping across all 7 source emitters (0 pending exceptions in `keyword_collision_matrix`), GCC/Clang `__builtin_*_overflow` in `emit/c_runtime.rs`, `must record` support across all 7 emitters, Rust shorthand patterns, and opt-in C11 `--header` / `--fault=flag`.
- **Zero silent failures and core fixes.** Runtime `requires`/`ensures`/`old(...)` contract enforcement across all 10 backends, deterministic OOB/missing-key/stale traps on all 6 `[alloc]` getters, `field: take var` in `must record` constructors, continuation-line binary ops, pure-SAL `Some`/`None`/`Ok`/`Err` constructors, reachable-only JIT lowering, linkable `libsal_rt.a` for `[alloc]` AOT, and WASM `Bool` `i32` extern ABI.

## Phase 1.0 · Formal spec gate, proof bridge & `SAL-MIR`

Three disjoint tracks completed in parallel before Phase 1.1:

- **Structured typed `SAL-MIR` and dual-tier native backend.** Introduce a structured typed middle IR (`SAL-MIR` — preserving `If`/`While`/`Match` so both SSA backends and structured source/WASM backends can consume it) lowering checked math, `requires`/`ensures`/`old(...)`, `must` erasure, MVS `noalias` provenance, `--entry` reachable tree-shaking, pure `effects none` const-eval, and shared cold trap stubs once. Cranelift handles millisecond dev/JIT/hot-swap builds, while a typed LLVM IR (`.ll`) emitter compiles `sal build --release` (`-O3`) and `--size` (`-Oz` + `libsal_rt.a`) with bit-for-bit Cranelift-vs-LLVM parity and Programs 0–14 locked in CI.
- **Target capability tiers and `SalStore v1` contract schema.** Derive per-symbol compatibility across formal capability profiles (`core-32` MCU/GPU/PLC, `core-64` CPU/WASM/JVM, `alloc` hosted), reserve optional additive `target_compat`, `resource_facts`, and `opt_deps` fields in [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md), and publish `docs/reference/CRYPTO_ARCHITECTURE.md`.
- **Ownership, suspension, effect polymorphism, regions, and PQC formal models.** Model and prove closure captures (`read`/`edit`/`take`), cancellation + linear `must` conservation, compiler-derived `may_suspend` & higher-order effect polymorphism, task-scoped symbolic regions, `Secret<T>` scrub-on-drop, and `CryptoPolicy` non-downgrade in Quint (with planted negative bugs) and Lean 4 (0 `sorry`/axioms). [Concurrency design](explanation/CONCURRENCY.md)

## Phase 1.1 · Real programs, Stdlib v1 & native PQC

- **Worth kernel follow-up & projection-invariant multi-file CLI.** Indexed `arraySet(edit a[i], j, v)` updates plain nested arrays without a row copy on LLVM; temporary arrays feed `asSlice`; integer branch tails infer contextual widths; `min`/`max`, contextual `Result<Unit, E>` `Ok()`, `leadingZeros`/`trailingZeros`, and kernel-checked Lean bit-shift/variable-divisor lemmas keep verification and native codegen tight (`Int128`/`UInt128` stay in Phase 3). The `sal` CLI accepts a directory or multiple `.sal` projection files merged deterministically into one symbol graph with per-file `path:line:col` diagnostics — strictly with **zero** file-path `import` syntax or filename-dependent semantics (see [Architecture decisions](explanation/ARCHITECTURE_DECISIONS.md#files-are-projections-never-semantics-the-symbol-graph-is-the-sole-source-of-truth)).
- **Borrowed buffers and specifications.** Track `edit Slice<T>` (`asEditSlice`, `sliceSet`) and aggregate-element `Slice` views in `sal emit c` separately from native unboxed `List<T>` under direct ownership. The specification track covers spec-only `forall`, `while` clauses (`invariant`, `decreases`) and companion `proof lean` blocks. Syntax support alone does not certify a loop.
- **Everyday syntax, namespaces, control flow, tests & proof-to-code oracle.** Keep purity as the default and public contracts explicit. Add `var`, `for x in ...` loops, `break`, `continue`, ranges (`0..n`), expression-valued `match` and `if` (with internal `Never` diverging type), disjoint field-path MVS aliasing (`edit bank.low, edit bank.high`), bitwise operators (`&`, `|`, `^`, `<<`, `>>`, rotates), and 32-bit array indices/`arraySet`/literals. Drop standalone `do` in function bodies while keeping `end`-closed blocks. Add logical **namespaces / components** with `public`/`private` visibility (stored on symbols, never disk folders) to prevent name collisions in flat stores, plus built-in `test "name" ... end` declarations, `assert`/`assertEq`, and a `sal test` runner. Pair the executable Lean `BatchChecker`/`BatchPolicy` conformance oracle + Quint trace replay directly against the final Phase 1 checker. [Syntax sketches](../README.md#phase-1-planned)
- **Generics, recursive types, `Result`/`try`, structural traits & deterministic containers.** Use Gleam-style lowercase opaque type parameters and explicit behavior arguments. Lower `Option<T>`, `Result<T, E>`, ergonomic `try` with concrete typed error mapping/context wrapping (`mapErr` / `withContext` over typed `choice` + `Own<E>`, no dynamic trait-object boxing), unique value-semantic recursive types (`Own<T>` / indirect variants with iterative stack-safe drop for `JsonValue`, ASTs, and trees), structural `Eq`/`Hash`/`Ord` on `record`/`choice`/`unit`, typed `List`/`Map`/`Set`/`Queue`/`Pool` (with `Map` and `Set` deterministic by default via insertion-ordered O(1) tables for hashing, JSON, projections, and DST), struct/niche packing, and zero-copy borrowed **`Slice<T>`** and **`StrSlice`** once through `SAL-MIR` (incrementally migrating WASM and source emitters onto `SAL-MIR`) before Stdlib v1. Specialize for concrete types and cache by symbol, types, and dependency contracts.
- **Checked closures.** Check `read`, `edit`, and `take` captures with effect/`may_suspend` polymorphism and linear `must` conservation.
- **Direct ownership & `Secret<T>` zeroization.** Replace the Phase 0 mutex-protected handle table with direct ownership, uniqueness inference so exclusive owners reuse storage in place, and mandatory volatile zeroization on `Secret<T>` drop.
- **Solid FFI, clean debugging, canonical `sal fmt` & compiler scale gate.** Provide typed `extern` C ABI boundaries behind `effects [ffi]`, clear diagnostics with source spans, clean stack traces / DWARF debug info (`-g`), canonical `sal fmt` + byte-deterministic `.sal` projection (keeping `SalStore` canonical while `.sal` serves Git/GitHub diffs cleanly), CI binary-size budgets (`< 2 KB` WASM, `< 1.5 KB` MCU `.text`), and a **`--release` 10k-symbol compiler benchmark gate against `main`** (tracking cold compile time, 1-symbol incremental check/emit time, and binary size; `.salstore` DB-size gating joins in Phase 2).
- **Stdlib v1 (OS, IPC, data & native PQC).** Ship:
  - **CLI & OS:** `args()`, `envVar()`, `cwd()`, `exit(code)`, buffered `stdin`/`stdout`/`stderr`, and a safe pollable `SIGINT`/`SIGTERM` shutdown flag (`installShutdownFlag()` / `shutdownRequested() -> Bool`, keeping `must record` cleanup synchronous until Phase 3 cancellation).
  - **IPC & subprocesses:** POSIX `must record UnixListener` / `UnixStream` behind `effects [io, net]` (Windows named pipes follow Windows CI in Phase 2/3) and deadlock-free `must record ChildProcess` (`spawn`, `runWithTimeout` via `poll()` in `sal-rt`, kill/wait) behind `effects [io]`.
  - **Filesystem:** read/write, `readDir`/`walk`, `mkdirAll`, `stat`, `tempFile`, atomic write-then-rename, and file locking (`flock`).
  - **Data, text & logging:** `ByteBuf` (LE/BE binary read/write, length-prefixed framing), fallible UTF-8 `Bytes <-> String`, `hex`/`base64`, fast non-crypto hashing (`xxHash`/`SipHash`), `format(...)` / string interpolation, `parseInt`/`parseFloat`/`parseDecimal`, string/slice ops (`split`, `trim`, `startsWith`, `contains`, `replace`, `join`), deterministic JSON, monotonic `Time`, and `stdlib::log` (`effects [log]`).
  - **Networking, crypto & storage:** HTTP/PQ-first TLS (pure-Rust `rustls` prioritizing `X25519MLKEM768`), vendor-neutral `stdlib::crypto` (`CryptoProvider` backed by open-source `libcrux` with `CryptoPolicy.PostQuantumStrict`), and SQLite (`must record Transaction`).

## Phase 2 · Daily-driver tooling and native SACE

- **Integrated CLI, manifest and LSP.** Plug `SalAdapter` into the SACE host extension boundary. Support in-memory parsing, `validate_scoped`, canonical comment-preserving `.sal` projection, a canonical project/workspace manifest (stored in `SalStore`, projected for Git, declaring package name, targets, dependency `ContentKey`s, and C FFI link flags such as `-lsqlite3`), and commands to check, run, build, test, fmt, and inspect dependencies. Map diagnostics to symbol spans and suggest concrete fixes for common mistakes.
- **Named refined/bounded integer types.** Allow named domain-bounded aliases such as `type UInt24 = UInt32 where self <= 0xFFFFFF` and `type Int24 = Int32 where self >= -0x800000 and self <= 0x7FFFFF` (with common stdlib aliases `UInt24`, `Int24`, `UInt48`, `Port` and exact-width `ByteBuf` pack/unpack). Bounds propagate automatically into checker, SMT, and Lean proofs while lowering to native hardware widths (`UInt32`/`Int32`/`UInt64`) with zero backend multiplication.
- **Zero-`#ifdef` per-target implementations.** Allow one checked symbol contract to carry a portable `default` body plus optional `target(wgsl)` / `target(nvptx)` / `target(amdgpu)` / `target(metal)` / `target(c, native, rust, swift)` overrides checked against the exact same contract.
- **Symbol-addressed packages.** Layer package boundaries on top of Phase 1.1's projection-invariant multi-file loader: resolve cross-package dependencies reproducibly by logical `namespace`, BLAKE3/SHA3 `ContentKey`s, ML-DSA/SLH-DSA signed certificates, and public symbol contracts through the [SalStore v1 contract](reference/SYMBOL_STORE_CONTRACT.md) — never by disk paths.
- **Flagship application.** Build the HTTP and database service and dogfood a tiny, pure, single-path **SACE Core** in SAL on Stdlib v1 (one pure commit engine shared by in-memory and SQLite backends, projection metadata separate from `SymId`, compiler/oracle as sole authority, verified against both SAL and a dynamic file-projected adapter with `--release` perf/DB-size gates). Complete its concurrent workload in Phase 3.

## Phase 3 · Structured concurrency and platform bridges

- **Lightweight fibers & task-scoped regions.** Use Go/Loom-style fibers for calls with `effects [io, net]`. Parent scopes own child tasks, task-scoped scratch regions, cancellation, and joins. Use deterministic simulation testing (DST) to replay scheduling and injected faults.
- **Hardware, memory-space & AI/quantization data types.** Add `Int128`/`UInt128`/`Char`, `Atomic<T>`, `Mmio<T>` + typed `flags` bitmasks (`effects [hw]`), cache/Tensor alignment (`align(N)`), distinct memory-space slice types (`DeviceSlice<T>`, `WorkgroupSlice<T>`, `PinnedSlice<T>` — preventing host/device pointer confusion at compile time with zero-copy bridges on Apple Silicon unified memory), zero-copy strided `TensorView<T, Rank>`, CPU SIMD vectors (`Vec2f`..`Vec4i`, `Simd<T, N>` across NEON/AVX2/AVX-512/SVE/RVV), low-precision AI scalars (`Float16`, `BFloat16`, `Float8E4M3`/`E5M2`, `Float6`, `Float4`, `PackedInt4`/`PackedInt2`), composable block-scaled quantization (`BlockQuant<Elem, Scale, GroupSize>` covering OCP `MXFP8`/`MXFP6`/`MXFP4`, Blackwell `NVFP4`, GPTQ/AWQ/GGUF without hardcoding dozens of compiler primitives), and explicit mixed-precision accumulator contracts (`Float32`/`Int32`, IEEE-754 deterministic by default with opt-in `fast_math`).
- **4-backend GPU compute stack & proved GPU safety.** Lower one verified SAL kernel across **LLVM `nvptx64`** (NVIDIA RTX 40/50 + A100/H100/H200/B200 via `libcuda`, zero CUDA C++ required), **LLVM `amdgcn`** (AMD Radeon + MI300X/MI325X/MI350 ROCm), **Apple Metal (`MSL`)**, and universal **WGSL / SPIR-V** (Intel, mobile, consoles, browsers). Provide workgroup compute primitives (`globalId`, `localId`, shared `workgroup` SRAM tiles, `workgroupBarrier`), compile-time proofs of tile bounds, MVS non-aliasing, and warp-uniform barrier reachability (eliding 100% of GPU inner-loop bounds traps), plus typed multi-GPU collective bindings (`AllReduce`, `AllGather`, `ReduceScatter`, `AllToAll` over `NCCL`/`RCCL`/`RDMA` behind `effects [net, hw]`, testable via DST).
- **Compile-time guarantees.** Enforce decidable `guarantees` contracts such as `alloc = 0`, `rc = 0`, `locks = 0`, `no_recursion`, `static_scratch <= N`, and `deterministic`. Reject builds that can no longer establish a declared guarantee.
- **Platform hosts.** Package WASM (`wasm-opt -Oz`), WebGPU, and JavaScript for browsers, Swift bindings for iOS, Kotlin bindings for Android, embedded C11/RTOS headers + PLC scan loops, and NDA-friendly static C11/LLVM libs + WGSL shaders for game consoles. [UI and HMI design](reference/UI_AND_HMI_ARCHITECTURE.md)
- **Development hot-swap.** Integrate epoch-pinned dispatch with SACE. Active calls keep their entered version, and incompatible replacements leave existing dispatch intact.

## Phase 4+ · Optimization and public v0.1

Profile the flagship workload. Add optimizations selectively where measurements justify them.

- **Storage, range proofs, branchless lowering & certified fusion.** Add static value-range / interval proof check elimination, branchless scalar `select` lowering (preventing x86 branch mispredicts and GPU warp divergence), scratch-arena escape analysis, caller destination-passing, AoS-to-SoA layout specialization, static HBM arena planning, and certified cross-symbol pure pipeline fusion over `SAL-MIR` (FlashAttention-style fusion keeping intermediates in SRAM/registers).
- **Data-center GPU execution, matrix units & suspension.** Track inlining and region dependencies in an `OptDep` graph. Lower hot paths to stackless continuations using `may_suspend`, map matrix contracts to hardware matrix units (**NVIDIA PTX `mma`/`wgmma`**, **AMD `MFMA`**, **Apple `simdgroup_matrix`**, **Vulkan `VK_KHR_cooperative_matrix`**), support async double-buffered HBM→SRAM pipelining (`cp.async` / Hopper-Blackwell TMA), and emit static GPU execution graphs and persistent kernels to eliminate host launch overhead.
- **Inspection, verification & release.** Add `sal build --inspect` (LLVM/PTX/AMDGCN/Metal dump, register count, shared-SRAM bytes, warp occupancy, and CPU↔GPU bit-exact differential testing). Prove selected compiler passes in Lean 4. Publish release packages, reproducible examples, and a supported target matrix.

## Longer-term research

- Bootstrap a SAL compiler stored as symbols. Compare successive compiler stages for a fixed point before retiring the Rust bootstrap compiler.

[Documentation hub](README.md) · [Architecture decisions](explanation/ARCHITECTURE_DECISIONS.md)
