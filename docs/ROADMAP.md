<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL roadmap

SAL compiles one typed, symbol-addressed core to 10 execution targets plus kernel-checked Lean 4.36 proofs.

| Phase | Status | Summary |
| --- | --- | --- |
| 0 · Foundation & verification | Complete | Checked core (types, units, MVS, effects, `must`, secrets), prototype CLI, `SalAdapter`, and 10 live targets verified in AWS Run 4 (`0` bugs). |
| Stage A · Stress-suite sweep | Complete | Closed all 8 P0 and targeted P1/P2 GPU/WGSL, keyword-escaping, contract, and OOB trap bugs across 5 hardware platforms. |
| 1.0 · `SAL-MIR`, tiers & models | Complete | Structured typed `SAL-MIR`, LLVM IR `--release`/`--size`, capability profiles, `SalStore v1` additive fields, and Quint/Lean closure/region/crypto models. |
| Verification · Phases 0–4B | Complete | `FIR` v2.5, standalone `sal prove` (Tier 0 + Z3/Bitwuzla + HMAC cache), `sal emit lean --prove`, `sal test`/`law`, and `--proofs` certified check elision. |
| 1.1 · Real programs & Stdlib v1 | In progress | Language ergonomics, views, generics, closures, and proofs shipped; direct ownership, `Secret<T>` zeroization, `sal fmt`, `-g`, budgets, and Stdlib v1 remain. |
| 2 · Daily-driver tooling & SACE | Planned | Integrated SACE LSP/manifest, refined bounded integers (`UInt24`/`Int24`), `target(...)` overrides, symbol packages, and SACE Core in SAL. |
| 3 · Concurrency & platform hosts | Planned | Lightweight fibers + DST, `Char`, hardware/memory-space/SIMD/AI types, 4-backend GPU compute, `guarantees`, hot-swap, and packaged hosts. |
| 4+ · Optimization & public v0.1 | Planned | Matrix-unit lowering, async HBM→SRAM pipelining, static GPU graphs, certified kernel fusion, `sal build --inspect`, and v0.1 packages. |

See [Verification evidence](explanation/FORMAL_VERIFICATION.md), [Safety drives speed](explanation/SAFETY_DRIVES_SPEED.md), [Proof-carrying compilation](papers/PROOF_CARRYING_COMPILATION.md), and [Verified core and SACE](papers/VERIFIED_CORE_AND_SACE.md).

## Verification track · Phases 0–4B shipped

- **Multi-tier prover:** Standalone `sal prove` checks contracts and safety obligations with Tier 0 reasoning, Bitwuzla/Z3 SMT, and an HMAC-authenticated cache. No SACE server is required.
- **Lean 4.36 extraction & property testing:** `sal emit lean --prove` kernel-checks extracted proofs in Lean 4.36 (plus companion `proof lean A.B.name` theorems). `sal test` property-tests and exhaustively checks `law` declarations (passing samples are not proofs).
- **Certified check elision:** `sal prove --lean --emit-facts f.facts` feeds `sal build --release --proofs f.facts` so kernel-proved checks disappear while stale or unmatched facts fail closed. SMT-only elision requires explicit opt-in (`--elide=smt`). [Proving and testing guide](guides/PROVING_AND_TESTING.md)

## Data-type roadmap

| Category | Shipped (Phase 0–1.1) | Planned (Phase 2–3) |
| --- | --- | --- |
| Core scalars | `Bool`, `Unit`, `Int8/16/32/64/128`, `UInt8/16/32/64/128`, `Float32/64`, `Decimal` (128-bit exact) | `Char` |
| Bounded / domain ints | Contract `requires` bounds | Refined bounded integer types (`type UInt24 = UInt32 where self <= 0xFFFFFF`; stdlib `UInt24`, `Int24`, `UInt48`, `Port`) |
| Memory, views & ownership | `String`, `Bytes`, `Array<T, N>`, `Slice<T>`, `edit Slice<T>`, `StrSlice`, `List`, `Map`, `Set`, `Queue`, `Pool`, `Option`, `Result`, `Own<T>`, `Secret<T>`, `record`, `must record`, `choice`, `unit` | `align(N)`, distinct memory spaces (`DeviceSlice<T>`, `WorkgroupSlice<T>`, `PinnedSlice<T>`), strided `TensorView<T, Rank>` |
| Hardware & concurrency | — | `Atomic<T>`, `Mmio<T>`, typed `flags` bitmasks |
| CPU SIMD | LLVM auto-vectorization | `Vec2f`..`Vec4i`, generic `Simd<T, N>` (NEON, AVX2/AVX-512, SVE, RVV) |
| AI / ML & quantization | `Float32`, `Float64` | `Float16`, `BFloat16`, `Float8E4M3`/`E5M2`, `Float6`, `Float4`, `PackedInt4`/`PackedInt2`, `BlockQuant<Elem, Scale, GroupSize>`, mixed-precision accumulators |
| 256-bit+ / crypto / DSP | `Array<UInt8, 32>` & `record`s | Stdlib value `record`s (`UInt256`, `Hash256`, `Complex<T>`) |

## Phase 1.1 · Real programs, Stdlib v1 & native PQC

### Shipped in Phase 1.1

- **IR, native codegen & verification:** Structured `SAL-MIR`, LLVM IR `--release` (`-O3`) and `--size` (`-Oz`) builds with branchless `select` and interval/proof-driven elision, `FIR` v2.5, `sal prove`, `sal emit lean --prove`, and `sal test` (`test` + `law`).
- **Types, views & ownership:** `Int128`/`UInt128`, borrowed `Slice<T>` / `edit Slice<T>` / `StrSlice`, recursive `Own<T>`, generics with specialization, closures (`read`/`edit`/`take` captures + effect/`may_suspend` polymorphism), structural `Eq`/`Ord`/`Hash`, and `Option`/`Result`/`try`.
- **Everyday syntax & CLI:** Bitwise operators plus `leadingZeros`/`trailingZeros`/`popCount`, `min`/`max`, `var`, `for` ranges, `break`/`continue`, expression `if`/`match`, `[v; N]` repeat arrays, disjoint field-path & nested indexed `arraySet`, namespaces (`public`/`private`), and projection-invariant multi-file CLI loading (zero file `import`s).

### Remaining in Phase 1.1

- **Direct ownership:** Replace the Phase 0 mutex-protected handle table with direct ownership and uniqueness inference so exclusive owners reuse storage in place.
- **Multi-word container elements (`SAL-7`, planned for 1.1.4):** Store `record`, `choice` (incl. `Option`/`Result`), `Array<T, N>`, and 128-bit (`Int128`/`UInt128`) elements in `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, and `Pool<T>` via stride-aware / boxed container slots across the native runtimes, C11, LLVM, Cranelift, WASM, and `sal-burnin`. Until then `sal check` rejects them with a one-word-slot diagnostic (store a scalar `UInt64`/`Int` index, a `unit`, or a container handle).
- **`Secret<T>` volatile zeroization:** Enforce mandatory volatile scrub-on-drop in native codegen (formalized today in `proofs/SAL/Phase1/CryptoSecret.lean` and `models/sal_crypto_*.qnt`).
- **Tooling & debugging:** Canonical `sal fmt` CLI with byte-deterministic `.sal` projection, DWARF debug info (`-g`), clean stack traces, and typed `extern` C ABI polish behind `effects [ffi]`.
- **Performance & size budgets:** Lock CI binary-size gates (`< 2 KB` WASM, `< 1.5 KB` MCU `.text`) and a `--release` 10k-symbol compiler speed gate against `main`.
- **Stdlib v1:**
  - *CLI, OS & filesystem:* `args()`, `envVar()`, `cwd()`, `exit`, stdio, pollable shutdown flag, directory walk, atomic write-then-rename, and `flock`.
  - *IPC & subprocesses:* POSIX `must record UnixListener`/`UnixStream` (`effects [io, net]`) and deadlock-free `must record ChildProcess` (`effects [io]`).
  - *Data, text & logging:* `ByteBuf`, fallible UTF-8, `hex`/`base64`, `xxHash`/`SipHash`, string formatting/parsing, deterministic JSON, monotonic `Time`, and `stdlib::log`.
  - *Networking, PQC & storage:* HTTP + PQ-first TLS (`X25519MLKEM768`), vendor-neutral `stdlib::crypto` (`CryptoPolicy.PostQuantumStrict`), and SQLite (`must record Transaction`). [Planned PQC design](design/FUTURE_ARCHITECTURE.md)

## Phase 2 · Daily-driver tooling and native SACE

- **Integrated CLI, manifest & LSP:** Wire `SalAdapter` into SACE with `validate_scoped`, comment-preserving `.sal` projection, symbol-stored workspace manifests (targets, dependency `ContentKey`s, link flags), and symbol-span diagnostics.
- **Refined bounded integers:** Named domain aliases (`UInt24`, `Int24`, `UInt48`, `Port`) propagating into checker, SMT, and Lean while lowering to native widths with exact `ByteBuf` wire packing.
- **Zero-`#ifdef` target overrides:** One checked symbol contract with a portable `default` body plus optional `target(...)` overrides verified against the same contract.
- **Symbol-addressed packages:** Reproducible cross-package resolution by logical `namespace`, BLAKE3/SHA3 `ContentKey`s, and ML-DSA/SLH-DSA signatures over [SalStore v1](reference/SYMBOL_STORE_CONTRACT.md).
- **Flagship application:** Build the HTTP/database service and dogfood a pure, single-path **SACE Core** in SAL on Stdlib v1 with `--release` performance and DB-size gates.

## Phase 3 · Structured concurrency and platform bridges

- **Fibers & task-scoped regions:** Go/Loom-style fibers for `effects [io, net]` with parent-owned task scopes, scratch regions, cancellation, joins, and deterministic simulation testing (DST). [Concurrency design](explanation/CONCURRENCY.md)
- **Hardware, memory-space & AI types:** Add `Char`, `Atomic<T>`, `Mmio<T>`, typed `flags` (`effects [hw]`), `align(N)`, `DeviceSlice`/`WorkgroupSlice`/`PinnedSlice`, `TensorView<T, Rank>`, CPU SIMD (`Vec2f`..`Vec4i`, `Simd<T, N>`), and low-precision AI scalars + `BlockQuant<Elem, Scale, GroupSize>`.
- **4-backend GPU compute stack:** Lower one verified SAL kernel to LLVM `nvptx64`, LLVM `amdgcn`, Apple Metal (`MSL`), and WGSL/SPIR-V with compile-time tile-bounds, non-aliasing, and warp-uniform barrier proofs plus typed multi-GPU collectives (`NCCL`/`RCCL`/`RDMA`).
- **Compile-time guarantees:** Enforce decidable `guarantees` contracts (`alloc = 0`, `rc = 0`, `locks = 0`, `no_recursion`, `static_scratch <= N`, `deterministic`).
- **Platform hosts & hot-swap:** Package browser WASM/WebGPU/JS, iOS Swift, Android Kotlin, embedded C11/RTOS/PLC headers, console static libs, and SACE epoch-pinned dev hot-swap. [Planned UI/HMI design](design/FUTURE_ARCHITECTURE.md)

## Phase 4+ · Optimization and public v0.1

- **Memory layout & certified fusion:** Scratch-arena escape analysis, caller destination-passing, AoS-to-SoA layout specialization, static HBM arena planning, and certified cross-symbol pure pipeline fusion over `SAL-MIR` (keeping intermediates in SRAM/registers).
- **Data-center GPU & stackless suspension:** `OptDep` inlining/region tracking, `may_suspend` stackless continuations, hardware matrix units (PTX `mma`/`wgmma`, AMD `MFMA`, Apple `simdgroup_matrix`, Vulkan cooperative matrix), async HBM→SRAM pipelining (`cp.async`/TMA), and static GPU execution graphs.
- **Inspection, compiler proofs & v0.1:** Add `sal build --inspect` (LLVM/PTX/AMDGCN/Metal dumps, occupancy, CPU↔GPU parity), prove selected compiler passes in Lean 4, and publish v0.1 release packages.
- **Longer-term research:** Bootstrap a symbol-addressed SAL compiler and compare successive stages for a fixed point before retiring the Rust bootstrap compiler.

[Documentation hub](README.md) · [Future architecture](design/FUTURE_ARCHITECTURE.md)
