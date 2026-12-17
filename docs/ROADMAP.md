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
| Verification · FIR v3 & Waves 4–5B | Complete | `FIR v3` (3.1 `Decimal128`/`sliceSet`, 3.2 `Bytes`/`String`/`List<T>`, 3.3 CoW `Own<T>` recursive ADTs -> Lean 4 `inductive` + `OwnAdt.lean`), standalone `sal prove` (Tier 0 + Z3/Bitwuzla + HMAC cache), `sal emit lean --prove`, `sal test`/`law`, **10/10 `--proofs` targets**, **Wave 4 proof-driven passes** behind the **Batch C2 Fast-Path Firewall**, and **Wave 5B** (`sal emit quint` + `sal test --replay <trace.itf.json>`). |
| 1.1 · Real programs & Stdlib v1 | Complete | Language ergonomics, views, generics, closures, proofs, direct ownership, `SAL-7` multi-word containers, `Secret<T>` zeroization, `sal fmt`, `-g`, CI budgets, and Stdlib v1 (15 `stdlib::*` namespaces with PQ-first TLS 1.3 and SQLite, 1.1.5). |
| 2 · Daily-driver tooling, Web SPA, SACE & bootstrap | In progress | **Shipped:** workspace manifests (`sal.manifest.json`, `--diag-format=json`), refined bounded integers, `target(...)` overrides, pure-SAL `sal-pkg` (PQ certs + `SalStore`), **Stages 1–3 Web SPA & WebGPU/WebGL2 stack** (lazy WASM heap, `sal-ui`/`sal-web` DOM + `gpu.mjs` islands, `SalFrame.state`, `RouteTable`, UX/realtime `AppCmd`s, `ChildKind::Str`, `sal build --target web`), and **Pre-Bootstrap Waves 1–5** (durable `stdlib::fs`, CoW `Own<T>`, `FIR v3`, Wave 4 passes, Wave 5B Quint/ITF, Batch C2). **Next:** `sal-lang.pages.dev`, `PickFile`/`DownloadBlob`, `--prerender` SSG, `sal dev`, SAL LSP, SACE Core in SAL, and self-hosted bootstrap. |
| 3 · Concurrency & platform hosts | Planned | 2-state signed RC (`mark_shared`), structured fibers + `EpochWake`/`Channel<T>` + DST, `parMapOrdered`/`parFold`, DST storage crash simulator, `Char`/hardware/SIMD/AI types, 4-backend GPU compute, `guarantees`, native SwiftUI/Compose/HMI hosts, and hot-swap. |
| 4+ · Optimization & public v0.1 | Planned | Cross-symbol GPU/SRAM fusion, AoS-to-SoA, matrix-unit lowering, async HBM→SRAM pipelining, static GPU graphs, mutual-fn recursion in Lean extraction, `sal build --inspect`, optional source-emitter heap support, and v0.1 packages. |

See [Verification evidence](explanation/FORMAL_VERIFICATION.md), [Safety drives speed](explanation/SAFETY_DRIVES_SPEED.md), [Proof-carrying compilation](papers/PROOF_CARRYING_COMPILATION.md), and [Verified core and SACE](papers/VERIFIED_CORE_AND_SACE.md).

## Verification track · FIR v3, 10/10 `--proofs` & Waves 4–5B shipped

- **Multi-tier prover:** Standalone `sal prove` checks contracts and safety obligations with Tier 0 reasoning, Bitwuzla/Z3 SMT, and an HMAC-authenticated cache. No SACE server is required.
- **`FIR v3` & Lean 4.36 extraction:** `FIR v3` spans 3.1 (`Decimal128`/`sliceSet`), 3.2 (`Bytes`/`String`/`List<T>`), and 3.3 (CoW `Own<T>` recursive ADTs lowered directly to Lean 4 `inductive` types + `OwnAdt.lean`). `sal emit lean --prove` kernel-checks extracted proofs in Lean 4.36 (plus companion `proof lean A.B.name` theorems); `sal test` property-tests and exhaustively checks `law` declarations (passing samples are not proofs).
- **Certified check elision (10/10 `--proofs` targets):** `sal prove --lean --emit-facts f.facts` feeds `sal build --release --proofs f.facts` across all **10/10 targets** (WASM, LLVM, C11, WGSL, PLC ST, Cranelift JIT/AOT, Rust, Swift 6, Kotlin, ES2022 JS) so kernel-proved checks disappear while stale or unmatched facts fail closed. SMT-only elision requires explicit opt-in (`--elide=smt`). [Proving and testing guide](guides/PROVING_AND_TESTING.md)
- **Wave 4 proof-driven passes & Batch C2 Fast-Path Firewall:** Wave 4A Variant Erasure, 4B-1 Stack Promo & Zero-Heap, 4B-2 Exclusive CoW, 4C Proved Int Narrowing, and 4D Loop Fusion & Constant Specialization all execute behind the fail-closed **Batch C2 Fast-Path Firewall**.
- **Wave 5B Quint/ITF bridge:** `sal emit quint` extracts pure SAL state machines to Quint, and `sal test --replay <trace.itf.json>` replays Apalache/Quint ITF counterexample traces directly against compiled SAL code.

## Data-type roadmap

| Category | Shipped (Phase 0–1.1) | Planned (Phase 2–3) |
| --- | --- | --- |
| Core scalars | `Bool`, `Unit`, `Int8/16/32/64/128`, `UInt8/16/32/64/128`, `Float32/64`, `Decimal` (128-bit exact) | `Char` |
| Bounded / domain ints | Contract `requires` bounds + refined aliases (`type Port = UInt16 where self >= 1 and self <= 65535`, `stdlib::bytes::bounded`) | — |
| Memory, views & ownership | `String`, `Bytes`, `Array<T, N>`, `Slice<T>`, `edit Slice<T>`, `StrSlice`, `List`, `Map`, `Set`, `Queue`, `Pool`, `Option`, `Result`, `Own<T>`, `Secret<T>`, `record`, `must record`, `choice`, `unit` | `align(N)`, distinct memory spaces (`DeviceSlice<T>`, `WorkgroupSlice<T>`, `PinnedSlice<T>`), strided `TensorView<T, Rank>` |
| Hardware & concurrency | — | `Atomic<T>`, `Mmio<T>`, typed `flags` bitmasks |
| CPU SIMD | LLVM auto-vectorization | `Vec2f`..`Vec4i`, generic `Simd<T, N>` (NEON, AVX2/AVX-512, SVE, RVV) |
| AI / ML & quantization | `Float32`, `Float64` | `Float16`, `BFloat16`, `Float8E4M3`/`E5M2`, `Float6`, `Float4`, `PackedInt4`/`PackedInt2`, `BlockQuant<Elem, Scale, GroupSize>`, mixed-precision accumulators |
| 256-bit+ / crypto / DSP | `Array<UInt8, 32>` & `record`s | Stdlib value `record`s (`UInt256`, `Hash256`, `Complex<T>`) |

## Phase 1.1 · Real programs, Stdlib v1 & native PQC (complete)

### Shipped in Phase 1.1

- **IR, native codegen & verification:** Structured `SAL-MIR`, LLVM IR `--release` (`-O3`) and `--size` (`-Oz`) builds with branchless `select` and interval/proof-driven elision, `FIR` v2.5, `sal prove`, `sal emit lean --prove`, and `sal test` (`test` + `law`).
- **Types, views & ownership:** `Int128`/`UInt128`, borrowed `Slice<T>` / `edit Slice<T>` / `StrSlice`, recursive `Own<T>`, generics with specialization, closures (`read`/`edit`/`take` captures + effect/`may_suspend` polymorphism), structural `Eq`/`Ord`/`Hash`, and `Option`/`Result`/`try`.
- **Everyday syntax & CLI:** Bitwise operators plus `leadingZeros`/`trailingZeros`/`popCount`, `min`/`max`, `var`, `for` ranges, `break`/`continue`, expression `if`/`match`, `[v; N]` repeat arrays, disjoint field-path & nested indexed `arraySet`, namespaces (`public`/`private`), and projection-invariant multi-file CLI loading (zero file `import`s).
- **Direct ownership (1.1.4):** Uniqueness inference over `SAL-MIR` (`own_pass`) lowers provably exclusive `List`/`Map`/`Set`/`Queue` mutations and drops to in-place `*_unique` / `*_drop_direct` runtime entry points in the Cranelift JIT/AOT and LLVM backends; aliased, cloned, branch-joined and slice-borrowed handles keep copy-on-write. [Design](design/SAL_1_1_4_OWNERSHIP.md)
- **Multi-word container elements (`SAL-7`, 1.1.4):** `record`, `choice` (incl. `Option`/`Result`), `Array<T, N>`, and `Int128`/`UInt128` elements in `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, and `Pool<T>` via stride-aware / boxed slots in the native runtime, LLVM, Cranelift JIT/AOT, and the C11/Rust/JS emitters; WASM builds kept failing closed on heap containers in 1.1.4 (lifted in Phase 2 by the lazy WASM heap). [Design](design/SAL_1_1_4_CONTAINERS.md)
- **`Secret<T>` volatile zeroization (1.1.4):** Mandatory volatile scrub-on-drop of `Secret<T>` storage in native codegen, matching `proofs/SAL/Phase1/CryptoSecret.lean` and `models/sal_crypto_*.qnt`.
- **Tooling & debugging (1.1.4):** Canonical, byte-deterministic `sal fmt` (`--check` / `--stdout`, comment-safe refusal), DWARF v5 `-g` with located traps (`fn@file:line:col: <fault>`), and typed `extern` C ABI calls behind `effects [ffi]`. [Design](design/SAL_1_1_4_SECRET_AND_TOOLING.md)
- **Performance & size budgets (1.1.4):** CI gates for binary size (`< 2 KB` WASM, `< 1.5 KB` MCU `-Oz` `.text`) and the `--release` 10k-symbol compile speed (`crates/sal-cli/tests/ci_budgets.rs`).
- **Stdlib v1 (1.1.5):** 15 `stdlib::*` namespaces (77 `.sal` files, 398 public functions, 179 tests + 70 laws) loaded with `--stdlib[=<dir>]`, backed by 166 `sal_std_*` C-ABI exports in `sal-stdlib-ffi` (JIT symbols in `sal`, `libsal_stdlib_ffi.a` for linked objects). [Design](design/SAL_1_1_5_STDLIB.md)
  - *Data, text & logging:* `bytes` (`ByteWriter`/`ByteReader`, endian ints, varints), fallible `utf8`, `encoding` (hex, base64/base64url), `hash` (xxHash64, SipHash-2-4, CRC32, FNV-1a), `text` (format/parse/split/trim), deterministic canonical `json`, monotonic `time`, and structured `log`.
  - *CLI, OS & filesystem:* `os` (`args()`, `envVar()`, `cwd()`, `exit`, stdio, pollable shutdown flag) and `fs` (atomic write-then-rename, `walkDir`, linear `FileLock` over `flock`).
  - *IPC & subprocesses:* linear `UnixListener`/`UnixStream` (`effects [io, net]`) and deadlock-free `ChildProcess` / `runCapture` (`effects [io]`).
  - *Networking, PQC & storage:* `stdlib::crypto` (ML-KEM, ML-DSA, SLH-DSA, SHA-3, BLAKE3, AEAD, linear `EphemeralNonce`/`KeyRing`, `CryptoPolicy::PostQuantumStrict`), quarantined `stdlib::crypto::compat`, HTTP + PQ-first TLS 1.3 (`X25519MLKEM768`), and bundled SQLite (linear `Connection`/`Transaction`); zero AWS-LC and zero OpenSSL. [PQC design](design/FUTURE_ARCHITECTURE.md)
  - *Fast SAL-only dev loop:* `burnin/stdlib_sal.sh` runs `sal check` + `sal test` over `stdlib/` with a prebuilt `sal`, so `.sal` edits skip Cargo.
  - *Flagship gate:* `crates/sal-cli/tests/s115_stdlib_flagship.rs` runs one program over all 15 namespaces in the Cranelift JIT and as a standalone LLVM `-O3` executable linked with `libsal_stdlib_ffi.a` + `libsal_rt.a`.

## Phase 2 · Daily-driver tooling and native SACE (in progress)

- **Integrated CLI & workspace manifest (shipped):** `sal.manifest.json` (`--manifest`, auto-discovery, target verification, link flags), structured JSON diagnostics (`--diag-format=json`), and `SalAdapter` symbol integration.
- **Refined bounded integers (shipped):** `type Name = BaseInt where <pred>` domain aliases propagating into checker, MIR guards, SMT, and Lean, plus `stdlib/bytes/bounded.sal` (`UInt24`, `Int24`, `UInt48`, `Port` wire packing).
- **Zero-`#ifdef` target overrides (shipped):** One checked symbol contract with a portable `default` body plus optional `target(...)` overrides verified against the same contract.
- **Symbol-addressed packages (shipped in pure SAL):** `packages/sal-pkg/` implements `SalStore`, BLAKE3/SHA3-256 `ContentKey` hashing, `PostQuantumStrict` ML-DSA-65/SLH-DSA-128s certificates, and PQ-HTTPS registry resolution over [SalStore v1](reference/SYMBOL_STORE_CONTRACT.md).
- **SAL Web & SPA stack (Stages 1–3 & polish shipped):** [Phase 2 web & SPA plan](design/PHASE_2_WEB_SPA.md)
  - *Shipped:* Stage 1 lazy WASM heap (all 8 container families, `SAL-7`, generational ABA-safe handles, stdlib parity, zero-alloc WASM still `10,065 B` bit-for-bit); Stage 2 platform-neutral `packages/sal-ui` + `packages/sal-web` keyed DOM host (zero `innerHTML`) and WebGPU/WebGL2 `gpu.mjs` islands; Stage 3 `sal build --target web` multi-chunk lazy bundler; pure `SalFrame.state` + 2-arg `salAppEvent(state, eventJson)` (zero mutable globals); typed `RouteTable` router (`:param`, `*rest`, `buildHref`, redirects, query sync, route-linked prefetch, scroll restoration); `textarea`/`select`/`dialog`/`divider` + `ariaLabel`; UX and realtime `AppCmd`s (`SetTheme`/`SetTimeout`/`Focus`/`ScrollTo`/`SetMeta`/`ShortcutAdd`, browser `Ws*`/`Sse*`); manifest `stylesheets`/`favicon`/`description`/`shaders`/`fullscreen`; and `ChildKind::Str` container string ownership (zero string leaks on native and WASM).
  - *Next:* Stage 4 `sal-lang.pages.dev`, `PickFile`/`DownloadBlob` (allowlisted, size-capped, no ambient FS), `sal build --target web --prerender` static SSG with WASM take-over, and the zero-Node `sal dev` live-reload server.
- **Pre-Bootstrap Waves 1–5 (shipped):** Durable `stdlib::fs` (`Ordered` vs. `PowerLoss`, linear `StagedWrite`→`SyncedWrite`), CoW `Own<T>` on `CowTable` with `own_pass` direct-ownership fast path, `FIR v3` (3.1 `Decimal128`/`sliceSet`, 3.2 `Bytes`/`String`/`List<T>`, 3.3 CoW `Own<T>` recursive ADTs -> Lean 4 `inductive` + `OwnAdt.lean`), Wave 4 proof-driven passes (4A Variant Erasure, 4B-1 Stack Promo & Zero-Heap, 4B-2 Exclusive CoW, 4C Proved Int Narrowing, 4D Loop Fusion & Constant Specialization) behind the **Batch C2 Fast-Path Firewall**, and Wave 5B (`sal emit quint` + `sal test --replay <trace.itf.json>`). [Systems architecture plan](design/SYSTEMS_ARCHITECTURE_PLAN.md)
- **SAL LSP (next):** Editor language server (`sal lsp` + VS Code integration) for real-time diagnostics, hover, go-to-definition, find-references, rename, completions, and format-on-save (scheduled behind the web stack since SACE `sgp` + `sal check` already cover agent workflows).
- **Flagship application — SACE Core (next):** Build the HTTP/database service and dogfood a pure, single-path **SACE Core** in SAL on Stdlib v1 with `--release` performance and DB-size gates.
- **Self-hosted SAL compiler bootstrap (next, after Phase 2.1):** Bootstrap the symbol-addressed SAL compiler in SAL itself immediately after Phase 2.1 (leveraging SAL's `< 1 s` / 10k-symbol compile speed, Lean 4 kernel proofs, and SAL-only `compiler_sal` dev/test suites that skip Cargo during `.sal` iteration), comparing successive bootstrap stages for a fixed point.

## Phase 3 · Structured concurrency and platform bridges

- **2-state signed RC, structured concurrency & DST:** Upgrade heap refcounts to Lean-4-style 2-state signed RC (`+rc` non-atomic local / `-rc` atomic cross-thread via `O(Δ)` `mark_shared`), add structured fibers with `EpochWake` + bounded `Channel<T>` + zero-code-change DST, compiler-certified deterministic parallelism (`parMapOrdered` / `parFold`), and the DST storage crash simulator (write reordering, unsynced directory loss, torn writes before `PowerLoss` barriers). [Systems architecture plan](design/SYSTEMS_ARCHITECTURE_PLAN.md) · [Concurrency design](explanation/CONCURRENCY.md)
- **Hardware, memory-space & AI types:** Add `Char`, `Atomic<T>`, `Mmio<T>`, typed `flags` (`effects [hw]`), `align(N)`, `DeviceSlice`/`WorkgroupSlice`/`PinnedSlice`, `TensorView<T, Rank>`, CPU SIMD (`Vec2f`..`Vec4i`, `Simd<T, N>`), and low-precision AI scalars + `BlockQuant<Elem, Scale, GroupSize>`.
- **4-backend GPU compute stack:** Lower one verified SAL kernel to LLVM `nvptx64`, LLVM `amdgcn`, Apple Metal (`MSL`), and WGSL/SPIR-V with compile-time tile-bounds, non-aliasing, and warp-uniform barrier proofs plus typed multi-GPU collectives (`NCCL`/`RCCL`/`RDMA`).
- **Compile-time guarantees:** Enforce decidable `guarantees` contracts (`alloc = 0`, `rc = 0`, `locks = 0`, `no_recursion`, `static_scratch <= N`, `deterministic`).
- **Server-side WebSockets & SSE:** RFC 6455 handshake/framing/masking and streaming SSE responses in `stdlib::http` on structured fibers (thousands of concurrent streams, bounded backpressure, PQ-first TLS), pairing with Phase 2's browser `Ws*`/`Sse*` commands. [Planned web extensions](design/PHASE_2_WEB_SPA.md#planned-web-platform-extensions-post-opening-page)
- **Native/HMI platform hosts, PHP backend & hot-swap:** Extend Phase 2's `sal-ui` / `sal-web` browser DOM & WebGPU stack with native iOS SwiftUI, Android Jetpack Compose (with native macOS/iOS/Android file sheets backing `PickFile`/`DownloadBlob`), industrial HMI `DrawBuf` hosts, embedded C11/RTOS/PLC headers, console static libs, an optional **PHP 7.4–8.5+ emitter** (`sal emit php`, zero-extension pure-PHP checked math + 128-bit `Decimal` for legacy backend strangler-fig/shared-core adoption), and SACE epoch-pinned dev hot-swap. [Planned UI/HMI design](design/FUTURE_ARCHITECTURE.md)

## Phase 4+ · Optimization and public v0.1

- **Memory layout & certified cross-symbol fusion:** Building on the already-shipped **Wave 4 proof-driven passes** (4A Variant Erasure, 4B-1 Stack Promo & Zero-Heap, 4B-2 Exclusive CoW, 4C Proved Int Narrowing, 4D Loop Fusion & Constant Specialization behind Batch C2), add scratch-arena escape analysis, caller destination-passing, AoS-to-SoA layout specialization, static HBM arena planning, and certified cross-symbol GPU/SRAM pipeline fusion over `SAL-MIR` (keeping intermediates in SRAM/registers).
- **Data-center GPU & stackless suspension:** `OptDep` inlining/region tracking, `may_suspend` stackless continuations, hardware matrix units (PTX `mma`/`wgmma`, AMD `MFMA`, Apple `simdgroup_matrix`, Vulkan cooperative matrix), async HBM→SRAM pipelining (`cp.async`/TMA), and static GPU execution graphs.
- **Inspection, compiler proofs & v0.1:** Add `sal build --inspect` (LLVM/PTX/AMDGCN/Metal dumps, occupancy, CPU↔GPU parity), extend Lean 4 extraction with **mutual-function recursion**, prove selected compiler passes in Lean 4, and publish v0.1 release packages.
- **Bootstrap retirement:** Retire the Rust Stage 0 bootstrap compiler once the post-Phase 2.1 self-hosted SAL compiler passes full fixed-point parity and verified-pass gates.
- **Optional source-emitter heap support (potential future):** While Native and WASM remain the primary heap-capable targets (and source emitters stay zero-heap/zero-dependency by default, with WGSL and PLC ST permanently zero-heap), add opt-in `Own<T>` and CoW container lowering to source emitters if needed: **Swift 6** (native CoW containers + `isKnownUniquelyReferenced` `CowBox<T>`), **Rust** (`Rc<T>` + `Rc::make_mut` with iterative `Drop` and `Secret<T>` zeroing), **JavaScript** / **Kotlin** (copy-on-edit host wrappers, keeping `Secret<T>` heap types fail-closed under GC), and opt-in **`sal emit c --heap`** (self-contained `sal_cow_rt.h` for portable desktop/amalgamation builds without affecting zero-`malloc` embedded C11).

[Documentation hub](README.md) · [Future architecture](design/FUTURE_ARCHITECTURE.md)
