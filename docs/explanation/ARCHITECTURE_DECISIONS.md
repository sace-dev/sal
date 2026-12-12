<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Architecture decisions and explicit non-goals

This page records the architectural decisions locked in after Phase 0 and the 15-program multi-hardware stress suite, together with what SAL deliberately chooses **not** to build and why.

## Decisions adopted for Phase 1

### Shared `SAL-MIR` and dual-tier native backend (Cranelift dev/JIT + LLVM IR release/size)
Introduce a thin, backend-agnostic **structured typed middle IR (`SAL-MIR`)** in Phase 1.0 before adding everyday syntax, generics, closures, and direct ownership:
- **Single canonical lowering:** Keep structured `If`/`While`/`Match` control flow while lowering checked arithmetic, casts, `requires`/`ensures`/`old(...)`, `Option`/`Result`/`try`, `must` erasure, MVS `noalias` provenance, drop/zeroize hooks, and lean-binary passes (`--entry` tree-shaking, pure const-eval, shared cold trap stubs, struct/niche packing, and Phase 4 static range-proof check elimination) once so all backends stay thin and never drift.
- **Dev, JIT, and hot-swap (`sal run`, `sal build`):** Cranelift compiles in milliseconds with zero C++ dependencies, preserving fast incremental SACE edits and epoch-pinned hot-swap.
- **Release & Size (`sal build --release [--size]`):** Emit typed LLVM IR (`.ll`) text directly from `SAL-MIR` (propagating `noalias` from MVS, `readonly`, shared `cold` trap stubs, `@llvm.{s,u}{add,sub,mul}.with.overflow.*` hardware overflow intrinsics, volatile zeroization for `Secret<T>`, and DWARF `-g` debug info) and compile via `clang -O3` (`--release`) or `clang -Oz` (`--size`) linked against `libsal_rt.a`.
- **Differential parity:** `sal-burnin` verifies Cranelift JIT against LLVM `-O3`/`-Oz` release binaries bit-for-bit from Phase 1.0 onward so aggressive optimizations can never reorder traps or strip secret scrubbing.

### Zero silent failures and GPU portability
- **Runtime contract enforcement:** All 10 backends enforce `requires` and `ensures` (including `old(...)`) at runtime with deterministic traps or `SAL_FAULT_CODE = 4` on fault-flag targets.
- **No silent OOB sentinels:** Runtime collection/buffer getters (`bytesGet`, `listGet`, `mapGet`, `poolGet`, `stringByteAt`, `stringSlice`) trap deterministically on invalid indices or missing keys rather than returning ambiguous sentinel values (`255`/`0`).
- **Division-free, UB-free GPU runtime (`wgsl_rt.rs`):** Checked integer multiply uses 16-bit split `u32` math, remainder uses `a - (a / b) * b`, `UInt32` literals emit `u` suffixes, and `Float32` division guards against fast-math `0.0 / 0.0` folding so NVIDIA Vulkan, Apple Metal, and WebGPU drivers agree bit-for-bit.

### Zero-`#ifdef` per-target adaptation and real-app glue
- **Entrypoint tree-shaking & capability tiers:** Compile reachable symbols from explicit `--entry` points against formal capability profiles (`core-32`, `core-64`, `alloc`), and support SACE-checked per-target overrides (`target(wgsl)`, `target(c, ...)`) behind one canonical contract in Phase 2.
- **Real-app glue in Phase 1.1:** Land `Slice<T>`, `StrSlice`, internal `Never`, bitwise operators, real `Option`/`Result`/`try` with concrete typed error wrapping (`mapErr`/`withContext`, no dynamic `Box<dyn Error>`), unique value-semantic `Own<T>` (iterative stack-safe drop), deterministic insertion-ordered `Map`/`Set` by default, safe pollable `SIGINT`/`SIGTERM` shutdown flags, POSIX IPC + deadlock-free `ChildProcess` (Windows named pipes follow Windows CI), solid `effects [ffi]` C ABI boundaries, clean debugging/spans/DWARF info, canonical `sal fmt`, and CI binary-size/10k-symbol compiler budgets (`< 2 KB` WASM, `< 1.5 KB` MCU `.text`) before scaling to flagship apps.
- **Hardware & AI data types in Phase 3:** Skip 16-bit legacy CPUs, while supporting `Atomic<T>`, `Mmio<T>` + `flags`, SIMD vectors, `Float16`/`BFloat16`/`Float8E4M3`/`Float8E5M2`/`BlockMXFP4`/`PackedInt4`, `Int128`/`UInt128`/`Char`, and WGSL workgroup primitives.

### Effect and `may_suspend` polymorphism for higher-order functions
Higher-order functions (`map`, `filter`, `sort`) inherit their callback's `effects` and compiler-derived `may_suspend` bit. This prevents function coloring from re-entering through generic library APIs without duplicating pure, effectful, and suspending variants.

### Task-scoped symbolic memory regions
Model symbolic regions (`scratch: temporary`, `result: caller_owned`, `task_scope: parent_owned`) alongside ownership and cancellation in Phase 1.0, and reserve `resource_facts` and `opt_deps` in `SalStore v1`. Structured concurrency guarantees child tasks cannot outlive their parent scope, enabling O(1) collective arena reclamation in Phase 3 without reworking Phase 1 direct ownership.

### Executable proof-to-code conformance bridge
Keep 100% of Lean 4 proofs (0 `sorry`, 0 custom axioms) and extend `sal-batch-oracle` with executable checker and policy queries (`BatchChecker`, `BatchPolicy`) plus Quint trace replay checks paired with the final Phase 1.1.1 disjoint field-path MVS checker so drift breaks CI immediately without writing the oracle twice.

### Disjoint field-path MVS and hardware-speed checked arithmetic
- Upgrade MVS alias checks from root-variable granularity to disjoint field-path prefix checks (`edit bank.low, edit bank.high`), adding zero runtime cost while unlocking independent `noalias` / `*restrict` pointers.
- Use GCC/Clang `__builtin_*_overflow` in `emit/c_runtime.rs` (with portable C11 fallback) while keeping cold `abort()` / hardware traps as the zero-overhead default. Any sticky `SAL_FAULT` flag mode and `--header` output for embedded C11 remain strictly opt-in so host hot paths pay zero extra branches.

### Vendor-neutral post-quantum cryptography
Isolate `stdlib::crypto` behind an internal `CryptoProvider` trait backed by open-source, formally verified `libcrux` (ML-KEM, ML-DSA, X25519, SHA-3/SHAKE256, ChaCha20-Poly1305) and pure-Rust `rustls` (prioritizing `X25519MLKEM768`) with fail-closed `CryptoPolicy` (`PostQuantumStrict` vs `HybridPreferred`).

### Files are projections, never semantics (the symbol graph is the sole source of truth)
SAL is a **symbol-addressed language**: every symbol's identity, logical `namespace`, `public`/`private` visibility, contract, and proof dependency lives exclusively in the symbol graph (`SalStore` / merged `Module`), **never** on filesystem layout, folder hierarchy, or file-relative imports:
- **Multi-file CLI inputs are pure projection loaders.** Passing multiple `.sal` files or a directory (`sal check dir/`, `sal build a.sal b.sal ...`) deterministically loads those text projections into one flat symbol graph while retaining per-file `path:line:col` spans solely for human diagnostics.
- **Projection-invariance law.** Splitting one `.sal` file across N files, or merging N `.sal` files into one, MUST produce the exact same checked symbol graph, `SAL-MIR`, Lean 4 / SMT verification obligations, proof-cache hashes, and native machine code. No compiler pass, visibility rule, name-resolution rule, or proof rule may ever inspect which `.sal` file a symbol was projected from.
- **Package boundaries belong to Phase 2 `ContentKey`s.** Cross-package dependencies resolve by logical symbol `namespace`, public contract, and cryptographic `ContentKey` in `SalStore` — never by disk paths.

### Mechanical SACE guardrails without prompt bloat
Keep `max_container_lines = 450`, `max_symbol_lines = 120`, and `min_spillover_lines = 70` enforced mechanically in `sace.toml`, rather than raising file caps or adding prose file-splitting instructions to `AGENTS.md`.

## Explicit non-goals and deferred ideas

| Non-goal / deferred choice | Rationale |
| --- | --- |
| **Linking C++ `libLLVM` into `sal`** | Pulls a multi-GB C++ dependency into `sal-codegen`, slows compiler builds, and weakens `unsafe_code = "forbid"`. Emitting typed `.ll` text for `clang -O3`/`-Oz` delivers the same LLVM optimizer with a pure-Rust compiler binary. |
| **Platform-dependent `usize` / `isize` integers** | Silently breaks SAL's bit-exact 32-bit (MCU/WASM) vs. 64-bit (ARM64/x86-64) cross-ISA parity. Fixed-width integers remain canonical. |
| **Legacy 8-bit / 16-bit CPU backends** | Modern $2 MCUs are 32-bit; C11 covers niche emulation without pulling 16-bit pointer/int assumptions into the compiler. |
| **Primitive `Complex`, `Mat4`, `Q15`, `Uuid`, `Timestamp` keywords** | All compose cleanly as zero-cost stdlib `record` or nominal `unit` types on top of generics, `Array<T, N>`, `Simd<T, N>`, and bitwise ops. |
| **Rust-style traits and implicit coherence** | Trait solvers and orphan rules add major compiler complexity and compile-time overhead. SAL uses Gleam-style opaque lowercase type parameters, explicit behavior arguments, and SACE-cached specialization. |
| **Manual data stacks in surface syntax** | Exposing Goose-style physical stacks in user syntax hurts ergonomics and forces whole-program compilation. SAL keeps logical value semantics in syntax and resolves symbolic regions in `SAL-MIR` / `SalStore`. |
| **Forcing full heap/async semantics on all 10 targets** | GPU shaders (WGSL) and PLCs (IEC 61131-3 ST) forbid general recursion, heap allocation, and blocking I/O. Tier 1 (`Native`, `WASM`, `C11`, `Rust`) implements the full language; Tier 2 (`WGSL`, `ST`) consumes verified zero-heap subsets reported per symbol. |
| **Proving surface syntax sugar or foreign C/OS libraries in Lean 4** | Surface sugar lowers onto the proven core calculus without duplicating proofs. Unverified OS, C, TLS, and database boundaries are quarantined explicitly behind `effects [ffi]`. |
| **Shipping the fiber runtime in Phase 1** | Formalizing `may_suspend`, cancellation, and task-scoped regions in Phase 1.0 prevents architectural rework while keeping Phase 1.1 focused on real single-node programs and Stdlib v1. Fibers, channels, and DST land in Phase 3. |
| **Claiming general deadlock or livelock freedom** | Undecidable in general. MVS prevents data races, DST replays concurrent interleavings, and Phase 3 `guarantees` checks decidable bounded and lock-free subsets. |
| **Building a whole-program cost/layout solver before Phase 4** | Premature before flagship workloads exist to profile. `SalStore v1` reserves `resource_facts` and `opt_deps` now; fusion, escape-arena planning, and layout solvers land in Phase 4 based on real profiles. |
| **Default sticky fault flags on host C11/native hot paths** | Checking a sticky flag after every call penalizes hot loops. Cold hardware traps / `abort()` stay the zero-overhead default; recoverable flag modes are strictly opt-in for embedded/RTOS and PLC targets. |
| **Vendor- or cloud-locked cryptography** | SAL will not tie users to AWS-LC, OpenSSL, or cloud KMS products. `CryptoProvider` keeps crypto open-source, portable, and swappable. |
| **File-path `import`/`include`/`mod` syntax or folder-derived namespaces** | Turns SAL into a file-oriented language and breaks symbol-graph canonicality. `.sal` files are strictly text projections for Git/editors; visibility and namespacing live on symbols (`namespace`, `public`/`private`), and multi-file CLI inputs merge projections with zero semantic dependence on filenames or paths. |

[Design philosophy](PHILOSOPHY.md) · [Roadmap](../ROADMAP.md) · [Documentation hub](../README.md)
