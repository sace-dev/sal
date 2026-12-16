<div align="center">
  <a href="assets/logo/sal-apollo-banner-dark.svg">
    <img src="assets/logo/sal-apollo-banner-dark.svg" alt="SAL — Fast, Safe Systems Language with Built-In Proofs" width="760" />
  </a>
</div>

<div align="center">

### Rust's safety. C's speed. Swift's readability. Up to 2,580,000 lines/sec.

SAL is a compiled systems language with **no garbage collector**, **no lifetime annotations**, **automatic secret wiping**, **built-in post-quantum TLS 1.3** (no OpenSSL), and a **built-in formal prover** — compiling one codebase to native binaries, 1.2 KB WebAssembly, GPU shaders, and bare-metal firmware.

[![Release v1.1.7](https://img.shields.io/badge/release-v1.1.7-477F91?style=flat-square)](docs/ROADMAP.md)
[![10 compilation targets](https://img.shields.io/badge/targets-10_%2B_Lean_4.36-D86036?style=flat-square)](#one-language-10-targets)
[![Lean 4.36 verified](https://img.shields.io/badge/Lean_4.36-173_modules_%2B_352_stdlib_proofs-C99536?style=flat-square)](#verified-not-just-tested)
[![AWS Run 4 burn-in](https://img.shields.io/badge/burn--in-0_bugs_%C2%B7_687M_ops-D86036?style=flat-square)](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)
[![MIT License](https://img.shields.io/badge/license-MIT-171B20?style=flat-square)](LICENSE)

[Problems SAL Solves](#problems-sal-solves-immediately) · [Benchmarks](#speed--compile-benchmarks) · [Code](#show-me-the-code) · [10 Targets](#one-language-10-targets) · [Stdlib v1](#batteries-included-stdlib-v1) · [Quick Start](#try-it-in-30-seconds) · [Docs](docs/README.md)

</div>

---

## Problems SAL Solves Immediately

Every engineering team hits the same expensive production failures over and over. SAL eliminates them at compile time — usually in **half the code and ceremony**:

- **Slow compiles, borrow-checker fights, and sluggish AI agent loops:** Waiting minutes for builds or wrestling lifetime annotations slows both humans and AI coding agents to a crawl. SAL uses **two compiler backends by design**: a **parallel Cranelift/WASM dev loop** (checking **1M+ lines in 0.41 s on Apple M5 Pro** [**2.58M lines/sec**, **24.1× faster than Rust**, **2.2× faster than Zig 0.17**] and **0.53–0.59 s on Linux x86-64**, building 1M lines to native ARM64 in **1.54 s** — **faster than Go even on a wide DAG** — and checking the entire 78-file standard library from scratch in **20.4 ms**) and a **16-way sharded LLVM `-O3` release backend** — with **zero lifetime annotations**.
- **API keys leaked into logs, forgotten `.close()` calls, and OpenSSL CVEs:** Printing a struct containing a token into logs, leaking a database transaction on an early-return error path, or getting paged for another OpenSSL vulnerability shouldn't happen in 2026. SAL blocks secrets from ever reaching logs or network sinks at compile time, wipes their memory automatically, refuses to compile unclosed resources on *any* error path, and ships built-in post-quantum TLS 1.3 with **zero OpenSSL**.
- **Choosing between GC latency spikes and C memory bugs:** Garbage-collected languages stall under load; C and C++ ship buffer overflows and use-after-free bugs. SAL runs **at or ahead of C `-O3` and overflow-safe Rust** (up to **3.18× faster than C `-O3`** on alias-free workloads) with **no garbage collector** and **deterministic cleanup**.
- **Silent bugs in everyday math and refactors:** Mixing cents with dollars, silent integer overflow in release builds, or a "pure" helper secretly opening a socket or writing to disk. SAL catches unit mix-ups, hidden side effects, and broken invariants before code ships — and strips proven runtime checks out of the final binary for extra speed.
- **Rewriting the same logic for backend, browser, and edge:** Stop maintaining separate copies in Rust/Go, TypeScript, and C. Compile the exact same SAL codebase to native binaries, tiny WebAssembly modules, GPU shaders, C23, TypeScript, and microcontrollers.

---

## Speed & Compile Benchmarks

Measured on both **Apple M5 Pro** (15-core, 48 GB, macOS ARM64: `Apple clang 21`, `rustc 1.96.0`, `go 1.26.5`, `zig 0.17.1`) and **Intel Core i9-13900KF** (Ubuntu 24.04 x86-64: `clang 18.1.3`, `rustc 1.96.0`, `go 1.27.5`, `zig 0.17.1`) with cold caches, identical 45,600-function workloads, verified symbol counts (`nm`), and verified identical checksums.

**Inspect every line to verify it's a fair fight:**
[Benchmark Guide](benchmarks/README.md) · [SAL](benchmarks/bench.sal) · [C](benchmarks/bench.c) · [Rust](benchmarks/bench.rs) · [Go](benchmarks/bench.go) · [Zig](benchmarks/bench.zig) · [Harness](benchmarks/harness.c) · [Runtime Runner (`run.sh`)](benchmarks/run.sh) · [1M-Line 5-Lang Suite (`scale_1m.py`)](benchmarks/scale_1m.py).

### Two compiler backends: instant dev loop + max-speed release

- **Fast dev loop (`sal check` / `sal run` / `sal build`):** Parallel parser, checker, monomorphizer, MIR, WebAssembly emitter, and Cranelift JIT/AOT deliver instant edit-test-run cycles (**1.3 ms** single-file checks, **2.8 ms** native AOT, **25.9 ms** for the entire 78-file standard library, and **0.59 s check / 1.90 s WASM / 2.43 s native x86-64** on 1,053,358 lines).
- **Production speed (`sal build --release`):** 16-way sharded LLVM `-O3` codegen units, automatic `noalias` register promotion, and proof-driven check removal (**8.90 s** on 1.05M lines — **2.6× faster than `rustc -O`** with 700 MB less RAM, and **4×+ faster than Zig LLVM release**).

<div align="center">
  <a href="assets/charts/compile-speed.svg">
    <img src="assets/charts/compile-speed.svg" alt="5-language 1,000,000-line compile benchmark (45,600 functions, cold caches): SAL check 0.59s (742 MB RAM, 2.2x faster than Zig 0.17.1 at 1.29s, 18.4x faster than rustc at 10.83s with 3.8x less RAM); SAL WASM 1.90s (554k L/s, faster than Go wide DAG at 2.21s); SAL Cranelift dev 2.43s (433k L/s, 4x faster than Go on same chain at 9.71s, 9.5x faster than rustc -O at 23.06s); SAL sharded LLVM -O3 release 8.90s (2.6x faster than rustc -O, 4x+ faster than Zig LLVM release)." width="100%" />
  </a>
  <br />
  <sub>Click chart to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text 5-language 1M-line compile benchmark data</summary>

- **Single file (`benchmarks/bench.sal`, 111 lines, 5 kernels):** `sal check` **1.3 ms** (min `0.97 ms`) · `sal build --target wasm` **1.6 ms** (`2.9 KB` `.wasm`) · `sal build` Cranelift AOT **2.8 ms** (vs `clang -O3` `27.7 ms`, `rustc -O` `45.4 ms`).
- **Full 78-file Stdlib v1 (`12,056` lines, `1,156` symbols, cold from scratch):** `sal check --stdlib=stdlib` **25.9 ms** median (min `24.4 ms`, `466k lines/sec`) · Cranelift compile **68.6 ms**.
- **Uncontended 5-language 1,000,000-line benchmark (exact same 285 modules, 45,600 functions with structs, 3-variant enums, exhaustive `match`/`switch`, loops, cross-module error propagation, cold caches, and all 45,600 symbols verified via `nm` — 1,053,358 lines of SAL):**
  - `SAL check`: **0.59 s** (`1,772,093 lines/sec`, **742 MB RAM**, `9.2` CPU-s — **2.2× faster than Zig 0.17.1**, **18.4× faster than `rustc`** with **3.8× less RAM**).
  - `Zig 0.17.1 check (-ODebug -fno-emit-bin)`: **1.29 s** (`455 MB RAM`, `3.1` CPU-s).
  - `Zig 0.17.1 WASM (-ODebug -fno-llvm)`: **1.53 s** (`617 MB RAM`, `5.1` CPU-s, debug `.o`).
  - `SAL build --target wasm`: **1.90 s** (`554,064 lines/sec`, `2,426 MB RAM`, `26.8` CPU-s — faster than Go even on a wide 32-core DAG).
  - `Go 1.27.5 (285 pkgs, wide 32-core DAG)`: **2.21 s** (`280 MB RAM`, `42.3` CPU-s) · **9.71 s** on the exact same depth-285 import chain.
  - `Zig 0.17.1 x86-64 (-ODebug self-hosted)`: **2.22 s** (`833 MB RAM`, `8.7` CPU-s, `313 MB` debug `.o`).
  - `SAL build` (Cranelift dev x86-64): **2.43 s** (`433,356 lines/sec`, `2,560 MB RAM`, `36.5` CPU-s, `29 MB` `.o` — **4.0× faster than Go on the same import chain**, **4.5× faster than `rustc` check**, **9.5× faster than `rustc -O`**).
  - `C (32-core clang -O3, 285 .c+.h pairs)`: **3.02 s** (`91.6` CPU-s).
  - `SAL build --release` (16-way sharded LLVM `-O3` + `ld -r`): **8.90 s** (`118,314 lines/sec`, `3,004 MB RAM`, `122.0` CPU-s — **2.6× faster than `rustc -O`** with `700 MB` less RAM, **4×+ faster than Zig LLVM release**).
  - `Rust 1.96 (rustc --emit=metadata)`: **10.83 s** (`2,846 MB RAM`, `10.8` CPU-s).
  - `Rust 1.96 (rustc -O release)`: **23.06 s** (`3,696 MB RAM`, `49.4` CPU-s).
  - `Zig 0.17.1 (-OReleaseSafe / -OReleaseFast LLVM)`: **>35 s** (timed out).

</details>

**Apple Silicon (Apple M5 Pro · 15-core ARM64 · 48 GB RAM):**

<div align="center">
  <a href="assets/charts/compile-speed-m5.svg">
    <img src="assets/charts/compile-speed-m5.svg" alt="Apple M5 Pro ARM64 1,000,000-line compile benchmark (45,600 functions, cold caches): SAL check 0.41s (2.58M L/s, 748 MB RAM — 2.2x faster than Zig 0.17.1 at 0.89s, 24.1x faster than rustc at 9.90s with 3.7x less RAM); Full 78-file Stdlib v1 checks cold in 20.4ms; SAL WASM build 1.20s (878k L/s); SAL Cranelift ARM64 dev build 1.54s (683k L/s — #1 ARM64, 1.6x faster than Go wide DAG at 2.43s, 5.8x faster than Go same chain at 8.98s, 9.9x faster than Zig -ODebug ARM64 at 15.25s); SAL sharded LLVM -O3 release 5.31s (198k L/s, 2.8 GB RAM — 3.4x faster than rustc -O at 18.03s, 6.6x faster than Zig -OReleaseSafe at 34.91s)." width="100%" />
  </a>
  <br />
  <sub>Click chart to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text Apple M5 Pro (ARM64) 1M-line benchmark data</summary>

- **Full 78-file Stdlib v1 (`12,056` lines, cold from scratch):** `sal check` **20.45 ms** (min `20.10 ms`, `590k lines/sec` on real production stdlib code).
- **1,000,000-line benchmark (exact same 285 modules, 45,600 functions, cold caches, 45,600 verified `nm` symbols — 1,053,358 lines of SAL):**
  - **01 · Type &amp; Safety Check:**
    - `SAL check`: **0.41 s** (`2,581,904 L/s`, **748 MB RAM**, `3.2` CPU-s — **2.2× faster than Zig 0.17.1**, **24.1× faster than `rustc`** with **3.7× less RAM**).
    - `Zig 0.17.1 check (-fno-emit-bin)`: **0.89 s** (`509 MB RAM`, `1.7` CPU-s).
    - `Rust 1.96 (rustc --emit=metadata)`: **9.90 s** (`2,791 MB RAM`, `9.7` CPU-s).
  - **02 · Dev Binary Builds (ARM64 &amp; WASM):**
    - `Zig 0.17.1 WASM (-ODebug -fno-llvm)`: **1.06 s** (`739 MB RAM`, `3.0` CPU-s).
    - `SAL build --target wasm`: **1.20 s** (`878,337 L/s`, `2.5 GB RAM`, `6.9` CPU-s).
    - `SAL build` (Cranelift ARM64 native): **1.54 s** (`682,597 L/s`, `2.6 GB RAM`, `10.7` CPU-s — **1.6× faster than Go even on a wide DAG**, **5.8× faster than Go on the same chain**, **1.5× faster than 15-core Apple `clang -O3`**, **9.9× faster than Zig `-ODebug` ARM64**).
    - `C (15-core Apple clang -O3)`: **2.32 s** (`28.1` CPU-s).
    - `Go 1.26.5 (wide DAG / same 285-pkg chain)`: **2.43 s** wide DAG (`304 MB RAM`) · **8.98 s** same 285-pkg chain (`321 MB RAM`).
    - `Zig 0.17.1 (-ODebug ARM64)`: **15.25 s** (`3.1 GB RAM`, LLVM fallback).
  - **03 · Optimized Release Build (LLVM):**
    - `SAL build --release` (16-way sharded LLVM `-O3`): **5.31 s** (`198,215 L/s`, **2.8 GB RAM**, `50.5` CPU-s — **3.4× faster than `rustc -O`** with `1.1 GB` less RAM, **6.6× faster than Zig `-OReleaseSafe`** with `2.4 GB` less RAM).
    - `Rust 1.96 (rustc -O)`: **18.03 s** (`3.9 GB RAM`, `41.6` CPU-s).
    - `Zig 0.17.1 (-OReleaseSafe LLVM)`: **34.91 s** (`5.2 GB RAM`, `35.5` CPU-s).

</details>

### Runtime speed (`--release` LLVM `-O3`, best of 7 runs, identical checksums)

*SAL keeps integer overflow and bounds safety enabled even in `--release`, so Rust is compiled with `-O -C overflow-checks=on` for apples-to-apples safety alongside unchecked `clang -O3` C. Full proof-elision ledger in [`docs/explanation/SAFETY_DRIVES_SPEED.md`](docs/explanation/SAFETY_DRIVES_SPEED.md).*

<div align="center">
  <a href="assets/charts/runtime-speed.svg">
    <img src="assets/charts/runtime-speed.svg" alt="SAL Runtime Speed vs Safe Rust, C -O3, Go 1.27.5, and Zig 0.17.1: Two-Record Sweep 42.1ms (3.18x faster than C -O3, 13.6% faster than Zig safe), Policy Checks 138.9ms (20% faster than safe Rust, 18% faster than Zig safe, 11% faster than C), Financial Ledger 54.4ms (2.4x faster than Go, 10% faster than safe Rust, matches C), Modulo Histogram 104.6ms (1.7x faster than Go), Checked Division 104.3ms (1.7x faster than Go). Proof check removal reaches 2.3x faster than default rustc -O." width="100%" />
  </a>
  <br />
  <sub>Click chart to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text runtime benchmark data</summary>

- **Two-Record Sweep (`sweepAccounts`, 100M ops):** SAL `--release` **42.1 ms** · Overflow-safe Rust `-O` **43.8 ms** · C `clang -O3` **133.9 ms** — SAL is **3.18× faster than C `-O3`** via automatic safe `noalias`.
- **Policy Checks (`benchAuthz`, 200M ops):** SAL `--release` **138.9 ms** · C `clang -O3` **154.6 ms** · Overflow-safe Rust `-O` **167.2 ms** — SAL is **20% faster than safe Rust** and **11% faster than C `-O3`**.
- **Financial Ledger (`benchLedger`, 100M tx):** SAL `--release` **54.4 ms** · C `clang -O3` **54.2 ms** · Overflow-safe Rust `-O` **59.7 ms** — **10% faster than safe Rust**, matches C (`1.84B tx/s`).
- **Modulo Histogram (`benchBuckets`, 100M ops):** SAL `--release` **104.6 ms** · Overflow-safe Rust `-O` **104.4 ms** · C `clang -O3` **105.1 ms** — matches C & Rust with zero loop bounds checks.
- **Checked Division (`benchDivSum`, 100M ops):** SAL `--release` **104.3 ms** · Overflow-safe Rust `-O` **104.4 ms** · C `clang -O3` **104.6 ms** — matches C & Rust with zero loop div-by-zero traps.
- **vs. Go 1.27.5 (native, identical checksums):** SAL beats Go on **5 out of 5** kernels — **2.4× faster** on `benchLedger` (`54.4` vs `130.6 ms`), **1.7× faster** on `benchBuckets` (`104.6` vs `178.2 ms`) and `benchDivSum` (`104.3` vs `175.1 ms`), **1.3× faster** on `benchAuthz` (`138.9` vs `179.9 ms`), and **9% faster** on `sweepAccounts` (`42.1` vs `45.9 ms`).
- **vs. Zig 0.17.1 `-OReleaseSafe` (overflow + bounds safe, identical checksums):** SAL is **13.6% faster** on `sweepAccounts` (`42.1` vs `47.8 ms`; **3.0× faster** than Zig `-OReleaseFast` without manual `noalias` at `127.8 ms`) and **17.9% faster** on `benchAuthz` (`138.9` vs `163.7 ms`), matching Zig on `buckets` (`104.5 ms`), `divSum` (`104.8 ms`), and `ledger` (`52.7 ms`).
- **Proof-driven check removal (`worth-authz`):** Up to **2.3× faster than default `rustc -O`** on x86-64 (`6.61 ms` vs `15.51 ms` per 10M checks), **2.1× faster on Apple Silicon ARM64**, **44% smaller binaries**, and **82 ns/check in 1.7 KB** on an ESP32-P4 microcontroller.

</details>

---

## Show Me the Code

> *GitHub code blocks below use `lua` fencing for readable syntax coloring until GitHub Linguist adds `.sal`. For full native SAL highlighting, smart block-end matching, and bundled **`SAL Apollo Dark`** / **`SAL Apollo Light`** themes, install the zero-daemon VS Code / Cursor extension in [`editors/vscode/`](editors/vscode/README.md).*

### 1. Safe, provable business logic (20 lines)

Money can never be mixed with plain numbers, mutation is explicit, functions are pure by default, and rules written right next to your code are both tested and mathematically proved:

```lua
unit Cents: Int

record Account
  balance: Cents
end

function deposit(edit account: Account, amount: Cents) returns Cents
  requires amount > 0 Cents and amount <= 1000000000 Cents
  requires account.balance >= 0 Cents and account.balance <= 1000000000 Cents
  ensures account.balance == old(account.balance) + amount
do
  account.balance = account.balance + amount
  return account.balance
end

test "deposit updates balance"
do
  var account = Account(balance: 1000 Cents)
  assertEq(deposit(edit account, 250 Cents), 1250 Cents)
end
```

### 2. Post-quantum encryption with compiler-enforced cleanup (26 lines)

Encrypt data under a strict post-quantum policy, rotate keys, and decrypt — with a one-time nonce that can never be reused and a keyring the compiler refuses to let you leak (zero OpenSSL, zero AWS-LC):

```lua
use stdlib::crypto

function sealAndRotate(edit ring: KeyRing, note: String, tenant: String)
  returns Result<String, CryptoError>
  effects [alloc]
do
  let nonce = try nonceNew()
  let input = SealInput(plaintext: note.toBytes(), context: tenant.toBytes())
  let sealed = try ring.keyringSeal(take nonce, input)   -- single-use nonce
  let _ = try ring.keyringRotate()
  let plain = try ring.keyringOpen(sealed, tenant.toBytes())
  return Ok(plain.toString())
end

function runVault(note: String, tenant: String)
  returns Result<String, CryptoError>
  effects [alloc]
do
  var ring = try keyringNew(
    CryptoPolicy::PostQuantumStrict,
    AeadAlg::ChaCha20Poly1305
  )
  let outcome = ring.sealAndRotate(note, tenant)
  try keyringClose(take ring)                            -- cannot leak ring
  return outcome
end
```

See the full ML-KEM-768 key exchange + canonical JSON vault test in [`examples/pqc_vault.sal`](examples/pqc_vault.sal).

---

## One Language, 10 Targets

Write your logic once, verify it once, and compile straight to the target you need — from instant dev runs and optimized native binaries to tiny WebAssembly modules, GPU shaders, bare-metal microcontrollers, and machine-checked mathematical proofs:

<div align="center">
  <a href="assets/charts/architecture.svg">
    <img src="assets/charts/architecture.svg" alt="SAL Compiler Pipeline: .sal Source flows through the Parallel Checker (0.59s for 1M lines) and Verified MIR Proof Optimizer (0 GC, 0 lifetime annotations) to 5 target groups: Native (Cranelift JIT/AOT and LLVM -O3), Edge and Embedded (1.2 KB WASM and ARM/RISC-V), GPU and Industrial (WebGPU WGSL and IEC 61131 PLC), Drop-In Interop (C23 and TypeScript), and Formal Proofs (SMT and Lean 4.36)." width="100%" />
  </a>
  <br />
  <sub>Click diagram to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text pipeline description</summary>

1. **`.sal` Codebase:** Logical namespaces, zero brittle relative file imports.
2. **Parallel Checker (`0.59 s` for 1.05M lines / `1.77M+ lines/sec`):** Verifies types, units, contracts, linear single-use resources, side effects, and secret wiping/leak rules.
3. **Verified MIR Proof Optimizer (`0 GC`, `0 'a` lifetimes):** Deletes proven runtime checks, emits safe automatic `noalias`, and inserts deterministic direct-ownership drops.
4. **10 Live Targets + Lean 4.36:**
   - **Native Machine Code:** Fast Cranelift JIT/AOT (dev) and 16-way sharded LLVM `-O3` (release).
   - **Edge &amp; Embedded:** 1.2 KB WebAssembly (`wasm`) and ARM / RISC-V microcontrollers.
   - **GPU &amp; Industrial Control:** WebGPU compute shaders (`WGSL`) and IEC 61131 PLC.
   - **Drop-In Interop:** C23 source/headers and TypeScript.
   - **Formal Proofs:** SMT solver (Bitwuzla/Z3) and machine-checked Lean 4.36 (`0 sorry`, `0 axioms`).

</details>

- **Zero runtime bloat:** SAL doesn't ship a heavy runtime or garbage collector — `examples/bank.sal` compiles to a **1.2 KB** WebAssembly module (your own apps can scale to any size, with near-zero baseline overhead).
- **No brittle relative file imports:** `use stdlib::crypto` resolves by logical namespace, never by `../../../crypto.sal`, so moving or reorganizing files never breaks callers.
- **Optional symbol-level incremental tooling ([SACE](docs/reference/SYMBOL_STORE_CONTRACT.md)):** SAL works cleanly with normal `.sal` files and Git, and also integrates with SACE so editing a function body without changing its signature re-verifies only that single function.

---

## Batteries Included: Stdlib v1

SAL ships a **15-namespace standard library** ready for real systems work out of the box — with zero OpenSSL, zero AWS-LC, zero BoringSSL, and zero `ring`:

<div align="center">
  <a href="assets/charts/stdlib-v1.svg">
    <img src="assets/charts/stdlib-v1.svg" alt="SAL Stdlib v1 across 4 layers and 15 namespaces: Verified Pure Core (bytes, utf8, text, encoding, hash, json, time — 352 Lean 4.36 proofs), Post-Quantum Crypto and HTTP (crypto, crypto::compat, http — ML-KEM-768, ML-DSA-65, SLH-DSA, PQ-first TLS 1.3 with zero OpenSSL), System and OS (log, os, fs, ipc, proc), and Embedded Database (sqlite with linear transactions)." width="100%" />
  </a>
  <br />
  <sub>Click graphic to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text Stdlib v1 catalog</summary>

- **Verified Pure Core (`bytes`, `utf8`, `text`, `encoding`, `hash`, `json`, `time`):** 352 machine-checked Lean 4.36 proofs, canonical JSON, hex/base64, SHA-256, BLAKE3, and XXHash.
- **Post-Quantum Crypto &amp; HTTP (`crypto`, `crypto::compat`, `http`):** ML-KEM-768, ML-DSA-65, SLH-DSA, PQ-first TLS 1.3 (`X25519MLKEM768`), AEAD keyrings with single-use nonces, zero C crypto libraries.
- **System &amp; OS (`log`, `os`, `fs`, `ipc`, `proc`):** Atomic file writes, environment and process control, secret-safe structured logging, Unix IPC, and compiler-checked deterministic cleanup.
- **Embedded Database (`sqlite`):** Bundled SQLite with linear transactions (cannot forget commit or rollback) and typed, SQL-injection-safe query bindings.

</details>

---

## How SAL Compares

<div align="center">
  <a href="assets/charts/comparison.svg">
    <img src="assets/charts/comparison.svg" alt="Feature comparison of SAL vs Rust, Go, and C/C++: SAL provides memory safety without GC, zero lifetime annotations, built-in single-use resource checks, built-in secret wiping and leak blocking, checked side effects (pure by default), built-in SMT and Lean 4.36 formal proving with check removal, and built-in post-quantum TLS 1.3 with zero OpenSSL." width="100%" />
  </a>
  <br />
  <sub>Click chart to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text language comparison</summary>

- **Memory safety without GC:** SAL — Yes (value semantics + direct ownership) · Rust — Yes (borrow checker) · Go — No (GC) · C/C++ — No.
- **Zero lifetime annotations:** SAL — None · Rust — Required (`'a`) · Go — None · C/C++ — None.
- **Single-use resource checks:** SAL — Built-in (linear) · Rust — No · Go — No · C/C++ — No.
- **Automatic secret wiping &amp; leak blocking:** SAL — Built-in · Rust — Crates only · Go — No · C/C++ — Manual.
- **Checked side effects:** SAL — Built-in (pure by default) · Rust — No · Go — No · C/C++ — No.
- **Built-in formal prover + check removal:** SAL — Built-in (SMT + Lean 4.36) · Rust — External tools · Go — No · C/C++ — External tools.
- **Post-quantum TLS 1.3 in stdlib:** SAL — Built-in (0 OpenSSL) · Rust — Crates · Go — Partial · C/C++ — External libs.

</details>

---

## Verified, Not Just Tested

SAL's compiler, safety rules, check removal, and standard library are backed by machine-checked proofs and adversarial burn-in:

<div align="center">
  <a href="assets/charts/verification.svg">
    <img src="assets/charts/verification.svg" alt="SAL Verification Scorecard: 173 Lean 4.36 modules (8,137 declarations) plus 352 stdlib proofs with zero sorry or axioms; AWS Run 4 burn-in with 0 bugs across 687M+ ops and 10 live targets; Quint model checking catching 29 of 29 planted bugs across 12 models; 418 stdlib and FFI tests with zero memory or secret leaks." width="100%" />
  </a>
  <br />
  <sub>Click graphic to open full-size SVG for zooming.</sub>
</div>

<details>
<summary>Screen-reader &amp; plain-text verification evidence</summary>

- **Lean 4.36 formal proofs:** 173 audited modules (8,137 declarations) + 352 standard library proofs — zero `sorry` placeholders and zero custom axioms.
- **AWS Run 4 burn-in (`c8id.24xlarge`):** `0` bugs across 10 live targets, 687M+ concurrent ops, 20M+ fuzz inputs, 1.63M `Decimal128` oracle ops, 142k JIT + 92k WASM + 5k native runs.
- **Protocol model checking (Quint):** 12 formal models · 74 invariants · 29 / 29 planted bugs caught.
- **Standard library &amp; sanitizer audits:** 249 unit tests + 70 property laws + 99 FFI tests (418 total), zero memory or secret leaks.

</details>

Full audit logs and methodology live in [`docs/explanation/FORMAL_VERIFICATION.md`](docs/explanation/FORMAL_VERIFICATION.md).

---

## Try It in 30 Seconds

Requires stable Rust (`cargo`). Clone the repo and run directly with `sal-cli`:

```bash
# 1. Run an example instantly with the native JIT
cargo run -q -p sal-cli -- run examples/bank.sal transferDemo 1000 250

# 2. Run the post-quantum ML-KEM-768 + canonical JSON vault test
cargo run -q -p sal-cli -- test --stdlib=stdlib examples/pqc_vault.sal

# 3. Reproduce the SAL vs C vs Rust speed & compile benchmarks locally
bash benchmarks/run.sh

# 4. Compile to a release native binary (LLVM -O3) or 1.2 KB WebAssembly
cargo run -q -p sal-cli -- build --release examples/bank.sal -o bank
cargo run -q -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm

# 5. Machine-check a standard library function in Lean 4.36 (requires Lean 4)
cargo run -q -p sal-cli -- prove --lean --entry xxhLanesFold stdlib/hash/pure.sal
```

---

## Editor Support & AI Agents

- **VS Code & Cursor Extension ([`editors/vscode/`](editors/vscode/README.md)):** Zero-daemon syntax highlighting, smart block-end matching (highlighting the exact matching keyword pair under your cursor), and two bundled themes — **`SAL Apollo Dark`** and **`SAL Apollo Light`**. Even the syntax grammar itself is generated by SAL in [`editors/sal_grammar.sal`](editors/sal_grammar.sal).
- **AI Coding Agents ([`llms.txt`](llms.txt) & [`docs/reference/AGENT_GUIDE.md`](docs/reference/AGENT_GUIDE.md)):** Drop `llms.txt` or `AGENT_GUIDE.md` into your agent's context for the complete `v1.1.7` syntax, standard library catalog, and idiomatic patterns.

---

## Documentation & Roadmap

- **Start here:** [First program walkthrough](docs/tutorials/FIRST_PROGRAM.md) · [Language cheatsheet](docs/reference/CHEATSHEET.md) · [Full language spec](docs/reference/SPEC.md)
- **AI agents:** [`llms.txt`](llms.txt) · [Agent reference guide](docs/reference/AGENT_GUIDE.md)
- **Performance & proofs:** [Speed & proof-elision ledger](docs/explanation/SAFETY_DRIVES_SPEED.md) · [Benchmark suite (`benchmarks/run.sh`)](benchmarks/run.sh) · [Formal verification & burn-in report](docs/explanation/FORMAL_VERIFICATION.md)
- **Guides & roadmap:** [Multi-target compilation guide](docs/guides/MULTI_TARGET.md) · [Proving & testing guide](docs/guides/PROVING_AND_TESTING.md) · [**Roadmap (Phase 1.1 complete → Phase 2)**](docs/ROADMAP.md)

---

<div align="center">
  <sub>MIT Licensed · Built with stable Rust &amp; verified in Lean 4.36</sub>
</div>
