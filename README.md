> [!CAUTION]
> **ARCHIVED / SUPERSEDED REPOSITORY — DO NOT START NEW WORK HERE**
>
> **SAL** has been pruned, rebranded to **Spur** (`.spur`, [https://spur-lang.org](https://spur-lang.org)), and split into focused repositories under **[https://github.com/Spur-lang](https://github.com/Spur-lang)**:
>
> - **[`Spur-lang/spur`](https://github.com/Spur-lang/spur)** (`https://github.com/Spur-lang/spur`) — Active self-hosted Spur compiler, runtime, formal verification (Tier 0 / Z3 / Lean 4 / Quint), lean core `stdlib/`, and bundled `tools/spur-pkg/` (replaces `sace-dev/sal-selfhost`).
> - **[`Spur-lang/spur-bootstrap`](https://github.com/Spur-lang/spur-bootstrap)** (`https://github.com/Spur-lang/spur-bootstrap`) — Stage-0 Rust seed compiler for Spur (replaces `sace-dev/sal`).
> - **[`Spur-lang/spur-packages`](https://github.com/Spur-lang/spur-packages)** (`https://github.com/Spur-lang/spur-packages`) — Official general libraries (`csv`, `sqlite`, `toml`, `compress`, `archive`, `http2`, `ws`, `dns`, `tls_pq`, `audio`).
> - **[`Spur-lang/spur-gfx`](https://github.com/Spur-lang/spur-gfx)** (`https://github.com/Spur-lang/spur-gfx`) — 2D/3D GPU engine, live Metal/Vulkan/WebGPU bindings, and zero-JSPI `spur-web` runtime.
> - **[`Spur-lang/spur-ui`](https://github.com/Spur-lang/spur-ui)** (`https://github.com/Spur-lang/spur-ui`) — Unified Web/Desktop/Mobile UI & routing framework (`spur-mobile`).
> - **[`Spur-lang/spur-ai`](https://github.com/Spur-lang/spur-ai)** (`https://github.com/Spur-lang/spur-ai`) — LLM SDK and `spur::tensor` compute.
>
> **Local workspace (for AI agents & local dev):** `/Users/brytoncooper/spur-workspace` — individual repos `/Users/brytoncooper/spur-workspace/{spur,spur-bootstrap,spur-packages,spur-gfx,spur-ui,spur-ai}` and SACE repos `spur`, `spur-bootstrap`, `spur-packages`, `spur-gfx`, `spur-ui`, `spur-ai`.
>
> *This legacy repository is kept only for historical reference and `archive/pre-prune-v0.1`. Redirect all active development to `Spur-lang/*`.*

---

<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Fast, Safe Systems Language with Built-In Proofs" width="760" />
  </picture>
</div>

<div align="center">

### Rust's safety. C's speed. Swift's readability. Up to 2,580,000 lines/sec.

SAL is a compiled systems language with **no garbage collector**, **no lifetime annotations**, **automatic secret wiping**, **built-in post-quantum TLS 1.3** (no OpenSSL), and a **built-in formal prover** — compiling one codebase to 10 targets (native, 1.2 KB WebAssembly, C11, Rust, Swift 6, Kotlin, ES2022 JS, WebGPU WGSL, IEC 61131-3 ST, and bare-metal firmware) plus 5 CLI emit/bundle paths.

[![Release v1.1.7](https://img.shields.io/badge/release-v1.1.7-477F91?style=flat-square)](docs/ROADMAP.md)
[![10 targets · 15 CLI paths](https://img.shields.io/badge/targets-10_targets_%C2%B7_15_CLI_paths-D86036?style=flat-square)](#one-language-10-targets)
[![Lean 4.36 verified](https://img.shields.io/badge/Lean_4.36-188_modules_%C2%B7_768_theorems_%C2%B7_0_sorry-C99536?style=flat-square)](#verified-not-just-tested)
[![AWS Run 4 burn-in](https://img.shields.io/badge/burn--in-0_bugs_%C2%B7_687M_ops-D86036?style=flat-square)](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)
[![MIT License](https://img.shields.io/badge/license-MIT-171B20?style=flat-square)](LICENSE)

[Problems SAL Solves](#problems-sal-solves-immediately) · [Benchmarks](#speed--compile-benchmarks) · [Code](#show-me-the-code) · [10 Targets](#one-language-10-targets) · [Stdlib](#batteries-included-standard-library) · [Quick Start](#try-it-in-30-seconds) · [Docs](docs/README.md)

</div>

---

## Problems SAL Solves Immediately

Every engineering team hits the same expensive production failures over and over. SAL eliminates them at compile time — usually in **half the code and ceremony**:

- **Slow compiles, borrow-checker fights, and sluggish AI agent loops:** SAL uses **two compiler backends by design**: a **parallel Cranelift/WASM dev loop** (checking **1M+ lines in 0.41 s on Apple M5 Pro** [**2.58M lines/sec**, **24.1× faster than Rust**, **2.2× faster than Zig 0.17**] and **0.59 s on Linux x86-64**, building 1M lines to native ARM64 in **1.54 s**, and checking the earlier 78-file [`12,056`-line] Stdlib v1 snapshot cold in **20.4 ms**) and a **16-way sharded LLVM `-O3` release backend** — with **zero lifetime annotations**.
- **API keys leaked into logs, forgotten `.close()` calls, and OpenSSL CVEs:** SAL blocks secrets from reaching logs or network sinks at compile time, wipes their memory automatically, refuses to compile unclosed linear resources on *any* error path, and ships built-in post-quantum TLS 1.3 with **zero OpenSSL**.
- **Choosing between GC latency spikes and C memory bugs:** SAL runs **at or ahead of C `-O3` and overflow-safe Rust** (up to **3.18× faster than C `-O3`** on alias-free workloads) with **no garbage collector** and **deterministic cleanup**.
- **Silent bugs in everyday math and refactors:** SAL catches unit mix-ups, hidden side effects, and broken invariants before code ships — and strips proved runtime checks across **all 10 compilation targets** via `--proofs <facts> [--elide=certified|smt]` plus Wave 4 release thinning gated behind the **Fast-Path Firewall** (`--release`/`--size`/`--proofs`).
- **Rewriting the same logic for backend, browser, mobile, and edge:** Compile one SAL codebase to native binaries, 1.2 KB WebAssembly, C11, Rust, Swift 6, Kotlin, ES2022 JS, WebGPU WGSL, IEC 61131-3 ST, and microcontrollers.

---

## Speed & Compile Benchmarks

Measured on both **Apple M5 Pro** (15-core, 48 GB, macOS ARM64: `Apple clang 21`, `rustc 1.96.0`, `go 1.26.5`, `zig 0.17.1`) and **Intel Core i9-13900KF** (Ubuntu 24.04 x86-64: `clang 18.1.3`, `rustc 1.96.0`, `go 1.27.5`, `zig 0.17.1`) with cold caches, identical 45,600-function workloads (`1,053,358` lines of SAL), verified symbol counts (`nm`), and identical checksums.

**Inspect every line:** [Benchmark Guide](benchmarks/README.md) · [SAL](benchmarks/bench.sal) · [C](benchmarks/bench.c) · [Rust](benchmarks/bench.rs) · [Go](benchmarks/bench.go) · [Zig](benchmarks/bench.zig) · [Harness](benchmarks/harness.c) · [`run.sh`](benchmarks/run.sh) · [`scale_1m.py`](benchmarks/scale_1m.py).

### Two compiler backends: instant dev loop + max-speed release

- **Fast dev loop (`sal check` / `sal run` / `sal build`):** Single-file `benchmarks/bench.sal` checks in **1.3 ms** (min `0.97 ms`), compiles to `2.9 KB` WASM in **1.6 ms**, and Cranelift AOT in **2.8 ms** (vs `clang -O3` `27.7 ms`, `rustc -O` `45.4 ms`). On the earlier **78-file (`12,056`-line) Stdlib v1 snapshot**, cold `sal check --stdlib=stdlib` ran in **20.45 ms** on Apple M5 Pro (`590k L/s`) and **25.9 ms** on Linux x86-64 (`466k L/s`, Cranelift compile `68.6 ms`).
- **Production speed (`sal build --release`):** 16-way sharded LLVM `-O3`, automatic safe `noalias`, proof-driven check removal, and **Wave 4 release thinning** (`variant_thin`, `stack_promo`, `excl_cow`, `int_narrow`, `specialize`, `fuse`, proved-total `abort` elimination) gated behind the **Fast-Path Firewall** (`--release`/`--size`/`--proofs`).

| 1,053,358-line / 45,600-fn workload (cold cache) | Linux x86-64 (i9-13900KF) | Apple M5 Pro (ARM64) | Notes |
| --- | ---: | ---: | --- |
| **`SAL check`** | **0.59 s** (`1.77M L/s`, 742 MB) | **0.41 s** (`2.58M L/s`, 748 MB) | **2.2×** faster than Zig, **18–24×** faster than `rustc` |
| `Zig 0.17.1 check (-fno-emit-bin)` | 1.29 s (455 MB) | 0.89 s (509 MB) | Type & safety check |
| `Rust 1.96 (rustc --emit=metadata)` | 10.83 s (2.85 GB) | 9.90 s (2.79 GB) | Metadata check |
| **`SAL build --target wasm`** | **1.90 s** (`554k L/s`, 2.43 GB) | **1.20 s** (`878k L/s`, 2.5 GB) | Faster than Go wide DAG on both hosts |
| `Zig 0.17.1 WASM (-ODebug -fno-llvm)` | 1.53 s (617 MB) | 1.06 s (739 MB) | Debug `.o` |
| **`SAL build` (Cranelift dev native)** | **2.43 s** (`433k L/s`, 2.56 GB) | **1.54 s** (`683k L/s`, 2.6 GB) | **4.0–5.8×** faster than Go on same 285-pkg chain |
| `Go` (wide DAG / same 285-pkg chain) | 2.21 s / 9.71 s (280 MB) | 2.43 s / 8.98 s (304 MB) | `go 1.27.5` (Linux) · `go 1.26.5` (macOS) |
| `C` (parallel `clang -O3`, 285 pairs) | 3.02 s (91.6 CPU-s) | 2.32 s (28.1 CPU-s) | 32-core / 15-core parallel build |
| `Zig 0.17.1` (`-ODebug` native) | 2.22 s (self-hosted x86-64) | 15.25 s (LLVM fallback) | Debug object build |
| **`SAL build --release` (LLVM `-O3`)** | **8.90 s** (`118k L/s`, 3.00 GB) | **5.31 s** (`198k L/s`, 2.8 GB) | **2.6–3.4×** faster than `rustc -O` |
| `Rust 1.96 (rustc -O)` | 23.06 s (3.70 GB) | 18.03 s (3.9 GB) | Optimized release build |
| `Zig 0.17.1 (-OReleaseSafe LLVM)` | >35 s (timed out) | 34.91 s (5.2 GB) | Optimized release build |

### Runtime speed (`--release` LLVM `-O3`, best of 7 runs, identical checksums)

*SAL keeps integer overflow and bounds safety enabled in `--release`, so Rust is compiled with `-O -C overflow-checks=on` alongside unchecked `clang -O3` C, Go 1.27.5, and Zig 0.17.1 `-OReleaseSafe`. Full proof-elision ledger in [`docs/explanation/SAFETY_DRIVES_SPEED.md`](docs/explanation/SAFETY_DRIVES_SPEED.md).*

| Kernel (identical checksums) | SAL `--release` | Safe Rust `-O` | C `clang -O3` | Go 1.27.5 | Zig `-OReleaseSafe` | Highlight |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| **Two-Record Sweep** (`sweepAccounts`, 100M) | **42.1 ms** | 43.8 ms | 133.9 ms | 45.9 ms | 47.8 ms | **3.18×** faster than C `-O3` (safe `noalias`) |
| **Policy Checks** (`benchAuthz`, 200M) | **138.9 ms** | 167.2 ms | 154.6 ms | 179.9 ms | 163.7 ms | **20%** faster than safe Rust, **11%** faster than C |
| **Financial Ledger** (`benchLedger`, 100M tx) | **54.4 ms** | 59.7 ms | 54.2 ms | 130.6 ms | 52.7 ms | **2.4×** faster than Go, **10%** faster than safe Rust |
| **Modulo Histogram** (`benchBuckets`, 100M) | **104.6 ms** | 104.4 ms | 105.1 ms | 178.2 ms | 104.5 ms | **1.7×** faster than Go, zero loop bounds checks |
| **Checked Division** (`benchDivSum`, 100M) | **104.3 ms** | 104.4 ms | 104.6 ms | 175.1 ms | 104.8 ms | **1.7×** faster than Go, zero div-by-zero traps |

- **Proof-driven check removal (`worth-authz`):** Up to **2.3× faster than default `rustc -O`** on x86-64 (`6.61 ms` vs `15.51 ms` per 10M checks), **2.1× faster on Apple Silicon ARM64**, **44% smaller binaries**, and **82 ns/check in 1.7 KB** on an ESP32-P4 microcontroller.

---

## Show Me the Code

> *GitHub code blocks below use `lua` fencing for readable syntax coloring until GitHub Linguist adds `.sal`. For native SAL highlighting, smart block-end matching, and bundled **`SAL Apollo Dark`** / **`SAL Apollo Light`** themes, install the zero-daemon VS Code / Cursor extension in [`editors/vscode/`](editors/vscode/README.md).*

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

Write your logic once, verify it once, and compile straight to **10 compilation targets** plus **5 CLI emit/bundle paths** (**15 CLI paths total**). **All 10 compilation targets** consume HMAC-signed `--proofs <facts> [--elide=certified|smt]` via shared `sal-mir::elide`:

| Category | Targets & CLI paths | Highlights |
| --- | --- | --- |
| **Native & JIT** | `jit`, `native` (`sal run` / `sal build`) | Parallel Cranelift JIT/AOT for dev; 16-way sharded LLVM `-O3` + Wave 4 release thinning for `--release` |
| **Edge & Web** | `wasm`, `js` (ES2022 JS), `sal build --target web` | Zero-cost lazy WASM heap (`1.2 KB` for `examples/bank.sal`, `10.0 KB` Apollo Breaker 3D) + full web bundle |
| **Drop-In Systems & Mobile** | `c` (C11), `rust`, `swift` (Swift 6), `kotlin` | Clean, zero-GC interop headers & modules with shared `--proofs` check elision |
| **GPU & Industrial** | `wgsl`, `st` (IEC 61131-3 ST), `sal emit glsl` | WebGPU compute shaders, GLSL emission, and deterministic PLC Structured Text |
| **IR & Formal Verification** | `sal emit llvm`, `sal emit lean`, `sal emit quint` | LLVM IR, Lean 4.36 (FIR 3.1–3.3 incl. CoW `Own<T>` `inductive` ADTs), Quint models + `sal test --replay <trace.itf.json>` |

- **Zero-cost lazy WebAssembly heap:** Zero-alloc modules emit **0 bytes** of heap runtime (`examples/bank.sal` stays **1.2 KB**; Apollo Breaker 3D stays **10.0 KB**), while heap-using WASM apps lazily link the linear-memory CoW allocator, generational ABA-safe handles, all 8 container families (`String`, `Bytes`, `List`, `Map`, `Set`, `Queue`, `Pool`, `Own`), `SAL-7` multi-word elements, `Secret<T>` zero-scrub, and pure stdlib modules with Cranelift JIT parity.
- **No brittle relative file imports:** `use stdlib::crypto` resolves by logical namespace, never by `../../../crypto.sal`, so moving or reorganizing files never breaks callers.
- **Optional symbol-level incremental tooling ([SACE](docs/reference/SYMBOL_STORE_CONTRACT.md)):** SAL works cleanly with normal `.sal` files and Git, and also integrates with SACE so editing a function body without changing its signature re-verifies only that single function.

---

## Batteries Included: Standard Library

SAL ships **95 `.sal` files across 18 directories (19 namespaces counting `crypto::compat`)** with **190 `stdlib_jit_symbols()`** — ready for real systems work with zero OpenSSL, zero AWS-LC, zero BoringSSL, and zero `ring`:

| Layer | Namespaces | Highlights |
| --- | --- | --- |
| **Verified Pure Core** | `bytes`, `utf8`, `text`, `encoding`, `hash`, `json`, `time`, `math` | Machine-checked Lean 4.36 proofs, canonical JSON, hex/base64, SHA-256, BLAKE3, XXHash, and pure math primitives |
| **Post-Quantum Crypto & HTTP** | `crypto`, `crypto::compat`, `http` | ML-KEM-768, ML-DSA-65, SLH-DSA, PQ-first TLS 1.3 (`X25519MLKEM768`), AEAD keyrings with single-use nonces, zero C crypto |
| **Crash-Safe Filesystem & OS** | `fs`, `log`, `os`, `ipc`, `proc` | Crash-safe durable `stdlib::fs` (`File`, `Dir`, `StagedWrite`, `SyncedWrite`, `writeAtomicDurable`, 44 `sal_std_fs_*` symbols), secret-safe logging, Unix IPC, deterministic cleanup |
| **Graphics, Audio & Embedded DB** | `gfx`, `audio`, `sqlite` | Graphics & audio primitives plus bundled SQLite with linear transactions and typed, SQL-injection-safe query bindings |

---

## How SAL Compares

| Capability | SAL | Rust | Go | C / C++ |
| --- | --- | --- | --- | --- |
| **Memory safety without GC** | Yes (value semantics + direct ownership) | Yes (borrow checker) | No (GC) | No |
| **Zero lifetime annotations** | None | Required (`'a`) | None | None |
| **Single-use resource checks** | Built-in (linear) | No | No | No |
| **Automatic secret wiping & leak blocking** | Built-in | Crates only | No | Manual |
| **Checked side effects** | Built-in (pure by default) | No | No | No |
| **Built-in formal prover + check removal** | Built-in (SMT + Lean 4.36 + Quint, 10/10 targets) | External tools | No | External tools |
| **Post-quantum TLS 1.3 in stdlib** | Built-in (0 OpenSSL) | Crates | Partial | External libs |

---

## Verified, Not Just Tested

SAL's compiler, safety rules, check removal, and standard library are backed by machine-checked proofs, protocol model checking, and adversarial burn-in (canonical ground truth on `main` @ `ffc25e2e`):

| Evidence Layer | Verified Scope & Result |
| --- | --- |
| **Lean 4.36.0 Formal Proofs** | **188 audited `SAL.*` modules · 8,663 declarations · 768 theorems · 476 lake jobs · 0 `sorry` · 0 custom axioms** across **20 root suites** and **206 `.lean` files** (including FIR 3.1 `Decimal128`/`sliceSet`, FIR 3.2 `Bytes`/`String`/`List<T>`, and FIR 3.3 CoW `Own<T>` recursive ADTs lowered to Lean 4 `inductive` + `OwnAdt.lean`) |
| **Quint Model Checking** | **14 formal models · 71 named invariants** (`70` in `InvAll`) **· 33 / 33 planted negative bugs caught** across **88 `.qnt` files**, plus `sal emit quint` and `sal test --replay <trace.itf.json>` |
| **AWS Run 4 Burn-In (`c8id.24xlarge`)** | **0 bugs** across 10 live targets, 687M+ concurrent ops, 20M+ fuzz inputs, 1.63M `Decimal128` oracle ops, 142k JIT + 92k WASM + 5k native runs |
| **Stdlib & Sanitizer Audits** | 249 unit tests + 70 property laws + 99 FFI tests (418 total), zero memory or secret leaks |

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
- **Guides & roadmap:** [Multi-target compilation guide](docs/guides/MULTI_TARGET.md) · [Proving & testing guide](docs/guides/PROVING_AND_TESTING.md) · [Concurrency & MVS runtime](docs/explanation/CONCURRENCY.md) · [**Roadmap (Phase 2 in progress)**](docs/ROADMAP.md)

---

<div align="center">
  <sub>MIT Licensed · Built with stable Rust &amp; verified in Lean 4.36</sub>
</div>
