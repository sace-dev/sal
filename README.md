<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Fast, Safe Systems Language with Built-In Proofs" width="720" />
  </picture>
</div>

<div align="center">

### Rust's safety. C's speed. Swift's readability. Over 1,000,000 lines/sec compile checks.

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

- **Slow compiles and endless borrow-checker fights:** Waiting minutes for builds or wrestling lifetime annotations just to refactor a helper slows teams down. SAL uses **two compiler backends by design**: a **parallel Cranelift dev loop** (checking over **1,000,000 lines/sec** and building the entire 78-file standard library from scratch in **~50 ms**) and an **LLVM `-O3` release backend** for peak production speed — with **zero lifetime annotations**.
- **API keys leaked into logs, forgotten `.close()` calls, and OpenSSL CVEs:** Printing a struct containing a token into logs, leaking a database transaction on an early-return error path, or getting paged for another OpenSSL vulnerability shouldn't happen in 2026. SAL blocks secrets from ever reaching logs or network sinks at compile time, wipes their memory automatically, refuses to compile unclosed resources on *any* error path, and ships built-in post-quantum TLS 1.3 with **zero OpenSSL**.
- **Choosing between GC latency spikes and C memory bugs:** Garbage-collected languages stall under load; C and C++ ship buffer overflows and use-after-free bugs. SAL runs **at or ahead of C `-O3` and overflow-safe Rust** (up to **3.15× faster than C `-O3`** on alias-free workloads) with **no garbage collector** and **deterministic cleanup**.
- **Silent bugs in everyday math and refactors:** Mixing cents with dollars, silent integer overflow in release builds, or a "pure" helper secretly opening a socket or writing to disk. SAL catches unit mix-ups, hidden side effects, and broken invariants before code ships — and strips proven runtime checks out of the final binary for extra speed.
- **Rewriting the same logic for backend, browser, and edge:** Stop maintaining separate copies in Rust/Go, TypeScript, and C. Compile the exact same SAL codebase to native binaries, tiny WebAssembly modules, GPU shaders, C23, TypeScript, and microcontrollers.

---

## Speed & Compile Benchmarks

Measured on **Intel Core i9-13900KF** (Ubuntu 24.04, `clang 18.1.3`, `rustc 1.96.0`) with identical algorithms and verified identical checksums.

**Inspect every line to verify it's a fair fight:**
[SAL (`benchmarks/bench.sal`)](benchmarks/bench.sal) · [C (`benchmarks/bench.c`)](benchmarks/bench.c) · [Rust (`benchmarks/bench.rs`)](benchmarks/bench.rs) · [Harness (`benchmarks/harness.c`)](benchmarks/harness.c) · [Runner (`benchmarks/run.sh`)](benchmarks/run.sh) — reproduce locally with `bash benchmarks/run.sh`.

### Two compiler backends: instant dev loop + max-speed release

- **Fast dev loop (`sal check` / `sal run` / `sal build`):** Parallel parser, checker, MIR, and Cranelift JIT/AOT give instant edit-test-run cycles (**1 ms** single-file checks, **2.7 ms** native AOT, **~50 ms** for the entire 78-file standard library).
- **Production speed (`sal build --release`):** Full LLVM `-O3` optimization, automatic `noalias` register promotion, and proof-driven check removal.

| Workload | Command | Time | Throughput / Notes |
|---|---|---:|---|
| **111 lines** (`benchmarks/bench.sal`, 5 kernels) | `sal check` / `sal build` (Cranelift) | **1.1 ms / 2.7 ms** | **17× faster than `rustc`** (`46.2 ms`), **10× faster than `clang -O3`** (`27.8 ms`) |
| **111 lines** (`benchmarks/bench.sal`) | `sal build --target wasm` | **1.6 ms** | **2.9 KB** `.wasm` |
| **12,056 lines** (full 78-file Stdlib v1, 1,156 symbols) | `sal check --stdlib=stdlib` | **49.6 ms** | cold from scratch (~243k lines/sec) |
| **881,026 lines** (250 modules, 40,000 realistic fns*) | `sal check` | **0.84 s** | **1,053,713 lines/sec** (**10× faster than `rustc`** at `8.54 s`) |
| **881,026 lines** (250 modules, 40,000 realistic fns*) | `sal build --target wasm` | **3.71 s** | **237,519 lines/sec** (**4.8× faster than `rustc -O`**, **1.9× faster than 32-core `clang -O3`**) |
| **881,026 lines** (250 modules, 40,000 realistic fns*) | `sal build` (Parallel Cranelift AOT) | **8.72 s** | **101,001 lines/sec** (**2.0× faster than `rustc -O`** at `17.84 s`) |

*\*Realistic multi-module stress test with `choice` enums, `match`, `for` loops, cross-module helper calls, `try`/`Result` error propagation, and contracts against identical Rust (`rustc` `8.54 s` check / `17.84 s` `-O`) and 32-core parallel `clang -O3` (`6.89 s`).*

### Runtime speed (`--release` LLVM `-O3`, best of 7 runs, identical checksums)

*SAL keeps integer overflow and bounds safety enabled even in `--release`, so Rust is compiled with `-O -C overflow-checks=on` for apples-to-apples safety alongside unchecked `clang -O3` C.*

| Benchmark | **SAL (`--release`)** | Rust (`-O`, overflow-safe) | C (`clang -O3`, unchecked) | Takeaway |
|---|---:|---:|---:|---|
| **100M Two-Record Sweep** (`sweepAccounts`) | **42.2 ms** | 42.0 ms | 132.9 ms | **3.15× faster than C `-O3`** (safe automatic `noalias`, zero unsafe `restrict`) |
| **200M Policy Checks** (`benchAuthz`) | **139.8 ms** | 165.9 ms | 155.6 ms | **19% faster than safe Rust, 11% faster than C `-O3`** |
| **100M Financial Ledger** (`benchLedger`) | **54.6 ms** | 59.1 ms | 54.2 ms | **8% faster than safe Rust**, matches C `-O3` (1.83B tx/s; ~62× faster than Python) |
| **100M Modulo Histogram** (`benchBuckets`) | **105.1 ms** | 105.2 ms | 104.4 ms | **Matches C `-O3` & Rust** with zero loop bounds checks |
| **100M Checked Division** (`benchDivSum`) | **105.3 ms** | 104.5 ms | 104.6 ms | **Matches C `-O3` & Rust** with zero loop div-by-zero traps |

> **Where formal proofs beat default `rustc -O`:** On multi-export production kernels ([`docs/explanation/SAFETY_DRIVES_SPEED.md`](docs/explanation/SAFETY_DRIVES_SPEED.md)), proven contracts let SAL delete runtime checks that even default `rustc -O` has to keep — measuring **up to 2.3× faster than `rustc -O` on x86-64** (`6.61 ms` vs `15.51 ms` per 10M auth checks), **2.1× faster on Apple Silicon ARM64**, **44% smaller binaries** with zero heap allocations, and **82 ns/check in 1.7 KB** on an ESP32-P4 microcontroller.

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

```mermaid
flowchart LR
  SRC[".sal Source"] --> CHECK["Type, Safety, Secret & Effect Checker"]
  CHECK --> OPT["Verified Optimizer (removes proven checks)"]
  OPT --> NATIVE["Native: Fast Cranelift JIT/AOT · LLVM -O3"]
  OPT --> EDGE["Edge & Embedded: WebAssembly · ARM/RISC-V MCU"]
  OPT --> ACCEL["Specialized: WebGPU Shaders (WGSL) · Industrial PLC"]
  OPT --> INTEROP["Interop: C23 · TypeScript"]
  OPT --> PROVE["Formal Verification: SMT + Lean 4.36 Proofs"]
```

- **Zero runtime bloat:** SAL doesn't ship a heavy runtime or garbage collector — `examples/bank.sal` compiles to a **1.2 KB** WebAssembly module (your own apps can scale to any size, with near-zero baseline overhead).
- **No brittle relative file imports:** `use stdlib::crypto` resolves by logical namespace, never by `../../../crypto.sal`, so moving or reorganizing files never breaks callers.
- **Optional symbol-level incremental tooling ([SACE](docs/reference/SYMBOL_STORE_CONTRACT.md)):** SAL works cleanly with normal `.sal` files and Git, and also integrates with SACE so editing a function body without changing its signature re-verifies only that single function.

---

## Batteries Included: Stdlib v1

SAL ships a **15-namespace standard library** ready for real systems work out of the box — with zero OpenSSL, zero AWS-LC, zero BoringSSL, and zero `ring`:

| Layer | Namespaces | Highlights |
|---|---|---|
| **Verified Pure Core** | `bytes`, `utf8`, `text`, `encoding`, `hash`, `json`, `time` | **352 machine-checked Lean 4.36 proofs**, canonical JSON, hex/base64, SHA-256/BLAKE3/XXHash |
| **System & OS** | `log`, `os`, `fs`, `ipc`, `proc` | Atomic file writes, environment & process control, structured logging, Unix IPC, deterministic cleanup |
| **Post-Quantum Crypto & HTTP** | `crypto`, `crypto::compat`, `http` | **ML-KEM-768**, **ML-DSA-65**, **SLH-DSA**, **PQ-first TLS 1.3 (`X25519MLKEM768`)**, AEAD keyrings with single-use nonces, zero C crypto libs |
| **Embedded Database** | `sqlite` | Bundled SQLite with compiler-checked transactions and typed query bindings |

---

## How SAL Compares

| Feature | **SAL** | Rust | Go | C / C++ |
|---|---|---|---|---|
| Memory safety without GC | **Yes** (value semantics + direct ownership) | Yes (borrow checker) | No (GC) | No |
| Lifetime annotations | **None** | Required for refs | None | None |
| Single-use resource checking | **Built-in** | No | No | No |
| Automatic secret wiping & leak blocking | **Built-in** | Crate-level | No | Manual |
| Checked side effects | **Built-in** (pure by default) | No | No | No |
| Built-in formal prover + check removal | **Built-in** (SMT + Lean 4.36) | External tools | No | External tools |
| Native post-quantum TLS 1.3 in stdlib | **Built-in** (0 OpenSSL) | Crates | Partial | External libs |

---

## Verified, Not Just Tested

SAL's compiler, safety rules, check removal, and standard library are backed by machine-checked proofs and adversarial burn-in:

| Pillar | Verified Result |
|---|---|
| **Lean 4.36 formal proofs** | **173 audited modules** (8,137 declarations) + **352 standard library proofs** — **zero unproven placeholders or custom axioms** |
| **Protocol model checking (Quint)** | **12 formal models** · 74 invariants · **29 / 29 planted bugs caught** |
| **AWS Run 4 burn-in** (`c8id.24xlarge`) | **`0` bugs** across **10 live targets**, 687M+ concurrent ops, 20M+ fuzz inputs, 1.63M `Decimal128` oracle ops, 142k JIT + 92k WASM + 5k native runs |
| **Standard library test suite** | **249 tests** + **70 property checks** + **99 FFI tests**, zero memory or secret leaks under sanitizer audits |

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

| Topic | Where to Read |
|---|---|
| First program walkthrough | [`docs/tutorials/FIRST_PROGRAM.md`](docs/tutorials/FIRST_PROGRAM.md) |
| Language cheatsheet & full spec | [`docs/reference/CHEATSHEET.md`](docs/reference/CHEATSHEET.md) · [`docs/reference/SPEC.md`](docs/reference/SPEC.md) |
| AI agent reference | [`llms.txt`](llms.txt) · [`docs/reference/AGENT_GUIDE.md`](docs/reference/AGENT_GUIDE.md) |
| Speed & proof-elision ledger | [`docs/explanation/SAFETY_DRIVES_SPEED.md`](docs/explanation/SAFETY_DRIVES_SPEED.md) · [`benchmarks/run.sh`](benchmarks/run.sh) |
| Formal verification & burn-in report | [`docs/explanation/FORMAL_VERIFICATION.md`](docs/explanation/FORMAL_VERIFICATION.md) |
| Multi-target compilation guide | [`docs/guides/MULTI_TARGET.md`](docs/guides/MULTI_TARGET.md) |
| Proving & testing guide | [`docs/guides/PROVING_AND_TESTING.md`](docs/guides/PROVING_AND_TESTING.md) |
| **Roadmap (Phase 1.1 complete → Phase 2)** | [`docs/ROADMAP.md`](docs/ROADMAP.md) |

---

<div align="center">
  <sub>MIT Licensed · Built with stable Rust &amp; verified in Lean 4.36</sub>
</div>
