<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Systems Language with Built-In Proofs" width="720" />
  </picture>
</div>

<div align="center">

### Rust's safety. C's speed. Swift's readability. Built-in proofs that make your code faster.

SAL is a compiled systems language with **no garbage collector**, **no lifetime annotations**, **automatic secret wiping**, **built-in post-quantum TLS 1.3** (no OpenSSL), and a **built-in formal prover** — compiling one codebase to native binaries, 1.2 KB WebAssembly, GPU shaders, and bare-metal firmware.

[![Release v1.1.7](https://img.shields.io/badge/release-v1.1.7-477F91?style=flat-square)](docs/ROADMAP.md)
[![10 compilation targets](https://img.shields.io/badge/targets-10_%2B_Lean_4.36-D86036?style=flat-square)](#one-language-10-targets)
[![Lean 4.36 verified](https://img.shields.io/badge/Lean_4.36-173_modules_%2B_352_stdlib_proofs-C99536?style=flat-square)](#verified-not-just-tested)
[![AWS Run 4 burn-in](https://img.shields.io/badge/burn--in-0_bugs_%C2%B7_687M_ops-D86036?style=flat-square)](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)
[![MIT License](https://img.shields.io/badge/license-MIT-171B20?style=flat-square)](LICENSE)

[Why SAL](#why-sal) · [Show Me the Code](#show-me-the-code) · [10 Targets](#one-language-10-targets) · [Stdlib v1](#batteries-included-stdlib-v1) · [Compare](#how-sal-compares) · [Quick Start](#try-it-in-30-seconds) · [VS Code & AI Agents](#editor-support--ai-agents) · [Docs](docs/README.md)

</div>

---

## Why SAL

Most systems languages make you pick your poison: fight a borrow checker, live with garbage-collector pauses, or hope your C memory bugs stay hidden. SAL gives you **memory safety, predictable performance, and built-in verification** without the syntax tax:

- **No unit mix-ups:** Money, timestamps, and IDs can never be accidentally added or swapped — enforced at compile time with zero runtime overhead.
- **No forgotten keys, locks, or transactions:** Sensitive handles like keyrings, one-time crypto nonces, and database transactions must be used or closed exactly once. Reusing a nonce or leaking a handle simply won't compile.
- **Secrets that refuse to leak:** Mark sensitive values as secret and the compiler blocks accidental logging, formatting, or network leaks — then wipes their memory automatically when you're done.
- **Memory safety without lifetime headaches or GC pauses:** Deterministic cleanup with no garbage collector and no borrow-checker lifetime annotations.
- **Proofs that delete runtime checks:** Write simple rules and guarantees next to your functions. When the compiler proves a check can never fail, it strips that check out of the final binary for free speed.
- **No hidden side effects:** Functions are pure by default. If a function allocates memory, touches disk, or opens a network socket, its signature has to declare it.

---

## Show Me the Code

> *GitHub code blocks below use `lua` fencing for readable syntax coloring until GitHub Linguist adds `.sal`. For full native SAL highlighting, smart block-end matching, and bundled **`SAL Apollo Dark`** / **`SAL Apollo Light`** themes, install the zero-daemon VS Code / Cursor extension in [`editors/vscode/`](editors/vscode/README.md).*

### 1. Provable business logic in 38 lines

Money cannot be mixed with plain numbers, mutation is explicit, functions are pure by default, and rules written right next to the code are both tested and mathematically proved:

```lua
unit Cents: Int

record Account
  balance: Cents
end

function credit(edit account: Account, amount: Cents) returns Cents
  requires amount > 0 Cents and amount <= 1000000000 Cents
  requires account.balance >= 0 Cents and account.balance <= 1000000000 Cents
  ensures account.balance == old(account.balance) + amount and result == account.balance
do
  account.balance = account.balance + amount
  return account.balance
end

function clampTransfer(amount: Cents, limit: Cents) returns Cents
  requires amount >= 0 Cents and limit >= 0 Cents
  ensures result >= 0 Cents and result <= limit
do
  return if amount > limit
    limit
  else
    amount
  end
end

test "credit adds cents to balance" effects [alloc]
do
  var account = Account(balance: 1000 Cents)
  var ledger: List<Cents> = listNew()
  ledger.push(credit(edit account, 250 Cents))
  assertEq(ledger.get(0), 1250 Cents)
end

law clampStaysWithinLimit(amount: UInt32, limit: UInt32)
  let capped = clampTransfer(amount as Int Cents, limit as Int Cents)
  ensures capped >= 0 Cents and capped <= limit as Int Cents
end
```

### 2. Real-world SAL: Post-quantum vault + canonical JSON in 48 lines

[`examples/pqc_vault.sal`](examples/pqc_vault.sal) performs a post-quantum **ML-KEM-768** key exchange, wipes the shared secret automatically, seals canonical JSON with a one-time nonce that cannot be reused, rotates keys, decrypts, and verifies cleanup at compile time — with **zero OpenSSL and zero AWS-LC**:

```lua
use stdlib::crypto
use stdlib::json

function sealAndRotate(
  edit ring: KeyRing,
  note: String,
  tenant: String
) returns Result<String, CryptoError>
  effects [alloc]
do
  var document = docNew()
  let root = document.addObject()
  let noteValue = document.addString(note)
  document.objectSet(root, ObjectEntry(key: "note", valueId: noteValue))
  document.setRoot(root)
  let canonicalJson = document.stringifyCanonical()
  docDrop(take document)

  let nonce = try nonceNew()
  let envelope = try ring.keyringSeal(take nonce, SealInput(plaintext: canonicalJson.toBytes(), context: tenant.toBytes()))
  let rotatedKeyId = try ring.keyringRotate()
  if rotatedKeyId == 0
    return Err(CryptoError::Internal)
  end
  let plaintext = try ring.keyringOpen(envelope, tenant.toBytes())
  return Ok(plaintext.toString())
end

function verifyPqcVault(note: String, tenant: String) returns Result<String, CryptoError>
  effects [alloc]
do
  let keyPair = try kemKeygen(KemAlg::MlKem768)
  let encapsulated = try kemEncapsulate(KemAlg::MlKem768, keyPair.publicKey)
  let sharedSecret: Secret<Bytes> = try kemDecapsulate(KemAlg::MlKem768, keyPair.secretKey, encapsulated.ciphertext)
  if not secretEq(encapsulated.sharedSecret, sharedSecret)
    return Err(CryptoError::AuthFailed)
  end

  var ring = try keyringNew(CryptoPolicy::PostQuantumStrict, AeadAlg::ChaCha20Poly1305)
  let vaultResult = ring.sealAndRotate(note, tenant)
  try keyringClose(take ring)
  return vaultResult
end

test "post-quantum vault seals canonical JSON across key rotation" effects [alloc]
do
  assertEq(verifyPqcVault("approve-wire-42", "treasury"), Ok("{\"note\":\"approve-wire-42\"}"))
end
```

---

## One Language, 10 Targets

Write your logic once, verify it once, and compile straight to the target you need — from instant dev runs and optimized native binaries to tiny WebAssembly modules, GPU shaders, bare-metal microcontrollers, and machine-checked mathematical proofs:

```mermaid
flowchart LR
  SRC[".sal Source"] --> CHECK["Type, Safety, Secret & Effect Checker"]
  CHECK --> OPT["Verified Optimizer (removes proven checks)"]
  OPT --> NATIVE["Native: Fast JIT · AOT · LLVM -O3"]
  OPT --> EDGE["Edge & Embedded: WebAssembly (< 2 KB) · ARM/RISC-V MCU (< 1.5 KB)"]
  OPT --> ACCEL["Specialized: WebGPU Shaders (WGSL) · Industrial PLC"]
  OPT --> INTEROP["Interop: C23 · TypeScript"]
  OPT --> PROVE["Formal Verification: SMT + Lean 4.36 Proofs"]
```

- **Tiny binaries enforced in CI:** `examples/bank.sal` compiles to a **1.2 KB** WebAssembly module (sub-2 KB WebAssembly and sub-1.5 KB microcontroller budgets) — ideal for zero-server browser apps, edge workers, and embedded hardware.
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

# 3. Type-check and verify canonical formatting
cargo run -q -p sal-cli -- check --stdlib=stdlib examples/pqc_vault.sal
cargo run -q -p sal-cli -- fmt --check examples/pqc_vault.sal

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
| Why safety drives speed | [`docs/explanation/SAFETY_DRIVES_SPEED.md`](docs/explanation/SAFETY_DRIVES_SPEED.md) |
| Formal verification & burn-in report | [`docs/explanation/FORMAL_VERIFICATION.md`](docs/explanation/FORMAL_VERIFICATION.md) |
| Multi-target compilation guide | [`docs/guides/MULTI_TARGET.md`](docs/guides/MULTI_TARGET.md) |
| Proving & testing guide | [`docs/guides/PROVING_AND_TESTING.md`](docs/guides/PROVING_AND_TESTING.md) |
| **Roadmap (Phase 1.1 complete → Phase 2)** | [`docs/ROADMAP.md`](docs/ROADMAP.md) |

---

<div align="center">
  <sub>MIT Licensed · Built with stable Rust &amp; verified in Lean 4.36</sub>
</div>
