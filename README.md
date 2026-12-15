<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Systems Language with Built-In Proofs" width="720" />
  </picture>
</div>

<div align="center">

### Rust's safety. C's speed. Swift's readability. Built-in proofs that delete runtime checks.

SAL is a compiled systems language with **zero GC**, **zero `'a` lifetimes**, compile-time `Secret<T>` zeroization, native **post-quantum TLS 1.3** (zero OpenSSL), and an integrated **Lean 4.36** prover — compiling one codebase to native `LLVM -O3`, sub-2 KB WebAssembly, WebGPU shaders, and bare-metal microcontrollers.

[![Release v1.1.7](https://img.shields.io/badge/release-v1.1.7-477F91?style=flat-square)](docs/ROADMAP.md)
[![10 compilation targets](https://img.shields.io/badge/targets-10_%2B_Lean_4.36-D86036?style=flat-square)](#one-language-10-targets)
[![Lean 4.36 verified](https://img.shields.io/badge/Lean_4.36-173_modules_%2B_352_stdlib_proofs-C99536?style=flat-square)](#verified-not-just-tested)
[![AWS Run 4 burn-in](https://img.shields.io/badge/burn--in-0_bugs_%C2%B7_687M_ops-D86036?style=flat-square)](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)
[![MIT License](https://img.shields.io/badge/license-MIT-171B20?style=flat-square)](LICENSE)

[Why SAL](#why-sal) · [Show Me the Code](#show-me-the-code) · [10 Targets](#one-language-10-targets) · [Stdlib v1](#batteries-included-stdlib-v1) · [Compare](#how-sal-compares) · [Quick Start](#try-it-in-30-seconds) · [VS Code & AI Agents](#editor-support--ai-agents) · [Docs](docs/README.md)

</div>

---

## Why SAL

Most systems languages force a trade-off: fight a borrow checker, live with a garbage collector, or hope your C memory bugs stay hidden. SAL takes a different path — **mutable value semantics + linear types + checked contracts** — so entire classes of production bugs cannot compile:

- **No unit mix-ups:** `unit Cents: Int` and `unit Millis: Int` are distinct types at compile time and plain 64-bit integers at runtime.
- **No forgotten keys, locks, or transactions:** Linear `must record` types (`KeyRing`, `EphemeralNonce`, SQLite transactions) must be consumed exactly once. Reusing a crypto nonce or leaking a handle is a compile error.
- **Secrets that refuse to leak:** `Secret<T>` blocks accidental logging, string formatting, or FFI egress at compile time and wipes stack and heap bytes automatically on scope exit.
- **Zero `'a` lifetimes, zero GC pauses:** `read` / `edit` / `take` parameter modes and direct `Own<T>` ownership give deterministic RAII cleanup without lifetime annotations or stop-the-world pauses.
- **Proofs that make binaries *faster*:** Write `requires` / `ensures` contracts next to your functions. When SMT or Lean 4.36 proves them, `--proofs` deletes redundant bounds, overflow, and division checks from LLVM IR.
- **Pure by default, explicit effects:** Any function that allocates, touches the filesystem, opens a socket, or calls FFI must declare `effects [...]`. Reading a signature tells you everything it can do.

---

## Show Me the Code

> *GitHub code blocks below use `lua` fencing for readable syntax coloring until GitHub Linguist adds `.sal`. For full native SAL highlighting, grammar-aware `start ↔ end` matching, and bundled **`SAL Apollo Dark`** / **`SAL Apollo Light`** themes, install the zero-daemon VS Code / Cursor extension in [`editors/vscode/`](editors/vscode/README.md).*

### 1. Provable domain logic in 38 lines

Nominal units, exclusive `edit` mutation, pure-by-default functions, `requires` / `ensures` contracts with `old(...)`, a built-in `test`, and a universally quantified `law` that compiles directly to a Lean 4 theorem:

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

[`examples/pqc_vault.sal`](examples/pqc_vault.sal) performs an **ML-KEM-768** post-quantum key exchange, protects the shared key in `Secret<Bytes>`, seals canonical JSON with a single-use linear `EphemeralNonce` (`take nonce`) inside a linear `KeyRing` under `CryptoPolicy::PostQuantumStrict`, rotates keys, decrypts, and proves the keyring is closed — with **zero OpenSSL and zero AWS-LC**:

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

Every SAL program type-checks and lowers into one verified typed MIR, then compiles directly to the backend you need — from instant JIT development runs and `LLVM -O3` production binaries to sub-2 KB WebAssembly modules, WebGPU shaders, bare-metal firmware, and machine-checked Lean 4.36 proofs:

```mermaid
flowchart LR
  SRC[".sal Source + Namespace Graph"] --> CHECK["Type, Ownership, Secret & Effect Checker"]
  CHECK --> MIR["Typed MIR + Proof Elision (--proofs)"]
  MIR --> NATIVE["Native: Cranelift JIT · Cranelift AOT · LLVM -O3"]
  MIR --> EDGE["Edge & Embedded: WASM (< 2 KB) · ARM/RISC-V MCU (< 1.5 KB)"]
  MIR --> ACCEL["Specialized: WebGPU WGSL · IEC 61131-3 PLC ST"]
  MIR --> INTEROP["Interop: C23 · TypeScript"]
  MIR --> PROVE["Formal Verification: SMT + Lean 4.36 Proofs"]
```

- **Sub-2 KB WebAssembly & sub-1.5 KB MCU budgets** are enforced in CI (`examples/bank.sal` compiles to a **1.2 KB** `.wasm` module) — ideal for zero-server browser apps, edge workers, and embedded targets.
- **No brittle relative file imports:** `use stdlib::crypto` resolves by logical namespace, never by `../../../crypto.sal`, so moving or refactoring code never breaks callers.
- **Optional symbol-addressed editing ([SACE](docs/reference/SYMBOL_STORE_CONTRACT.md)):** SAL works cleanly with plain `.sal` files and standard Git, and also integrates with SACE so editing a function body without changing its contract re-verifies only that single symbol.

---

## Batteries Included: Stdlib v1

SAL ships a **15-namespace standard library** designed for real single-threaded systems work out of the box — with zero OpenSSL, zero AWS-LC, zero BoringSSL, and zero `ring`:

| Layer | Namespaces | Highlights |
|---|---|---|
| **Verified Pure Core** | `bytes`, `utf8`, `text`, `encoding`, `hash`, `json`, `time` | **352 kernel-proved Lean 4.36 obligations** (`0 sorry`), canonical JSON, hex/base64, SHA-256/BLAKE3/XXHash |
| **System & OS** | `log`, `os`, `fs`, `ipc`, `proc` | Atomic file writes, environment & process control, structured logging, Unix IPC, deterministic RAII cleanup |
| **Native Post-Quantum Crypto & HTTP** | `crypto`, `crypto::compat`, `http` | **ML-KEM-768**, **ML-DSA-65**, **SLH-DSA**, **PQ-first TLS 1.3 (`X25519MLKEM768`)**, AEAD keyrings with linear single-use nonces, zero C crypto libs |
| **Embedded Database** | `sqlite` | Bundled SQLite with linear `must` transactions and typed query bindings |

---

## How SAL Compares

| Feature | **SAL** | Rust | Go | C / C++ |
|---|---|---|---|---|
| Memory safety without GC | **Yes** (`read`/`edit`/`take` + `Own<T>`) | Yes (borrow checker) | No (GC) | No |
| Lifetime annotations (`'a`) | **None** | Required for refs | None | None |
| Linear single-use resources (`must`) | **Native** | No (Drop is affine) | No | No |
| Compile-time `Secret<T>` zeroization | **Native** (sink checks + wipe) | Crate-level | No | Manual |
| Checked side effects (`effects [...]`) | **Native** (pure by default) | No | No | No |
| Built-in formal prover + check elision | **Native** (SMT + Lean 4.36) | External tools | No | External tools |
| Native post-quantum TLS 1.3 in stdlib | **Built-in** (0 OpenSSL) | Crates | Partial | External libs |

---

## Verified, Not Just Tested

SAL's compiler, ownership rules, proof elision, and standard library are backed by machine-checked proofs and adversarial burn-in — not marketing slides:

| Pillar | Verified Result |
|---|---|
| **Lean 4.36 formal proofs** | **173 audited modules** (8,137 declarations) + **352 stdlib kernel proofs** — **0 `sorry`, 0 `admit`, 0 extra axioms** (`leanchecker` + `sal-axiom-audit`) |
| **Quint protocol models** | **12 formal models** · 74 invariants · **29 / 29 planted negative bugs caught** |
| **AWS Run 4 burn-in** (`c8id.24xlarge`) | **`0` bugs** across **10 live targets**, 687M+ concurrent ops, 20M+ fuzz inputs, 1.63M `Decimal128` oracle ops, 142k JIT + 92k WASM + 5k AOT runs |
| **Stdlib test & law suite** | **249 stdlib tests** + **70 property laws** + **99 FFI tests**, 0 leaks under sanitizer & release-scrub audits |

Full audit logs and methodology live in [`docs/explanation/FORMAL_VERIFICATION.md`](docs/explanation/FORMAL_VERIFICATION.md).

---

## Try It in 30 Seconds

Requires stable Rust (`cargo`). Clone the repo and run directly with `sal-cli`:

```bash
# 1. Run an example instantly with the native Cranelift JIT
cargo run -q -p sal-cli -- run examples/bank.sal transferDemo 1000 250

# 2. Run the post-quantum ML-KEM-768 + canonical JSON vault test
cargo run -q -p sal-cli -- test --stdlib=stdlib examples/pqc_vault.sal

# 3. Type-check and verify canonical formatting
cargo run -q -p sal-cli -- check --stdlib=stdlib examples/pqc_vault.sal
cargo run -q -p sal-cli -- fmt --check examples/pqc_vault.sal

# 4. Compile to a release native binary (LLVM -O3) or 1.2 KB WebAssembly
cargo run -q -p sal-cli -- build --release examples/bank.sal -o bank
cargo run -q -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm

# 5. Machine-check a stdlib function in Lean 4.36 (requires Lean 4)
cargo run -q -p sal-cli -- prove --lean --entry xxhLanesFold stdlib/hash/pure.sal
```

---

## Editor Support & AI Agents

- **VS Code & Cursor Extension ([`editors/vscode/`](editors/vscode/README.md)):** Zero-daemon syntax highlighting, grammar-aware `start ↔ end` block matching (highlighting the exact matching keyword pair under your cursor), and two bundled semantic themes — **`SAL Apollo Dark`** and **`SAL Apollo Light`**. Even the TextMate grammar itself is generated by SAL in [`editors/sal_grammar.sal`](editors/sal_grammar.sal).
- **AI Coding Agents ([`llms.txt`](llms.txt) & [`docs/reference/AGENT_GUIDE.md`](docs/reference/AGENT_GUIDE.md)):** Drop `llms.txt` or `AGENT_GUIDE.md` into your agent's context for the complete `v1.1.7` syntax, stdlib catalog, `Secret<T>` / `must` rules, and idiomatic patterns.

---

## Documentation & Roadmap

| Topic | Where to Read |
|---|---|
| First program walkthrough | [`docs/tutorials/FIRST_PROGRAM.md`](docs/tutorials/FIRST_PROGRAM.md) |
| Language cheatsheet & full spec | [`docs/reference/CHEATSHEET.md`](docs/reference/CHEATSHEET.md) · [`docs/reference/SPEC.md`](docs/reference/SPEC.md) |
| AI agent reference | [`llms.txt`](llms.txt) · [`docs/reference/AGENT_GUIDE.md`](docs/reference/AGENT_GUIDE.md) |
| Why safety drives speed (`--proofs`) | [`docs/explanation/SAFETY_DRIVES_SPEED.md`](docs/explanation/SAFETY_DRIVES_SPEED.md) |
| Formal verification & burn-in report | [`docs/explanation/FORMAL_VERIFICATION.md`](docs/explanation/FORMAL_VERIFICATION.md) |
| Multi-target compilation guide | [`docs/guides/MULTI_TARGET.md`](docs/guides/MULTI_TARGET.md) |
| Proving & testing guide | [`docs/guides/PROVING_AND_TESTING.md`](docs/guides/PROVING_AND_TESTING.md) |
| **Roadmap (Phase 1.1 complete → Phase 2)** | [`docs/ROADMAP.md`](docs/ROADMAP.md) |

---

<div align="center">
  <sub>MIT Licensed · Built with stable Rust &amp; verified in Lean 4.36</sub>
</div>
