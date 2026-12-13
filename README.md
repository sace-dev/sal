<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/sal-apollo-banner-dark.svg" />
    <img src="assets/logo/sal-apollo-banner-light.svg" alt="SAL — Symbol-Addressed Language" width="720" />
  </picture>
</div>

<div align="center">

**Zero files · Zero GC · Zero `'a` lifetimes · Zero legacy baggage · 10 targets + Lean 4.36**

[![10 compilation targets](https://img.shields.io/badge/targets-10_%2B_Lean_4.36-D86036?style=flat-square)](#how-one-core-reaches-10-targets)
[![Phase 1.1 in progress](https://img.shields.io/badge/Phase_1.1-in_progress-477F91?style=flat-square)](docs/ROADMAP.md)
[![Lean 4.36 and Quint](https://img.shields.io/badge/verified-717_Lean_theorems_%2B_10_Quint_models-C99536?style=flat-square)](#verified-by-numbers)
[![AWS Run 4 burn-in across 10 live targets](https://img.shields.io/badge/AWS_Run_4-0_bugs_%C2%B7_10_live_targets-D86036?style=flat-square)](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)
[![MIT License](https://img.shields.io/badge/license-MIT-171B20?style=flat-square)](LICENSE)

[Quick start](#quick-start) · [Architecture](#how-one-core-reaches-10-targets) · [Scorecard](#verified-by-numbers) · [Docs](docs/README.md) · [Roadmap](docs/ROADMAP.md)

</div>

## Why SAL

SAL keeps cents and milliseconds distinct, checks secret flow at covered sinks, proves contracts with SMT and Lean 4.36, and limits a contract-preserving body edit to one symbol. The typed symbol graph carries identity and dependencies in SACE / `SalStore v1`; a `.sal` text projection is how you read, diff, and run programs with the CLI.

```bash
cargo run -q -p sal-cli -- run examples/bank.sal transferDemo 1000 250
```

The native JIT prints `transferDemo([1000, 250]) = 250`.

> [!NOTE]
> **Phase 0, Stage A, Phase 1.0, and Verification Phases 0–4B are complete; Phase 1.1 is in progress.** `SAL-MIR`, LLVM `--release`/`--size` builds, `sal test`, `sal prove`, `sal emit lean --prove`, and 10 compilation targets are live today. Direct ownership, Stdlib v1, and packaged platform hosts are next. [Roadmap](docs/ROADMAP.md)

### Modern SAL in 40 lines

This complete, runnable projection combines a nominal `unit`, exclusive `edit` mutation, `requires`/`ensures` contracts with `old(...)`, an expression `if`, a unit `test`, and a universally quantified `law`. Save it as `credit.sal` and run `check`, `test`, or `emit lean --prove`.

```sal
unit Cents: Int

record Account
  balance: Cents
end

function credit(edit account: Account, amount: Cents) returns Cents
  effects none
  requires amount > 0 Cents
  requires account.balance >= 0 Cents
  requires account.balance <= 1000000000 Cents
  requires amount <= 1000000000 Cents
  ensures account.balance == old(account.balance) + amount
  ensures result == account.balance
do
  account.balance = account.balance + amount
  return account.balance
end

function clampTransfer(amount: Cents, limit: Cents) returns Cents
  effects none
  requires amount >= 0 Cents and limit >= 0 Cents
  ensures result >= 0 Cents and result <= limit
  return if amount > limit
    limit
  else
    amount
  end
end

test "credit adds cents to balance"
  var account = Account(balance: 1000 Cents)
  assertEq(credit(edit account, 250 Cents), 1250 Cents)
end

law clampStaysWithinLimit(amount: UInt32, limit: UInt32)
  let capped = clampTransfer((amount as Int) Cents, (limit as Int) Cents)
  ensures capped >= 0 Cents and capped <= (limit as Int) Cents
end
```

## How one core reaches 10 targets

```mermaid
flowchart LR
    symGraph["Typed symbols · SalStore / SACE"] --> checkedCore["Checked core · SAL-MIR & FIR"]
    checkedCore --> nativeTargets["Cranelift JIT/AOT · LLVM -O3/-Oz (--proofs) · WASM 1.0"]
    checkedCore --> hostTargets["C11 · Rust · Swift 6 · Kotlin/JVM · JS"]
    checkedCore --> deviceTargets["WGSL · Structured Text · Lean 4.36 (--prove)"]
    classDef slate fill:#171B20,color:#F4EBD9,stroke:#477F91
    classDef cream fill:#F4EBD9,color:#171B20,stroke:#C99536
    class symGraph,checkedCore slate
    class nativeTargets,hostTargets,deviceTargets cream
```

WGSL covers a compute subset. Managed hosts such as the JVM and JavaScript engines can still run their own garbage collectors. Certified proof facts from `sal prove --lean --emit-facts` feed `sal build --release --proofs` to elide proved runtime traps. [Safety drives speed](docs/explanation/SAFETY_DRIVES_SPEED.md)

## SAL vs. Rust, Go, and C/C++

| | SAL | Rust | Go | C / C++ |
| --- | --- | --- | --- | --- |
| Compilation inputs | Typed symbols and stored dependencies | Source modules and crates | Source packages | Translation units |
| Memory | Mutable Value Semantics, copy-on-write, deterministic drops | Ownership, borrows, deterministic drops | Tracing GC | Manual management and C++ RAII |
| Lifetime annotations | None | Elided where possible, explicit where needed | None | No borrow lifetime annotations |
| Decimal values | Built-in `Decimal` (Decimal128) | Library types | Library types | Toolchain or library types |
| Effect boundaries | Checked per-function budget | Library or application policy | Library or application policy | Library or application policy |
| Contracts & proofs | Built-in `requires`/`ensures`/`law`, SMT + Lean 4.36 | External tools / macros | Tests / external tools | External tools / sanitizers |
| Incremental work | One symbol when its stored contract holds | Incremental compiler queries | Package build cache | Translation units and build cache |

## Verified by numbers

### Current formal verification (`main`)

| Layer | Coverage & evidence |
| --- | --- |
| Lean 4.36 proofs | **20 suites / 191 files / 717 theorems** with **0 `sorry`, `admit`, or custom axioms**, independently checked by `sal-axiom-audit` and `leanchecker --fresh`. |
| Quint & Apalache models | **10 formal models / 51 invariants / 26 planted negative bugs** (every planted bug caught by model checking / simulation). |
| Prover & certified codegen | `sal prove` combines Tier 0 algebraic/interval reasoning, Bitwuzla/Z3 SMT, and an HMAC-authenticated cache; `sal emit lean --prove` extracts kernel-checked Lean 4.36 proofs that feed `sal build --release --proofs`. |

### AWS Run 4 burn-in (commit `2c93bfc`)

**AWS Run 4** tested commit `2c93bfc` on a `c8id.24xlarge` (96 vCPU, 192 GB RAM) in **20m 34s** (~**$1.82**) on stable Rust, recording **`unique_bugs: 0` across all 10 live targets**. [Run details and scope](docs/explanation/FORMAL_VERIFICATION.md#aws-run-4)

| Run 4 evidence (`2c93bfc`) | Result |
| --- | --- |
| Runtime & hostile inputs | **687,291,018** concurrent ops (0 races/leaks); **20,295,547** parser/checker/IR inputs (0 crashes). |
| Arithmetic & compiled runs | **1,629,936** Decimal128 oracle ops; **142,296** JIT programs, **92,386** WASM runs, **5,049** native AOT binaries. |
| Host emitters | **4,380 each** for C11, Rust, and Swift 6; **2,192** Kotlin/JVM and **2,019** JS/V8 runs. |
| GPU & PLC | **12,936/12,936** live WGSL shaders on Mesa LavaPipe Vulkan (`i64` parity); **842/842** Structured Text binaries (`SAL_FAULT`). |
| Symbol graph & toolchains | **34,541** edits on 50k-symbol SACE graphs (**35.9 ms p50**, **65.6 ms p99**); **37/37** Phase 0 tests across **15/15** non-nightly toolchains. |

The execution oracle compares checked AST interpretation, an executable Lean specification, independent Decimal128 arithmetic and target results, and metamorphic checks. [Oracle design](docs/explanation/FORMAL_VERIFICATION.md#four-layers-compare-execution)

## Quick start

From a SAL checkout with Rust 1.96 or later, run the CLI against the bundled examples (or `credit.sal` above):

```bash
cargo run -q -p sal-cli -- check examples/bank.sal
cargo run -q -p sal-cli -- run examples/bank.sal transferDemo 1000 250
cargo run -q -p sal-cli -- test credit.sal
cargo run -q -p sal-cli -- prove examples/plc_interlock.sal
cargo run -q -p sal-cli -- build --release examples/bank.sal -o bank.o
cargo run -q -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm
cargo run -q -p sal-cli -- emit lean --prove examples/plc_interlock.sal
cargo run -q -p sal-cli -- emit st examples/plc_interlock.sal
```

## Documentation map

| What you need | Start here |
| --- | --- |
| Find a path | [Documentation hub](docs/README.md) |
| Learn by doing | [Run the ledger](docs/tutorials/FIRST_PROGRAM.md) |
| Build, test, and prove | [Multi-target build guide](docs/guides/MULTI_TARGET.md) · [Proving and testing guide](docs/guides/PROVING_AND_TESTING.md) |
| Understand the design | [Philosophy](docs/explanation/PHILOSOPHY.md) · [Concurrency](docs/explanation/CONCURRENCY.md) · [Formal verification](docs/explanation/FORMAL_VERIFICATION.md) · [Safety drives speed](docs/explanation/SAFETY_DRIVES_SPEED.md) |
| Look up a rule | [Cheat sheet](docs/reference/CHEATSHEET.md) · [Language spec](docs/reference/SPEC.md) · [Symbol-store contract](docs/reference/SYMBOL_STORE_CONTRACT.md) · [Apollo brand and logo kit](docs/reference/BRAND.md) |
| Read the papers | [Proof-carrying compilation](docs/papers/PROOF_CARRYING_COMPILATION.md) · [Verified core and SACE](docs/papers/VERIFIED_CORE_AND_SACE.md) |
| See what's planned | [Roadmap](docs/ROADMAP.md) · [Future architecture (UI/HMI & PQC)](docs/design/FUTURE_ARCHITECTURE.md) |
