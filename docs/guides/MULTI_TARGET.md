<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Build SAL for a target

SAL ships 15 compilation and emission paths from one checked module. From the repository root with Rust 1.96 or later, check the ledger fixture first:

```bash
cargo run -p sal-cli -- check examples/bank.sal
```

Expect `6 symbol(s) verified`. Every CLI command that accepts `<path>...` (`check`, `test`, `build`, `emit`, `prove`) takes one or more `.sal` files or directories (expanding immediate `.sal` children without following symlinks) and merges them into one checked module with file-local diagnostics.

To tree-shake a build or emission down to the transitive closure of specific entry points, pass `--entry <fn>` (repeatable, or `--entry=<fn>`). Supported by `sal build` (native Cranelift, LLVM, WASM, and web), `sal emit <target>` (`c`, `rust`, `swift`, `kotlin`, `js`, `wgsl`, `glsl`, `st`), `sal emit llvm`, `sal emit lean`, `sal emit quint`, and `sal prove`. Every command except `fmt` also accepts `--manifest <path>` (auto-discovered in input directories), `--stdlib[=<dir>]`, and `--diag-format=text|json`.

**Proof-carrying compilation (10/10 targets):** All 10 proof-consuming paths accept `--proofs <facts> [--elide=certified|smt]` (using signed facts from `sal prove --emit-facts`): Cranelift JIT (`run`/`bench`), Cranelift Native AOT (`build --target native`), LLVM (`build --release|--size`, `emit llvm`), WASM/Web (`build --target wasm|web`), and all 7 source emitters (`emit c|rust|swift|kotlin|js|wgsl|st`). Native, LLVM, WASM/Web, JIT, C11, and WGSL print elision reports; Rust, Swift, Kotlin, JS, and ST elide silently. `glsl`, `lean`, and `quint` do not consume proofs.

## 1. Cranelift JIT (`sal run`, `sal bench`)

```bash
cargo run -p sal-cli -- run [--proofs bank.facts [--elide=certified|smt]] examples/bank.sal transferDemo 1000 250
cargo run -p sal-cli -- bench [--proofs bank.facts [--elide=certified|smt]] examples/bank.sal transferDemo 1000 250
```

Expect `transferDemo([1000, 250]) = 250` and a 1,000,000-call benchmark. JIT entry points accept and return 64-bit `Int` arguments; wrap record or unit APIs in a thin integer entry when invoking from the CLI.

## 2. Cranelift Native AOT (`sal build`)

Compile a standalone native object (`.o`) for the host architecture and link it with a C-ABI caller. Save `bank-main.c` (reused for LLVM and C11 below):

```c
#include <stdint.h>
#include <stdio.h>
extern int64_t transferDemo(int64_t, int64_t);
int main(void) {
    printf("%lld\n", (long long)transferDemo(1000, 250));
    return 0;
}
```

```bash
cargo run -p sal-cli -- build --target native [--proofs bank.facts [--elide=certified|smt]] [--link <lib_or_path>] examples/bank.sal -o bank.o
cc bank-main.c bank.o -o bank-native && ./bank-native
```

`--target native` is the default and prints the C-ABI export list (`transferDemo`, `applyTransfer`, `fibonacci`). Pass `--link <lib_or_path>` (repeatable) to link additional native libraries or object paths. Whenever a module references runtime helpers (such as `Decimal`, `String`, `Bytes`, or containers), `sal build` automatically stages `libsal_rt.a` next to the `.o` file and prints the archive path and link flags.

## 3. LLVM Optimized Native (`sal build --release`, `sal emit llvm`)

`--release` lowers through `SAL-MIR` to LLVM IR and compiles at `-O3`; `--size` compiles at `-Oz -ffunction-sections -fdata-sections`. `sal` locates `clang` via `$SAL_CLANG`, `clang` / `clang-NN` on `PATH`, or toolchains bundled with Lean/Swift. Pass `-g` to emit DWARF debug info and located traps, and `--link <lib_or_path>` for native linking.

```bash
cargo run -p sal-cli -- build --release [-g] [--entry transferDemo] [--link <lib_or_path>] examples/bank.sal -o bank.o
cc bank-main.c bank.o -o bank-release && ./bank-release
```

Add `--proofs <facts>` (from `sal prove --emit-facts`) to elide certified runtime checks (`--elide=certified`, default), or `--elide=smt` to also elide contract clauses backed by two-solver SMT facts. Inspect the exact LLVM IR with:

```bash
cargo run -p sal-cli -- emit llvm [--size] [-g] [--proofs bank.facts [--elide=certified|smt]] [--entry transferDemo] examples/bank.sal
```

## 4. WebAssembly 1.0 (`sal build --target wasm`)

```bash
cargo run -p sal-cli -- build --target wasm [--proofs bank.facts [--elide=certified|smt]] examples/bank.sal -o bank.wasm
node --input-type=module -e 'import {readFileSync} from "node:fs"; import {instantiateSal} from "./bank.wasm.mjs"; console.log((await instantiateSal(readFileSync("bank.wasm"))).transferDemo(1000n, 250n).toString());'
```

Keep `bank.wasm` and its generated `bank.wasm.mjs` loader together; the loader lazily emits UTF-8 `String` / `Bytes` marshaling and `Decimal` helpers only when the exported surface uses them. Pass JavaScript `BigInt` for 64-bit `Int` parameters. `--target wasm` supports `--entry <fn>`, `--proofs <facts> [--elide=certified|smt]`, and `--wasm-memory-pages <1..=1024>` (initial linear-memory pages; WASM optimizations are always enabled, so `--release` / `--size` are accepted as no-ops). Zero-alloc modules emit **0 bytes** of heap runtime; heap-using modules lazily emit the linear-memory CoW allocator, generational handle table, all 8 container families (`String`, `Bytes`, `List`, `Map`, `Set`, `Queue`, `Pool`, `Own`), `SAL-7` multi-word elements, and `Secret<T>` zero-scrub — running `stdlib::json`, `stdlib::text`, `stdlib::bytes`, `stdlib::utf8`, `stdlib::encoding`, and `stdlib::hash` natively in the browser with Cranelift JIT parity.

## 5. Web Bundle (`sal build --target web`)

Package a SAL application into a self-contained static web directory (`.wasm`, `.wasm.mjs` loader, and web bundle assets) ready to serve in the browser:

```bash
cargo run -p sal-cli -- build --target web [--entry <fn>] [--wasm-memory-pages <1..=1024>] [--proofs bank.facts [--elide=certified|smt]] examples/bank.sal -o dist-web
```

`--target web` shares the WASM 1.0 linear-memory runtime and supports `--entry <fn>`, `--proofs <facts> [--elide=certified|smt]`, `--wasm-memory-pages`, `--manifest`, and `--stdlib[=<dir>]`.

## 6–10. C11, Rust, Swift 6, Kotlin/JVM, and JavaScript

`sal emit <target>` writes source to stdout and supports `--entry <fn>` tree-shaking and `--proofs <facts> [--elide=certified|smt]` (C11 prints an elision report; Rust, Swift, Kotlin, and JS elide silently).

| Target | Emit with SAL | Compile or run |
| --- | --- | --- |
| C11 | `cargo run -p sal-cli -- emit c examples/bank.sal > bank.c` | `cc -std=c11 bank-main.c bank.c -o bank-c && ./bank-c` |
| Rust | `cargo run -p sal-cli -- emit rust examples/bank.sal > bank.rs` | `rustc --edition 2024 --crate-type lib bank.rs -o libbank.rlib` |
| Swift 6 | `cargo run -p sal-cli -- emit swift examples/bank.sal > Bank.swift` | `swiftc -swift-version 6 -typecheck Bank.swift` |
| Kotlin/JVM | `cargo run -p sal-cli -- emit kotlin examples/bank.sal > Bank.kt` | Save `fun main() { println(transferDemo(1000L, 250L)) }` as `Main.kt`; run `kotlinc Bank.kt Main.kt -include-runtime -d bank.jar && java -jar bank.jar` |
| JavaScript | `cargo run -p sal-cli -- emit js examples/bank.sal > bank.mjs` | `node --input-type=module -e 'import {transferDemo} from "./bank.mjs"; console.log(transferDemo(1000n, 250n).toString());'` |

- **C11 options:** Pass `--header` to emit a matching C11 header (`sal emit c --header`), `--abi=auto|native` to select the C ABI calling convention, and `--fault=abort` (default) or `--fault=flag` to choose between aborting on traps and propagating a fault flag.
- **Rust 2024:** Emitted crates use `#![forbid(unsafe_code)]` and compile cleanly under `rustc --edition 2024 -D warnings`.

## 11. WebGPU WGSL (`sal emit wgsl`)

Save a 32-bit compute function as `adjust.sal`:

```sal
function adjust() returns Int32
  effects none
do
  let level: Int32 = 40
  return level + 2
end
```

```bash
cargo run -p sal-cli -- check adjust.sal
cargo run -p sal-cli -- emit wgsl [--stage=library|compute|fragment|points] [--proofs adjust.facts [--elide=certified|smt]] adjust.sal > adjust.wgsl
cargo run --manifest-path tools/wgsl-runner/Cargo.toml -- adjust.wgsl --entry adjust --expect-i32 42
```

Select shader stage emission with `--stage=library|compute|fragment|points` and pass `--proofs <facts> [--elide=certified|smt]` to elide proved checks (WGSL prints an elision report). With a compatible GPU backend, [tools/wgsl-runner](../../tools/wgsl-runner/src/main.rs) wraps `adjust` in a compute shader and prints `RESULT=42 FAULT=0`. For WebGPU integration, supply your own compute entry and buffer bindings.

## 12. OpenGL / Vulkan GLSL (`sal emit glsl`)

Emit 32-bit GLSL shaders using the same shader stages as WGSL (`--stage=library|compute|fragment|points`) and `--entry <fn>` tree-shaking:

```bash
cargo run -p sal-cli -- emit glsl [--stage=library|compute|fragment|points] [--entry adjust] adjust.sal > adjust.glsl
```

GLSL enforces the same 32-bit GPU subset as WGSL and does not consume `--proofs`.

## 13. IEC 61131-3 Structured Text (`sal emit st`)

With MatIEC installed (`MATIEC_LIB` pointing to its library directory):

```bash
cargo run -p sal-cli -- check examples/plc_interlock.sal
cargo run -p sal-cli -- emit st [--proofs interlock.facts [--elide=certified|smt]] examples/plc_interlock.sal > interlock.st
mkdir -p plc-c && iec2c -I "$MATIEC_LIB" -T plc-c interlock.st
```

ST supports `--proofs <facts> [--elide=certified|smt]` (eliding silently). Import the emitted declarations into your PLC scan program and pass writable variables for `VAR_IN_OUT` parameters, including `SAL_FAULT` (`FALSE`) and `SAL_FAULT_CODE` (`0`) initialized before each top-level call. Nested calls propagate both; disregard return values whenever `SAL_FAULT` is set. [Fault propagation tests](../../crates/sal-emit/tests/st_faults.rs)

## 14. Lean 4.36 (`sal emit lean`)

Extract a module's pure `FIR` fragment into a self-contained Lean 4.36 file with the proved `SalRt` prelude and kernel-checked theorems (does not consume `--proofs`):

```bash
cargo run -p sal-cli -- emit lean --prove examples/bank.sal -o bank.lean
```

Flags: `--prove` / `--prove=kernel` (standard axioms only), `--prove=native` (permits `native_decide` / `bv_decide` axioms), `--allow-unproved` (demotes only rejected theorems to `def .._obligation : Prop` without `sorry`), `--entry <fn>`, and `-o out.lean`. See [Prove and test SAL](PROVING_AND_TESTING.md) for FIR 3.1–3.3 coverage, toolchain, and companion-proof details.

## 15. Quint (`sal emit quint`)

Extract a module's pure `FIR` fragment into a Quint specification for bounded model checking and ITF counterexample replay (does not consume `--proofs`):

```bash
cargo run -p sal-cli -- emit quint [--module <name>] [--int-domain=<lo>..=<hi>] [--entry <fn>]... [-o bank.qnt] examples/bank.sal
```

Use `--module <name>` to name the emitted Quint module, `--int-domain=<lo>..=<hi>` to bound integer domains for finite exploration, `--entry <fn>` to tree-shake, and `-o out.qnt` to write to disk. See [Prove and test SAL](PROVING_AND_TESTING.md) for `quint run`/`verify` and `sal test --replay`.

## Target capability & fail-closed gate matrix

Every backend enforces its subset fail-closed: unsupported constructs are rejected at check/emit time rather than silently miscompiled.

| Target | 64-bit scalars | 128-bit ints | `Decimal` | `String` / `Bytes` | Choices & `match` | Recursion & effects | `Slice<T>` | Heap runtime (`Own`, containers) | `extern` |
| --- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Native (JIT / AOT / LLVM) | Yes | Yes | Yes | Yes / Yes | Full | Yes / Yes | All `T` | Yes (`libsal_rt.a`) | Yes |
| WASM 1.0 / Web | Yes | Yes | Yes (JS host) | Yes / Yes | Full | Yes / Yes | All `T` | Yes (lazy linear-memory heap) | Yes |
| C11 | Yes | Yes | Yes | Yes / No | Full | Yes / Yes | Scalar `T` (bodies) | No | Yes |
| Rust 2024 | Yes | Yes | Yes | Yes / Yes | Full | Yes / Yes | All `T` | No | No (`forbid(unsafe)`) |
| Swift 6 | Yes | No | Yes | Yes / Yes | Full | Yes / Yes | All `T` | No | Yes |
| Kotlin/JVM | Yes | No | Yes | Yes / Yes | Full | Yes / Yes | All `T` | No | Yes |
| JavaScript | Yes (`BigInt`) | No | Yes | Yes / No | Full | Yes / Yes | All `T` | No | Yes |
| WGSL | No (32-bit only) | No | No | No / No | No | No / No | No | No | No |
| GLSL | No (32-bit only) | No | No | No / No | No | No / No | No | No | No |
| Structured Text (ST) | Yes | No | No | No / No | Tag-only | No / Yes | No | No | No |
| Lean 4.36 (`FIR`) | Yes | Yes | Yes (FIR 3.1) | Yes / Yes (FIR 3.2) | Pure FIR | Pure FIR (FIR 3.3) | Pure FIR | Partial (`List<T>`, `Own<T>` recursive ADTs) | No |
| Quint (`FIR`) | Yes (bounded) | Yes (bounded) | Yes (FIR 3.1) | Yes / Yes (FIR 3.2) | Pure FIR | Pure FIR | Pure FIR | Partial (`List<T>`) | No |

Additional fail-closed rules enforced by `sal-core` / `sal-emit`:
- **Source emitters** (`c`, `rust`, `swift`, `kotlin`, `js`, `wgsl`, `glsl`, `st`) do not link the SAL heap runtime and reject `Own<T>`, `List`, `Map`, `Set`, `Queue`, `Pool`, `StrSlice`, `Id<T>`, and interfaces. `Secret<T>` is fully supported on Native and WASM/Web (stack + `Own`/`String`/`Bytes` zero-scrub), supported for stack values only on C11, and rejected on the remaining source emitters.
- **WGSL & GLSL** also reject 8/16-bit scalars (`Int8`, `Int16`, `UInt8`, `UInt16`), zero-length fixed arrays, and structural `hash`; **WGSL** additionally rejects `gpuSample*` outside supported shader forms.
- **C11** rejects returning fixed `Array<T, N>` by value, rejects aggregate `Slice<T>` in emitted C bodies, and rejects `StrSlice` in `--header` mode.
- **Structured Text (ST)** rejects structural `hash` and hosted effects.
- **Lean 4.36 (`FIR` 3.2/3.3)** extracts `List<T>` and recursive `Own<T>` ADTs via `inductive` / `mutual` definitions with `termination_by structural` and `induction` proofs.
- **`edit` parameters:** Kotlin allows records and fixed arrays (rejects scalars, choices, and `Slice`); JavaScript allows records, choices, fixed arrays, and `Slice` (rejects scalars).

[Prove and test SAL](PROVING_AND_TESTING.md) · [First program](../tutorials/FIRST_PROGRAM.md) · [Syntax cheat sheet](../reference/CHEATSHEET.md)
