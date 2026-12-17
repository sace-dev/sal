<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Build SAL for a target

SAL ships 12 compilation and emission paths from one checked module. From the repository root with Rust 1.96 or later, check the ledger fixture first:

```bash
cargo run -p sal-cli -- check examples/bank.sal
```

Expect `6 symbol(s) verified`. Every CLI command that accepts `<path>...` (`check`, `test`, `build`, `emit`, `prove`) takes one or more `.sal` files or directories (expanding immediate `.sal` children without following symlinks) and merges them into one checked module with file-local diagnostics.

To tree-shake a build or emission down to the transitive closure of specific entry points, pass `--entry <fn>` (repeatable, or `--entry=<fn>`). Supported by `sal build` (native Cranelift, LLVM, and WASM), `sal emit <target>`, `sal emit llvm`, `sal emit lean`, and `sal prove`. Every command except `fmt` also accepts `--manifest <path>` (auto-discovered in input directories) and `--diag-format=text|json`.

## 1. Cranelift JIT (`sal run`, `sal bench`)

```bash
cargo run -p sal-cli -- run examples/bank.sal transferDemo 1000 250
cargo run -p sal-cli -- bench examples/bank.sal transferDemo 1000 250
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
cargo run -p sal-cli -- build --target native examples/bank.sal -o bank.o
cc bank-main.c bank.o -o bank-native && ./bank-native
```

`--target native` is the default and prints the C-ABI export list (`transferDemo`, `applyTransfer`, `fibonacci`). Whenever a module references runtime helpers (such as `Decimal`, `String`, `Bytes`, or containers), `sal build` automatically stages `libsal_rt.a` next to the `.o` file and prints the archive path and link flags.

## 3. LLVM Optimized Native (`sal build --release`, `sal emit llvm`)

`--release` lowers through `SAL-MIR` to LLVM IR and compiles at `-O3`; `--size` compiles at `-Oz -ffunction-sections -fdata-sections`. `sal` locates `clang` via `$SAL_CLANG`, `clang` / `clang-NN` on `PATH`, or toolchains bundled with Lean/Swift.

```bash
cargo run -p sal-cli -- build --release --entry transferDemo examples/bank.sal -o bank.o
cc bank-main.c bank.o -o bank-release && ./bank-release
```

Add `--proofs <facts>` (from `sal prove --emit-facts`) to elide certified runtime checks, or `--elide=smt` to include two-solver SMT facts. Inspect the exact LLVM IR with:

```bash
cargo run -p sal-cli -- emit llvm [--size] [--proofs bank.facts [--elide=smt]] [--entry transferDemo] examples/bank.sal
```

## 4. WebAssembly 1.0 (`sal build --target wasm`)

```bash
cargo run -p sal-cli -- build --target wasm examples/bank.sal -o bank.wasm
node --input-type=module -e 'import {readFileSync} from "node:fs"; import {instantiateSal} from "./bank.wasm.mjs"; console.log((await instantiateSal(readFileSync("bank.wasm"))).transferDemo(1000n, 250n).toString());'
```

Keep `bank.wasm` and its generated `bank.wasm.mjs` loader together; the loader lazily emits UTF-8 `String` / `Bytes` marshaling and `Decimal` helpers only when the exported surface uses them. Pass JavaScript `BigInt` for 64-bit `Int` parameters. `--target wasm` supports `--entry <fn>` tree-shaking and `--wasm-memory-pages <1..=1024>` (initial linear-memory pages; WASM optimizations are always enabled, so `--release` / `--size` are accepted as no-ops). Zero-alloc modules emit **0 bytes** of heap runtime; heap-using modules lazily emit the linear-memory CoW allocator, generational handle table, all 8 container families (`String`, `Bytes`, `List`, `Map`, `Set`, `Queue`, `Pool`, `Own`), `SAL-7` multi-word elements, and `Secret<T>` zero-scrub — running `stdlib::json`, `stdlib::text`, `stdlib::bytes`, `stdlib::utf8`, `stdlib::encoding`, and `stdlib::hash` natively in the browser with Cranelift JIT parity.

## 5–9. C11, Rust, Swift 6, Kotlin/JVM, and JavaScript

`sal emit <target>` writes source to stdout and supports `--entry <fn>` tree-shaking.

| Target | Emit with SAL | Compile or run |
| --- | --- | --- |
| C11 | `cargo run -p sal-cli -- emit c examples/bank.sal > bank.c` | `cc -std=c11 bank-main.c bank.c -o bank-c && ./bank-c` |
| Rust | `cargo run -p sal-cli -- emit rust examples/bank.sal > bank.rs` | `rustc --edition 2024 --crate-type lib bank.rs -o libbank.rlib` |
| Swift 6 | `cargo run -p sal-cli -- emit swift examples/bank.sal > Bank.swift` | `swiftc -swift-version 6 -typecheck Bank.swift` |
| Kotlin/JVM | `cargo run -p sal-cli -- emit kotlin examples/bank.sal > Bank.kt` | Save `fun main() { println(transferDemo(1000L, 250L)) }` as `Main.kt`; run `kotlinc Bank.kt Main.kt -include-runtime -d bank.jar && java -jar bank.jar` |
| JavaScript | `cargo run -p sal-cli -- emit js examples/bank.sal > bank.mjs` | `node --input-type=module -e 'import {transferDemo} from "./bank.mjs"; console.log(transferDemo(1000n, 250n).toString());'` |

- **C11 options:** Pass `--header` to emit a matching C11 header (`sal emit c --header`), and `--fault=abort` (default) or `--fault=flag` to choose between aborting on traps and propagating a fault flag.
- **Rust 2024:** Emitted crates use `#![forbid(unsafe_code)]` and compile cleanly under `rustc --edition 2024 -D warnings`.

## 10. WebGPU WGSL (`sal emit wgsl`)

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
cargo run -p sal-cli -- emit wgsl adjust.sal > adjust.wgsl
cargo run --manifest-path tools/wgsl-runner/Cargo.toml -- adjust.wgsl --entry adjust --expect-i32 42
```

With a compatible GPU backend, [tools/wgsl-runner](../../tools/wgsl-runner/src/main.rs) wraps `adjust` in a compute shader and prints `RESULT=42 FAULT=0`. For WebGPU integration, supply your own compute entry and buffer bindings.

## 11. IEC 61131-3 Structured Text (`sal emit st`)

With MatIEC installed (`MATIEC_LIB` pointing to its library directory):

```bash
cargo run -p sal-cli -- check examples/plc_interlock.sal
cargo run -p sal-cli -- emit st examples/plc_interlock.sal > interlock.st
mkdir -p plc-c && iec2c -I "$MATIEC_LIB" -T plc-c interlock.st
```

Import the emitted declarations into your PLC scan program and pass writable variables for `VAR_IN_OUT` parameters, including `SAL_FAULT` (`FALSE`) and `SAL_FAULT_CODE` (`0`) initialized before each top-level call. Nested calls propagate both; disregard return values whenever `SAL_FAULT` is set. [Fault propagation tests](../../crates/sal-emit/tests/st_faults.rs)

## 12. Lean 4.36 (`sal emit lean`)

Extract a module's pure `FIR` fragment into a self-contained Lean 4.36 file with the proved `SalRt` prelude and kernel-checked theorems:

```bash
cargo run -p sal-cli -- emit lean --prove examples/bank.sal -o bank.lean
```

Flags: `--prove` / `--prove=kernel` (standard axioms only), `--prove=native` (permits `native_decide` / `bv_decide` axioms), `--allow-unproved` (emits `def .._obligation : Prop` without `sorry`), `--entry <fn>`, and `-o out.lean`. See [Prove and test SAL](PROVING_AND_TESTING.md) for toolchain and companion-proof details.

## Target capability & fail-closed gate matrix

Every backend enforces its subset fail-closed: unsupported constructs are rejected at check/emit time rather than silently miscompiled.

| Target | 64-bit scalars | 128-bit ints | `Decimal` | `String` / `Bytes` | Choices & `match` | Recursion & effects | `Slice<T>` | Heap runtime (`Own`, containers) | `extern` |
| --- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Native (JIT / AOT / LLVM) | Yes | Yes | Yes | Yes / Yes | Full | Yes / Yes | All `T` | Yes (`libsal_rt.a`) | Yes |
| WASM 1.0 | Yes | Yes | Yes (JS host) | Yes / Yes | Full | Yes / Yes | All `T` | Yes (lazy linear-memory heap) | Yes |
| C11 | Yes | Yes | Yes | Yes / No | Full | Yes / Yes | Scalar `T` (bodies) | No | Yes |
| Rust 2024 | Yes | Yes | Yes | Yes / Yes | Full | Yes / Yes | All `T` | No | No (`forbid(unsafe)`) |
| Swift 6 | Yes | No | Yes | Yes / Yes | Full | Yes / Yes | All `T` | No | Yes |
| Kotlin/JVM | Yes | No | Yes | Yes / Yes | Full | Yes / Yes | All `T` | No | Yes |
| JavaScript | Yes (`BigInt`) | No | Yes | Yes / No | Full | Yes / Yes | All `T` | No | Yes |
| WGSL | No (32-bit only) | No | No | No / No | No | No / No | No | No | No |
| Structured Text (ST) | Yes | No | No | No / No | Tag-only | No / Yes | No | No | No |
| Lean 4.36 (`FIR`) | Yes | Yes | No | No / No | Pure FIR | Pure FIR | Pure FIR | No | No |

Additional fail-closed rules enforced by `sal-core` / `sal-emit`:
- **Source emitters** (`c`, `rust`, `swift`, `kotlin`, `js`, `wgsl`, `st`) do not link the SAL heap runtime and reject `Own<T>`, `List`, `Map`, `Set`, `Queue`, `Pool`, `StrSlice`, `Id<T>`, and interfaces. `Secret<T>` is fully supported on Native and WASM (stack + `Own`/`String`/`Bytes` zero-scrub), supported for stack values only on C11, and rejected on the remaining source emitters.
- **WGSL** also rejects 8/16-bit scalars (`Int8`, `Int16`, `UInt8`, `UInt16`), zero-length fixed arrays, and structural `hash`.
- **C11** rejects returning fixed `Array<T, N>` by value and rejects aggregate `Slice<T>` in emitted C bodies.
- **`edit` parameters:** Kotlin rejects non-record `edit` parameters; JavaScript rejects scalar `edit` parameters (allowing records and choices).

[Prove and test SAL](PROVING_AND_TESTING.md) · [First program](../tutorials/FIRST_PROGRAM.md) · [Syntax cheat sheet](../reference/CHEATSHEET.md)
