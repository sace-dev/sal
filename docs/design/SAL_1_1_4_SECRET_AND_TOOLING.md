# SAL 1.1.4: `Secret<T>` Zeroization and Tooling Contracts (Wave 0 lock)

Status: **locked for Wave 1**. Shared code: `crates/sal-mir/src/mir/secret_scrub.rs` (+ `secret_scrub/planner.rs`,
`secret_scrub/tests.rs`). A Wave 1 agent that needs a contract change asks the coordinator first and doesn't
fork it. Global rules still apply: stable Rust, `unsafe_code = "forbid"`, Clippy `-D warnings`, no
`unwrap`/`expect`/`panic`/`HashMap`/`HashSet` in `src/`, files ≤ 450 lines, symbols ≤ 120 lines, zero orphans,
and every cargo/clang/Lean run goes through `sgp test`.

Implementation status (shipped in 1.1.4; WASM `Secret<T>` zero-scrub shipped in Phase 2 Stage 1, `SecretSupport::Full`): volatile `Secret<T>` scrubs (`llvm/secret_scrub.rs`, `wasm/heap_*.rs`), `sal fmt`
(control and invisible characters in strings are kept verbatim; symlinked inputs are refused), `-g` DWARF v5 with
located traps (bounds traps report `index out of bounds`; direct-ownership functions, `--proofs` builds and lifted
closures keep statement lines), typed `extern` calls behind `effects [ffi]`, and the `ci_budgets.rs` gates.

## Proposed Wave 1 split

| Agent | Owns | Contract |
|---|---|---|
| C-A `secret-mir-llvm` | `MirType::Secret`, Drop placement, verify, LLVM backend, DSE gate | §1.1–§1.5, §1.8 |
| C-B `secret-clif-c11-rt` | Cranelift JIT/AOT, C11 emitter, runtime `sal_rt_secret_*`, WASM fail-closed | §1.4, §1.6–§1.8 |
| D1 `sal-fmt` | `sal fmt` CLI, comment trivia | §2 |
| D2 `debug-g` | `-g` flag, DWARF metadata, located trap messages | §3 |
| D3 `ffi-c-abi` | `extern` C ABI types, `ffi` effect rule, header parity | §4 |
| D4 `ci-budgets` | size and speed gate tests | §5 |

C-A lands §1.1 first, in one small slice. C-B rebases on it.

---

## 1. Track C: `Secret<T>` volatile zeroization

### 1.1 MIR representation (C-A, first slice)

*Shipped design:* Rather than adding a `MirType::Secret` variant, lowering keeps `MirType`
layout-transparent and records secret qualifications out-of-band in `ScrubTable` / `SecretQual`:

* **Layout-transparent.** `size_of`, `align_of`, `mem_repr`, `scalar_repr`, `word_count`, `same_layout` and
  `layout.rs` operate directly on the underlying `MirType`, while `ScrubTable` tracks which locals,
  record fields, choice variants, and boxes carry `SecretQual`.
* Closure taint and the `assertEq` and sink rules stay in the checker.
* `secret_scrub` queries `ScrubTable` / `SecretQual` and calls `mir.size_of` / `mir.align_of` directly.
* Emitters that reject `Secret` (`sal-emit::mir_common::lower_for_emit`) keep rejecting it.
### 1.2 The plan API (locked, `sal_mir::mir::secret_scrub`)

| Item | Meaning |
|---|---|
| `type_holds_secret(mir, ty)` | A `Secret` is reachable through `Record`, `Choice`, `Array`, `Own`, `Slice` or container args (via `ScrubTable` / `SecretQual`). |
| `scrub_plan(mir, ty) -> Option<ScrubTarget>` | What to zero before the storage of a `ty` value dies. `None` means the value owns no secret storage. |
| `secret_scrub_gap(mir, ty) -> Option<String>` | A secret the runtime can't scrub: `List`/`Map`/… contents, `Decimal`, opaque `Handle`, or a recursive `Own` payload. **The backend rejects the function**, with the message in a `MirError::Verify`. |
| `drop_scrub(...) -> ScrubOpPlan` | Computes the concrete `ScrubOpPlan` for a dropped binding from `ScrubTable` / `SecretQual` (`take` params, `let`, `for`, `match`; `read`/`edit` params are borrowed, so their owner scrubs them). |

`ScrubTarget` semantics, mirroring `CryptoSecret.lean`'s `drop`, which zeroes every covered byte and then releases:

* `StackBytes { bytes, align }`: volatile-zero `bytes` bytes at the value's address.
* `HandleBuffer { kind: String | Bytes }`: call `sal_rt_secret_scrub_str(h)` / `sal_rt_secret_scrub_bytes(h)`,
  then volatile-zero the 8-byte handle slot.
* `OwnBox { payload }`: if the handle is `0`, skip. Otherwise apply `payload` (offsets relative to the box payload:
  handle words are read with `sal_rt_own_get_word(h, off / 8)`), call `sal_rt_own_scrub(h)` (under Wave 3A CoW
  `Own<T>`, marks the box secret and defers zeroing until `rc == 0`), and then do the existing `Own` drop.
* `AggregateFields(fields)`: flat and ordered. Handle and box fields come first, by offset, then coalesced byte ranges.
  A field runs only if every `TagGuard { tag_offset, tag_bytes, tag }` matches the value's current tag bytes.
  Guards appear only on handle and box fields. Byte ranges of a dead value are always zeroed.
  Handles come first because the byte ranges may zero the very tags and handles the guards read.
### 1.3 Placement: every exit path (C-A)

`mir/scope.rs` already emits `MirStmt::Drop(place)` for `needs_drop` locals on scope exit, overwrite,
`break`/`continue` out of the loop body, and every `return`. That includes lowered `try` early returns and
`defer` unwinds, which are `Return` and scope exits in MIR. C-A widens the predicate in `scope.rs::owning`
and in `verify.rs::verify_stmt` (`Drop` check) to `needs_drop(ty) || scrub_plan(mir, ty).is_some()`.

Two rules for the new `Drop`s. **Ordering:** a backend evaluates the `return` value into its result slot *before*
the exit `Drop`s run, as it already does for `Own`. **Verification:** `verify_mir` checks that every
`fn_secret_locals` name has a `Drop` on each exit path where it is in scope, and rejects any local with a
`secret_scrub_gap`.

Moved-out values are safe to scrub. Inline bytes were copied, so zeroing the source is harmless. `Own` sources
are zeroed by MIR moves, and the handle-0 skip covers them. String/Bytes handles may alias, so the runtime
defers zeroing to the last owner (§1.7).

Out of scope, and documented in the user guide: register and spill residue, traps (`abort()`, so the process dies),
static literal bytes (`secret("..")` text in `.rodata`), and OS core dumps.

### 1.4 Backend `Drop` of a secret place

`emit_drop(place)` in `jit/lower.rs` and `llvm/func.rs`, and the C11 `stmt` function, runs
`scrub_plan(mir, &place.ty)` against the place's address *before* the existing `Own` release and zeroing.
`needs_drop == false` places with a plan only scrub.

A secret scalar local must live in addressable stack memory (an `alloca` or stack slot) for the whole of its
scope, so that there is storage to scrub. Holding it only as an SSA value isn't allowed.

### 1.5 LLVM (`sal-native/src/llvm`, C-A)

For each `StackBytes` at `%slot`:

```llvm
call void @llvm.memset.p0.i64(ptr align A %slot, i8 0, i64 N, i1 true)   ; isvolatile = true
call void asm sideeffect "", "r,~{memory}"(ptr %slot)                     ; escape + clobber barrier
```

* The barrier escapes `%slot`, so SROA and mem2reg never promote it, and `-O3` / `-Oz` DSE never deletes the memset.
* Declare `@llvm.memset.p0.i64` once per module.
* Exclude secret types from `func.rs::dead_zero_store`. That pass must never drop a store into a slot whose
  type holds a secret.
* Handle buffers lower to `call void @sal_rt_secret_scrub_str(i64 %h)` (and `_bytes`, `sal_rt_own_scrub`), all
  declared `nounwind`, followed by the volatile zero of the handle slot.
* `small_ret` must not return secret aggregates as SSA lanes: add `type_holds_secret` to its exclusion list.

### 1.6 Cranelift JIT/AOT and C11 (C-B)

* **Cranelift.** At each secret `Drop`, emit `iconst 0` stores into the stack slot with
  `MemFlags::new().with_notrap()`: 8-byte words, then a 4/2/1-byte tail. Unroll the stores up to 64 bytes; above
  that, emit a counted loop. Cranelift has no dead-store elimination across these stores, and the slot address is
  stable.
  * Add no Rust zeroing helper that takes a raw pointer, because it would need `unsafe`.
  * The DSE gate (§1.8) covers both AOT objects (`objdump`) and the JIT (runtime observation).
* **C11.** Emit this helper once per translation unit that uses `Secret`:

  ```c
  static void sal_volatile_zero(volatile unsigned char *p, size_t n) {
      while (n--) { *p++ = 0; }
  }
  ```

  Call it as `sal_volatile_zero((volatile unsigned char *)&local, sizeof local)` (or `+ off` / `N` per field)
  at every `Drop`. `c_fn.rs::stmt` stops rejecting `Drop` for places that are secret-only. `Own` stays
  unsupported, so a secret `Own` is still rejected. Handle buffers in C11 are rejected as a gap until C has a
  runtime.
* **WASM** (`sal-native/src/wasm/lower_ctrl.rs`). *(Superseded — shipped:)* In 1.1.4, WASM emitted
  `memory.fill(slot, 0, N)` for `StackBytes` and failed closed (`heap_fail("Secret")`) on heap plans;
  Phase 2 + Wave 3A subsequently shipped WASM linear-memory heap and `Secret<Own<T>>` zero-scrub parity.
### 1.7 Runtime (`sal-native/src/runtime`, C-B)

* `sal_rt_secret_scrub_str(h: i64)`, `sal_rt_secret_scrub_bytes(h: i64)` and `sal_rt_own_scrub(h: i64)` set a
  **sticky secret bit** on the buffer.
* If this owner is the last reference, the buffer is zeroed now. Otherwise — including CoW-shared `Own<T>`
  boxes in Wave 3A (`sal_rt_own_scrub`) — zeroing is deferred until the final `rc == 0` release.
  Arena and frame reclamation zeroes every buffer that has the bit set before reuse (`secret_scrubbed_on_reclaim`).
* Zeroing is `buf.fill(0)` followed by `core::hint::black_box(&mut buf[..])`. The buffer stays in the handle
  table until its normal drop, so the stores stay observable. No `unsafe`.
* Invalid or zero handles are a no-op that returns nothing. Live-allocation counts are unchanged.
### 1.8 Verification gates (Wave 1 exit)

1. `cargo test -p sal-mir` passes, including the `secret_scrub` unit tests rewritten for `MirType::Secret`.
2. **DSE gate** (`crates/sal-native/tests/secret_scrub_dse.rs`). Use a program covering `Secret<UInt64>`,
   `Secret<Array<UInt8, 32>>`, `record Cred { key: Secret<UInt64>, tag: Int }`, `Secret<String>`, `try` early
   return, `break`, `continue` and a nested scope. For each case:
   * Compile at `-O3` and `-Oz` with `clang -S`.
   * Assert that every function still contains the volatile memset (or its lowered `rep stosb` / `movq $0`
     stores) and the barrier, one per exit path.
   * The IR (`sal emit llvm`) must contain `i1 true` memsets equal in number to the `Drop`s of secret places.
3. **Runtime observation.** A C driver calls an exported function that returns after storing
   `0x5EC12E75EC12E7` into a secret local, then reads the dead stack region through a `volatile` pointer probe
   that the test harness supplies. The run is `-O0`/`-O3`/`-Oz`, both x86-64 and AArch64 (cross-compile only;
   inspect the asm). Expect zero. JIT equivalent: `sal_rt_secret_scrub_*` live-bit tests in `runtime_rt`.
4. Parity: identical results across JIT, AOT, LLVM and C11 for all `secret_*` fixtures. Every target without
   scrub support rejects them.

---

## 2. Track D1: `sal fmt`

```
sal fmt [--check] [--stdout] <path>...
```

**Modes.** Default: rewrite each file in place, only if its bytes change. `--check`: write nothing, print
`would reformat <path>` for each file that differs. `--stdout`: print formatted text in argument order, no
headers, write nothing. `--check --stdout` is a usage error.

**Exit codes.** `0`: everything is formatted, or was rewritten. `1`: a file differs under `--check`. `2`: a
parse, I/O or usage error, or the comment-safety refusal below. Errors are reported as `path:line:col: message`.

**Formatting rules**

* Output is exactly `sal_core::parser::pretty_print_module(parse(src))`: canonical two-space indentation, one
  blank line between items, `\n` line endings, a final newline, and no trailing whitespace.
* Formatting is byte-deterministic and idempotent: `fmt(fmt(x)) == fmt(x)`.
* Before writing, `fmt` re-parses its own output. If the AST differs from the input AST (compared with spans
  ignored), it refuses with exit code `2` and writes nothing.

**Comments**

* `--` comments are preserved via lexer comment trivia: `scan_tokens` records `(Span, text)` for each `--`
  comment, and the printer re-emits full-line comments before the item or statement that follows them and
  trailing comments at the end of the printed line of the statement on the same source line. *(Superseded:
  the interim "Until trivia ships, `sal fmt` exits `2` with `comments would be lost`" guard is no longer
  needed now that comment trivia has shipped.)*
* Tests (`crates/sal-cli/tests/fmt_cli.rs`): idempotence over every `.sal` fixture, AST round-trip, `--check`
  exit codes, comment preservation, and CRLF input normalized to LF.
## 3. Track D2: `-g` debug info and located traps

**Flags.** `sal build -g ...` and `sal emit llvm -g ...` apply to the LLVM path (`--release` / `--size`). On the
Cranelift AOT, JIT and WASM paths, `-g` only enables located trap messages. Without `-g`, output is
byte-identical to today's.

**Spans**

* `Span` is `{line, col}` with no file name.
* The CLI loader records the source path of each item. D2 adds a side table to `sal-mir`:
  `MirDebugMap { fn_spans: BTreeMap<String, (String /*file*/, Span)>, stmt_spans: BTreeMap<(String, u32), Span> }`.
  * The `u32` is the statement's pre-order index, numbered the same way as `sites.rs` (so it stays deterministic).
  * The map is built by a new `lower_module_to_mir_debug`.
  * `MirFunction`, `MirStmt` and the existing struct literals stay unchanged.

**LLVM metadata**

* One `!DICompileUnit(language: DW_LANG_C11, file: !DIFile(...), producer: "sal 1.1.4", isOptimized: true,
  runtimeVersion: 0, emissionKind: FullDebug)`.
* One `!DISubprogram(name, linkageName: <mangled symbol>, file, line, scopeLine, type: !DISubroutineType(types: !{}),
  spFlags: DISPFlagDefinition | DISPFlagOptimized, unit)` per defined function, attached as `define ... !dbg !N`.
* `!DILocation(line, column, scope)` on every call and trap branch, plus the first instruction of each statement.
* Module flags: `!{i32 7, !"Dwarf Version", i32 5}` and `!{i32 2, !"Debug Info Version", i32 3}`. clang receives `-g`.
* Locals carry no `DILocalVariable` in 1.1.4.

**Trap messages**

* With `-g`, each trap site passes a site index to `@.sal.trap(i32 code, i32 site)`. The runtime prints
  `fn@file:line:col: <fault>` to stderr before `abort()`.
* `<fault>` is one of `overflow`, `division by zero`, `invalid cast`, `contract violated`, `index out of bounds`
  or `assertion failed`, matching the `TRAP_*` codes.
* The site table is a private constant array.
* Gate test (`debug_g_cli.rs`):
  * `llvm-dwarfdump --debug-line` lists the source file and lines.
  * A trapping program prints the exact located message.
  * A `-g` binary differs from a non-`-g` one only in debug sections and in the trap stub. Compare `.text` sizes
    from `llvm-size`; the stub may add at most 64 bytes.

## 4. Track D3: typed `extern` C ABI with `effects [ffi]`

**Syntax** is unchanged: `extern function name(params) returns T effects [ffi, ...]`.

**Rule FFI-1 (checker, declaration site).** An extern whose name doesn't start with `sal_rt_` must list `ffi`
in its effects. The diagnostic is `extern function `name` must declare effects [ffi]`.

**Rule FFI-2.** Calling such an extern needs `ffi` in the caller's effect budget. Ordinary effect subsumption
already enforces this, and the Lean effect lattice is unchanged. Secret sinks (`ffi`) stay rejected by the
existing taint rules.

**Supported C-ABI types.** Anything else is rejected with `type T is not C-ABI safe in extern`.

| SAL | C parameter / return |
|---|---|
| `Int8..Int64`, `UInt8..UInt64` | `int8_t..int64_t`, `uint8_t..uint64_t` |
| `Int128`/`UInt128` | rejected (no portable C11 type) |
| `Float32`/`Float64` | `float`/`double` |
| `Bool` | `int64_t` (0/1, canonicalized both ways, as today) |
| `Unit` (return) | `void` |
| plain `record` (scalar/record/array fields only) | `const struct R *` (`read`), `struct R *` (`edit`), trailing `struct R *sret` (return) |
| `Slice<T>` / `StrSlice` | `(const T *ptr, int64_t len)` expanded into two parameters, `read` only |
| `Option<T>`, `Result<T, E>` (return) | `int32_t` status (`0` = `Some`/`Ok`, nonzero = `None`/`Err` code) + trailing `T *out` |
| `String`, `Bytes`, `Decimal`, `Own`, containers, choices with payload, `Secret<T>` | rejected |

**Header parity.** `sal emit c --header` prints the exact prototype that the native object links against for
each extern and each exported function. Gate test `ffi_c_abi.rs`, for each row: compile the header with
`cc -std=c11 -Wall -Werror`, link a C implementation of every extern against `sal build --release`, and
compare the results with the JIT.

**Migration.** There are 108 `extern function` hits today; D3 adds `ffi` to every fixture that isn't `sal_rt_`.
The Lean effect oracle (`lean_checker_oracle::effect_case`) switches its callee to a bodied `function`, so its
effect sets stay exact.

## 5. Track D4: CI size and speed budgets

New test target `crates/sal-cli/tests/ci_budgets.rs`. It joins the `sal_cli` suite in `sace.toml`. Each test
prints its measurement before asserting, and the run must finish in under 60 s.

| Gate | Fixture | Measurement | Budget |
|---|---|---|---|
| `wasm_kernel_under_2kb` | `crates/sal-cli/tests/fixtures/budget/kernel.sal`: checked integer and array kernel, 1 export, no heap | `.wasm` file bytes from `sal build --target wasm` | `< 2048` |
| `mcu_text_under_1_5kb` | same kernel, `--entry kernel` | `.text` bytes (`llvm-size -A`, or the ELF section header parsed in-test) of `sal build --release --size` (`-Oz`, `-ffunction-sections`) for `x86_64` and, when the bundled clang supports it, `--target=thumbv7em-none-eabi` and `riscv32-unknown-elf` objects | `< 1536` per target, unsupported targets skip with a printed reason |
| `release_compile_10k_symbols` | generated module: 10,000 small functions (5 shapes, deterministic) | wall time of `check + lower_module_to_mir + emit_ir` (no clang), median of 3 | `< 10 s` on the sandbox host |

* Budgets are constants at the top of the file. Raising one needs a recorded justification in the commit.
* D4 records the measured baseline in each test's doc comment. If a baseline is above 75% of its budget, D4
  reports it to the coordinator before landing.
* Each test also asserts a floor (`> 0` bytes, and `> 1 s` total time for 10k symbols), so a broken build can't
  pass a budget by producing nothing.
* `-g` (§3) is off for all budgets.
* Secret scrubbing (§1) adds no bytes to the kernels, since they use no `Secret`.
