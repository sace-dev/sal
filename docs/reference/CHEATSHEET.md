<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL cheat sheet

Quick lookup for SAL syntax, types, intrinsics, contracts, and CLI commands. See [SPEC.md](SPEC.md) for normative semantics and [SYMBOL_STORE_CONTRACT.md](SYMBOL_STORE_CONTRACT.md) for symbol identity.

## Declarations and visibility

| Construct | Syntax |
| --- | --- |
| Unit / Record | `unit Cents: Int` · `record Pair<a, b> ... end` · `must record Token ... end` |
| Choice / Interface | `choice Status<a> Ok(val: a) Err(code: Int) end` · `interface Reader ... end` |
| Function | `function f<a>(mode x: a) returns Int effects [alloc] [do] ... end` (`do` optional) |
| Extern function | `extern function write(text: StrSlice) returns Unit effects [io, ffi]` |
| Test / Law | `test "adds" [effects ...] [do] ... end` · `law comm(a: Int, b: Int) ... end` |
| Namespace / Visibility | `namespace bank.core ... end` (refer via `bank::core::Name`) · `public` (default) / `private` |
| Comments / Naming | `--` line comment · `PascalCase` types/units/variants · `camelCase` values/functions/fields |

| Parameter mode / Effect | Meaning and call-site form |
| --- | --- |
| `read` (default) | Immutable access; pass `value`. |
| `edit` | Exclusive mutable access to a writable place; pass `edit place`. |
| `take` | Transfers ownership of a whole variable; pass `take varName`. |
| `effects none` (default) | Pure function (clause may be omitted). |
| `effects [...]` | Declared effect budget from `alloc`, `io`, `log`, `net`, `hw`, `ffi`. |

```sal
namespace bank
  record Account
    balance: Int
  end

  private function fee() returns Int
    return 2
  end

  function withdraw(edit account: Account, amount: Int) returns Int
    var total = amount + fee()
    account.balance = account.balance - total
    return if account.balance < 0
      0
    else
      account.balance
    end
  end
end

test "withdraw charges a fee"
  var account = bank::Account(balance: 10)
  assertEq(bank::withdraw(edit account, 3), 5)
end
```

## Types

| Category | Types and notes |
| --- | --- |
| Signed integers | `Int8`, `Int16`, `Int32`, `Int64` (`Int`), `Int128` (`Int128::MIN`, `Int128::MAX`) |
| Unsigned integers | `UInt8`, `UInt16`, `UInt32`, `UInt64`, `UInt128` (`UInt128::MIN`, `UInt128::MAX`) |
| Floating / Decimal | `Float32`, `Float64` (`Float`), `Decimal` (exact base-10: ≤ 34 digits, scale ≤ 28) |
| Core scalars / text | `Bool` (`true`/`false`), `Unit`, `String` (UTF-8), `Bytes`, `unit Name: NumericType` |
| Fixed arrays | `Array<T, N>` (`N > 0`); literals `[1, 2, 3]` or plain-data repeat `[0; 128]` (`N <= 65536`) |
| Borrowed views | `Slice<T>`, `edit Slice<T>`, `StrSlice` (non-escaping; never returned or stored in structs) |
| Heap box / Secrets | `Own<T>` (heap-allocated owned box) · `Secret<T>` (confidentiality-tracked) |
| Typed outcomes | `Option<T>` (`Some(v)`, `None`) · `Result<T, E>` (`Ok(v)`, `Ok()` for `Unit`, `Err(e)`) |
| Containers / Pool | `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`, generational `Id<T>` |
| Functions / Generics | `Fn(mode T, ...) returns R effects [...]`, `FnOnce(...)` · lowercase type params `<a>`, `<a, b>` |

## Control flow, bindings, and patterns

| Construct | Syntax and notes |
| --- | --- |
| Immutable local | `let x = 0` · `let x: Int = 0` |
| Mutable local / Assign | `var n = 0` (shorthand for `let mut n = 0`) · `place = expr` |
| Record destructuring | `let Rec(f1, f2: x, f3: _) = take src` (moves `src` into field bindings) |
| Branch (stmt or expr) | `if c ... else if c2 ... else ... end` (expression `if` requires `else`) |
| Match (stmt or expr) | `match x case Variant(a, b) ... case _ ... end` (or `else ... end`; exhaustive) |
| Range loop | `for i in lo..hi ... end` (half-open `lo <= i < hi`, same int type, immutable `i`) |
| Condition loop / Jump | `while cond ... end` · `break` · `continue` (cannot drop unconsumed `must`) |
| Return / Propagate | `return [expr]` · `try expr` (unwraps `Result::Ok` or early-returns `Err`) |
| Postfix / Nested index | `xs[i]` (`= arrayGet(xs, i)`) · `arraySet(edit xs, i, v)` · `arraySet(edit a[i], j, v)` |
| Closure literal | `function(mode x: T) returns R effects [...] do ... end` (`do` is mandatory) |

## Operators and built-in intrinsics

Precedence (highest to lowest): postfix (`[]`, `.`, `()`, `as`, unit) → unary (`-`, `not`, `~`, `try`) → `* / %` → `+ -` → `<< >>` → `&` → `^` → `|` → comparisons (`== != < <= > >=`) → `and` → `or` → `implies` (right-associative).

| Group | Operators and core intrinsics |
| --- | --- |
| Arithmetic / Cast / Unit | `+` `-` `*` `/` `%` (checked on ints) · `min(a, b)` `max(a, b)` · `x as T` · `20 Cents` |
| Compare / Logic | `==` `!=` `<` `<=` `>` `>=` · `and` `or` `not` (`Bool` only) |
| Bitwise / Shifts | `&` `\|` `^` `~` `<<` `>>` (integers only; shift count must match operand type or be `UInt32`) |
| Rotates / Bit counts | `rotateLeft(x, n)` `rotateRight(x, n)` (count `T` or `UInt32`, traps outside `0..width`) · `popCount(x)` `leadingZeros(x)` `trailingZeros(x)` (`-> Int`, pure) |
| Hashing / Boxing | `hash(x)` (`-> UInt64`) · `own(v)` (`effects [alloc] -> Own<T>`) · `unbox(b)` (`-> T`) |
| Assertions | `assert(cond: Bool)` · `assertEq(actual, expected)` (traps on failure) |

| Family | Built-in functions |
| --- | --- |
| `Slice<T>` | `asSlice`, `asEditSlice`, `subSlice`, `subSliceEdit`, `sliceGet`, `sliceSet`, `sliceLength` |
| `StrSlice` | `asStrSlice`, `strSubSlice`, `strSliceByteAt`, `strSliceLength`, `strSliceEquals` |
| `Option` / `Result` | `isSome`, `isNone`, `isOk`, `isErr`, `unwrapOr`, `okOr`, `withContext` |
| `Array<T, N>` | `arrayLength`, `arrayGet`, `arraySet` (`Int`, `Int32`, or `UInt32` index) |
| `String` / `Bytes` | `stringLength`, `stringByteAt`, `stringEquals`, `stringSlice`\*, `stringConcat`\* · `bytesNew`\*, `bytesLength`, `bytesGet`, `bytesPush`\*, `bytesSet`\* |
| `Decimal` / I/O | `decimalFromInt`, `decimalFromScaled`, `decimalAdd`/`Sub`/`Mul`/`Equals`/`LessThan`/`Mantissa`/`Scale` · `printInt`, `printText` (`effects [io]`) |
| `List` / `Queue` | `listNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Push`\*/`Length`/`Get`/`Set`\* · `queueNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Push`\*/`Pop`\*/`Peek`/`Length` |
| `Map` / `Set` | `mapNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Set`\*/`Get`/`Has`/`Length`/`Remove`\*/`KeyAt`/`ValAt` · `setNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Insert`\*/`Contains`/`Remove`\*/`Length`/`GetAt` |
| `Pool` / `Id` | `poolNew`\*, `poolNewBounded`\*, `poolAlloc`\*, `poolGet`, `poolSet`\*, `poolFree`\*, `poolIsLive`, `poolLength`, `poolCapacity` |

\* Requires `effects [alloc]`; unmarked container and text queries are pure.

## Contracts, specs, and laws

| Form | Syntax and placement |
| --- | --- |
| Pre / Postconditions | `requires <Bool>` · `ensures <Bool>` before `do`/body; `result` and `old(paramExpr)` in `ensures` |
| Loop specs | `invariant <Bool>` (in `while` and `for`) · `decreases <Int>` (in `while` only) |
| Quantifiers / Logic | `forall x in lo..hi => <Bool>` · `exists x in lo..hi => <Bool>` · `a implies b` |
| Law declaration | `law name(params)` with `requires`, `let`, `ensures` clauses and `end` |
| Law proof mode | `proof auto` (default Lean kernel tactic) · `proof lean Module.Thm` · `proof tested` (property-test only) |

```sal
law addCommutes(a: Int32, b: Int32)
  requires a >= 0 and b >= 0 and a <= 1000 and b <= 1000
  ensures a + b == b + a
  proof auto
end
```

## CLI reference

Run from the workspace with `cargo run -q -p sal-cli -- <subcommand>`. Multi-path commands accept files or directories (each directory contributes its immediate `.sal` files in canonical order; no file imports).

| Command | Synopsis and flags |
| --- | --- |
| `check` | `sal check <path>...` — Verify types, units, MVS aliasing, effects, linearity, and secrets. |
| `run` | `sal run <path> <functionName> [intArgs...]` — Execute an integer entry point in the native Cranelift JIT. |
| `bench` | `sal bench <path> <functionName> [intArgs...]` — Time 1,000,000 native JIT calls. |
| `test` | `sal test [--filter <substr>] [--prop-cases <n>] [--prop-seed <0xhex\|u64>] [--exhaustive-limit <n>] [--no-prop-cache] <path>...` — Run `test` items and `law` property tests natively. |
| `prove` | `sal prove [--solver auto\|rust\|bitwuzla\|z3\|cross] [--jobs N] [--timeout-ms N] [--lean] [--json] [--emit-facts <path>] [--cache-dir <dir>] [--no-cache] [--entry <fn>]... <path>...` — Discharge obligations and optionally emit signed `sal-proved-facts/1`. |
| `build` | `sal build [--target native\|wasm] [--release] [--size] [--proofs <facts> [--elide=smt]] [--entry <fn>]... <path>... -o <out_path>` — Compile native `.o` (Cranelift or LLVM `--release`) or `.wasm`. |
| `emit <target>` | `sal emit <c\|rust\|swift\|kotlin\|js\|st\|wgsl> [--header] [--fault=abort\|flag] [--entry <fn>]... <path>...` — Emit target source (`--header` and `--fault` apply to `c` only). |
| `emit llvm` | `sal emit llvm [--size] [--entry <fn>]... <path>...` — Emit optimized LLVM IR to stdout. |
| `emit lean` | `sal emit lean [--prove[=kernel\|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <path>...` — Emit Lean 4 extraction and optionally check proofs. |

[Documentation hub](../README.md) · [First program](../tutorials/FIRST_PROGRAM.md) · [Language specification](SPEC.md) · [Symbol-store contract](SYMBOL_STORE_CONTRACT.md)
