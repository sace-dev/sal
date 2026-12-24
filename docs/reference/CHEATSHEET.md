<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL cheat sheet

Quick lookup for SAL syntax, types, intrinsics, contracts, and CLI commands. See [SPEC.md](SPEC.md) for normative semantics and [SYMBOL_STORE_CONTRACT.md](SYMBOL_STORE_CONTRACT.md) for symbol identity.

## Declarations and visibility

| Construct | Syntax |
| --- | --- |
| Unit / Refined / Record | `unit Cents: Int` · `type Port = UInt16 where self >= 1 and self <= 65535` · `record Pair<a, b> ... end` · `must record Token ... end` |
| Choice / Interface | `choice Status<a> Ok(val: a) Err(code: Int) end` · `interface Reader ... end` |
| Function | `function f<a>(mode x: a) returns Int effects [alloc] [do] ... end` (`do` optional) |
| Target override | `function f(x: Int) returns Int default ... target(wasm) ... end` (no `do` after `default`) |
| Extern function | `extern function write(text: StrSlice) returns Unit effects [io, ffi]` (`private extern` allowed) |
| Test / Law | `test "adds" [effects ...] [do] ... end` · `law comm(a: Int, b: Int) ... end` |
| Namespace / `use` | `namespace bank.core ... end` (`bank::core::Name`) · `use bank::core` / `use bank::core as bc` (lexical, no visibility modifier) |
| Visibility / Naming | `public` (default) / `private` (declaring namespace + nested sub-namespaces) · `--` comments · `PascalCase` types · `camelCase` values |

| Parameter mode / Effect | Meaning and call-site form |
| --- | --- |
| `read` (default) | Immutable access; pass `value`. |
| `edit` | Exclusive mutable access to a writable place; pass `edit place`. |
| `take` | Transfers ownership of a whole variable; pass `take varName`. |
| `effects none` (default) | Pure function (clause may be omitted). |
| `effects [...]` | Declared effect budget from `alloc`, `io`, `log`, `net`, `hw`, `ffi`, `concurrent`. |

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
| Record destructuring | `let Rec(f1, f2: x, f3: _) = take src` (supports nested patterns; moves `src`) |
| Branch (stmt or expr) | `if c ... else if c2 ... else ... end` (expression `if` requires `else`) |
| Match (stmt or expr) | `match x case Variant(a, b) ... case _ ... end` (or `else ... end`; exhaustive) |
| Range / Collection loop | `for i in lo..hi ... end` (half-open `lo <= i < hi`) · `for x in xs ... end` (borrows `xs` immutably) |
| Condition loop / Jump | `while cond ... end` · `break` · `continue` (cannot drop unconsumed `must`) |
| Scope cleanup | `defer <stmt>` (runs in LIFO order on every exit from the enclosing block) |
| Fibers (`effects [concurrent]`) | `scope s do ... end` · `spawn(edit s, take x) do ... end` · `select case recv(edit rx) => value ... case send(edit tx, take value) ... case after(ms) ... case cancelled ... case closed ... end` (Stage 0 checks these, only `sal3` compiles them) |
| Return / Propagate | `return [expr]` · `try expr` (unwraps `Result::Ok` or early-returns `Err`) |
| Postfix / Nested index | `xs[i]` (`= arrayGet(xs, i)`) · `arraySet(edit xs, i, v)` · `arraySet(edit a[i], j, v)` |
| Closure literal | `function(mode x: T) returns R effects [...] do ... end` (`do` is mandatory) |

## Operators and built-in intrinsics

Precedence (highest to lowest): postfix (`[]`, `.`, `()`, `as`, unit) → unary (`-`, `not`, `~`, `try`) → `* / %` → `+ -` → `<< >>` → `&` → `^` → `|` → comparisons (`== != < <= > >=`) → `and` → `or` → `implies` (right-associative).

| Group | Operators and core intrinsics |
| --- | --- |
| Arithmetic / Cast / Unit | `+` `-` `*` `/` `%` (checked on ints) · `wrappingAdd`/`Sub`/`Mul` · `min(a, b)` `max(a, b)` · `x as T` · `20 Cents` |
| Compare / Logic | `==` `!=` `<` `<=` `>` `>=` · `and` `or` `not` (`Bool` only) |
| Bitwise / Shifts | `&` `\|` `^` `~` `<<` `>>` (integers only; shift count must match operand type or be `UInt32`) |
| Rotates / Bit counts | `rotateLeft(x, n)` `rotateRight(x, n)` (count `T` or `UInt32`, traps outside `0..width`) · `popCount(x)` `leadingZeros(x)` `trailingZeros(x)` (`-> Int`, pure) |
| Hashing / Boxing / Secret | `hash(x)` (`-> UInt64`) · `own(v)` (`effects [alloc] -> Own<T>`) · `unbox(b)` / `unbox(take b)` · `secret(v)` (`-> Secret<T>`) |
| Float / GPU math | `f32*` / `f64*` (`Sin`/`Cos`/`Sqrt`/`Floor`/`Ceil`/`Abs`/`Pow`/`Clamp`/…) · `gpuSample*` (shader texture sampling) |
| Assertions | `assert(cond: Bool)` · `assertEq(actual, expected)` (traps on failure) |

| Family | Built-in functions |
| --- | --- |
| `Slice<T>` | `asSlice`, `asEditSlice`, `subSlice`, `subSliceEdit`, `sliceGet`, `sliceSet`, `sliceLength` |
| `StrSlice` | `asStrSlice`, `strSubSlice`, `strSliceByteAt`, `strSliceLength`, `strSliceEquals` |
| `Option` / `Result` | `isSome`, `isNone`, `isOk`, `isErr`, `unwrapOr`, `okOr`, `withContext` |
| `Array<T, N>` | `arrayLength`, `arrayGet`, `arraySet` (`Int`, `Int32`, or `UInt32` index) |
| `String` / `Bytes` | `stringLength`, `stringByteAt`, `stringEquals`, `stringSlice`\*, `stringConcat`\* · `bytesNew`\*/`Drop`\*/`FromString`\*/`ToString`\*/`Slice`\*/`Append`\*/`Length`/`Get`/`Push`\*/`Set`\* |
| `Decimal` / I/O | `decimalFromInt`, `decimalFromScaled`, `decimalAdd`/`Sub`/`Mul`/`Equals`/`LessThan`/`Mantissa`/`Scale` · `printInt`, `printText` (`effects [io]`) |
| `List` / `Queue` | `listNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Push`\*/`Length`/`Get`/`Set`\* · `queueNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Push`\*/`Pop`\*/`Peek`/`Length` |
| `Map` / `Set` | `mapNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Set`\*/`Get`/`Has`/`Length`/`Remove`\*/`KeyAt`/`ValAt` · `setNew`\*/`Clone`\*/`Drop`\*/`RefCount`/`Insert`\*/`Contains`/`Remove`\*/`Length`/`GetAt` |
| `Pool` / `Id` | `poolNew`\*, `poolNewBounded`\*, `poolDrop`\*, `poolAlloc`\*, `poolGet`, `poolSet`\*, `poolFree`\*, `poolIsLive`, `poolLength`, `poolCapacity` |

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

## Stdlib v1 and `--stdlib`

Every command except `fmt` takes `--stdlib[=<dir>]` (bare searches `$SAL_STDLIB_DIR`, `./stdlib`, `<exe_dir>/stdlib`, `<exe_dir>/../share/sal/stdlib`), adding every `.sal` file under the stdlib root. Call it as `stdlib::<ns>::f(...)`; types and variants are qualified the same way (`stdlib::log::LogField`, `stdlib::log::Info`). Hosted modules call `sal_std_*` exports of `sal-stdlib-ffi`; each `must record` handle is closed with `take`. See [Stdlib v1](../design/SAL_1_1_5_STDLIB.md).

| Namespace | Highlights |
| --- | --- |
| `bytes` · `utf8` · `encoding` | `writerNew`/`writeU32Be`/`writeVarintU64`/`writerFinish`, `readerNew`/`readU32Be` · `toBytes`/`fromBytes` · `hexEncodeLower`, `base64UrlEncodeNoPad`/`DecodeNoPad` |
| `hash` · `text` · `json` | `xxHash64String`, `sipHash24`, `crc32String` · `formatInt64`, `parseInt64`, `trim`, `split` · `docNew`/`addObject`/`objectSet(edit doc, id, ObjectEntry(..))`, `stringifyCanonical`, `parse` |
| `audio` · `gfx` · `math` | `sineOsc`/`triOsc`/`sawOsc`/`squareOsc`/`fmOsc`/`adsrGainQ10`/`mixClamp` · `rgba`/`lerpColor`/`rectClip`/`glyph3x5`/`glyph5x7` · `clampInt`/`isqrtInt`/`sinQ15`/`cosQ15`/`hypotI32` |
| `time` · `log` · `os` | `nowMonotonic`/`elapsed`, `formatRfc3339Utc` · `loggerNew`, `log(logger, LogEntry(..))`, `info`, `captureStart`/`captureTake` · `args`, `envVar`, `cwd`, `shutdownRequested` |
| `fs` · `ipc` · `proc` | `writeTextAtomic`, `readText`, `walkDir`, `lockFile` → `unlock(take l)`, durable `File`/`Dir`/`StagedWrite`/`SyncedWrite`/`writeAtomicDurable` · `unixBind`/`unixConnect`/`unixAccept` → `unixStreamClose(take s)` · `runCapture(ProcessRunSpec(..))`, `spawn` → `close(take c)` |
| `crypto` (+ `compat`) | `blake3`, `aeadSeal`/`aeadOpen` (`AeadSealInput`/`AeadOpenInput`), `sigKeygen` + `signEnvelope`/`verifyEnvelope` (`SignRequest`/`VerifyEnvelopeRequest`), `keyringNew` + `keyringSeal(edit ring, take nonce, SealInput(..))` / `keyringOpen` / `keyringRotate` / `keyringRevoke`; `compat::*` (`VerifyInput`) fails under `PostQuantumStrict` |
| `sqlite` · `http` | `open` → `begin` → `txExec` → `commit(take tx)` / `rollback(take tx)`, `query`, `close(take conn)` · `serverBindTls(TlsServerConfig(..))`, `respond(take ex, HttpReply(..))`, `requestStart(cfg, HttpRequestSpec(..))`/`requestFinish`, `TlsInfo.negotiatedGroup == "X25519MLKEM768"` |

```sal
function digest(text: String) returns String effects [alloc]
  return match stdlib::crypto::blake3(bytesFromString(text))
    case Ok(d)
      stdlib::encoding::hexEncodeLower(d)
    case Err(_)
      ""
  end
end
```

| Task | Command |
| --- | --- |
| Check / test the whole stdlib | `sal check --stdlib` · `sal test --stdlib [--filter json]` · `bash burnin/stdlib_sal.sh` |
| Run an app on the stdlib | `sal run --stdlib=stdlib app.sal entry` · `sal test --stdlib=stdlib app.sal` |
| Standalone native binary | `cargo build -p sal-stdlib-ffi` → `sal build --release --stdlib=stdlib --entry appMain app.sal -o app.o` → `cc main.c app.o libsal_stdlib_ffi.a libsal_rt.a -lpthread -ldl -lm -o app` |

## CLI reference

Run from the workspace with `cargo run -q -p sal-cli -- <subcommand>`. Multi-path commands accept files or directories (each directory contributes its immediate `.sal` files in canonical order; no file imports).

**Global flags (every command except `fmt`):** `--manifest <path>` (workspace `sal.manifest.json`, also auto-discovered in input dirs), `--diag-format=text|json`, and `--stdlib[=<dir>]` (search order: `$SAL_STDLIB_DIR`, `./stdlib`, `<exe_dir>/stdlib`, `<exe_dir>/../share/sal/stdlib`).

| Command | Synopsis and flags |
| --- | --- |
| `check` | `sal check <path>...` — Verify types, units, MVS aliasing, effects, linearity, and secrets. |
| `fmt` | `sal fmt [--check] [--stdout] <path>...` — Format `.sal` files canonically (check-only or write to stdout). |
| `run` | `sal run [--proofs <facts> [--elide=certified\|smt]] <path> <functionName> [intArgs...]` — Execute an integer entry point in the native Cranelift JIT. |
| `bench` | `sal bench [--proofs <facts> [--elide=certified\|smt]] <path> <functionName> [intArgs...]` — Time 1,000,000 native JIT calls. |
| `test` | `sal test [--filter <substr>] [--prop-cases <n>] [--prop-seed <0xhex\|u64>] [--exhaustive-limit <n>] [--no-prop-cache] [--replay <trace.itf.json>] <path>...` — Run `test` items, `law` property tests, and Quint ITF trace replays natively. |
| `prove` | `sal prove [--solver auto\|rust\|bitwuzla\|z3\|cross] [--jobs N] [--timeout-ms N] [--lean] [--json] [--emit-facts <path>] [--cache-dir <dir>] [--no-cache] [--entry <fn>]... <path>...` — Discharge obligations and optionally emit signed `sal-proved-facts/1`. |
| `build` | `sal build [--target native\|wasm\|web] [--release] [--size] [--wasm-memory-pages <1..=1024>] [-g] [--proofs <facts> [--elide=certified\|smt]] [--entry <fn>]... [--link <lib_or_path>]... <path>... -o <out_path>` — Compile native `.o` (Cranelift or LLVM `--release`), `.wasm`, or browser `--target web` bundle; stages `libsal_rt.a` / `libsal_stdlib_ffi.a` for native objects. |
| `emit <target>` | `sal emit <c\|rust\|swift\|kotlin\|js\|st\|wgsl> [--header] [--abi=auto\|native] [--fault=abort\|flag] [--proofs <facts> [--elide=certified\|smt]] [--entry <fn>]... <path>...` — Emit target source (`--header`, `--abi`, and `--fault` apply to `c`). |
| `emit <wgsl\|glsl>` | `sal emit <wgsl\|glsl> [--stage=library\|fragment\|points] [--entry <fn>]... <path>...` — Emit WGSL or GLSL shader stages. |
| `emit llvm` | `sal emit llvm [--size] [--proofs <facts> [--elide=certified\|smt]] [--entry <fn>]... <path>...` — Emit optimized LLVM IR to stdout. |
| `emit lean` | `sal emit lean [--prove[=kernel\|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <path>...` — Emit Lean 4 extraction and optionally check proofs. |
| `emit quint` | `sal emit quint [--module <name>] [--int-domain=<lo>..=<hi>] [--entry <fn>]... [-o out.qnt] <path>...` — Emit bounded Quint model. |

[Documentation hub](../README.md) · [First program](../tutorials/FIRST_PROGRAM.md) · [Language specification](SPEC.md) · [Symbol-store contract](SYMBOL_STORE_CONTRACT.md)
