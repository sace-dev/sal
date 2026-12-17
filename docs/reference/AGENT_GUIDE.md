# SAL v1.1.7 Agent Guide

Self-contained reference for writing, checking, formatting, testing, and proving idiomatic **SAL v1.1.7** (Symbol-Addressed Language). Drop this single file directly into Claude, Cursor, Codex, or Antigravity context. Every syntax rule, built-in method, CLI flag, and Stdlib v1 signature below is verified against the live `v1.1.7` compiler and `stdlib/`.

---

## 1. Language Quick Reference (`v1.1.7`)

### Declarations, Namespaces & Imports

- Line comments start with `--`. No `{}` braces and no statement semicolons `;` (except `[value; count]` repeat array literals). Blocks end with `end`. Canonical indentation is 2 spaces via `sal fmt`.
- Top-level items are `public` by default; prefix `private` to scope to the declaring namespace.
- Namespaces: `namespace app.billing ... end`, referenced externally as `app::billing::Name`.
- **Imports (`use`):** Bring a namespace into scope with `use stdlib::json` (unqualified) or `use stdlib::text as text` (aliased). SAL has no file-path imports; pass `.sal` paths and `--stdlib=stdlib` to the CLI.
- **Declarations:**
  - `unit Cents: Int` — nominal numeric wrapper (`100 Cents` wraps, `amount as Int` unwraps; distinct units never mix).
  - `type Port = UInt16 where self >= 1 and self <= 65535` — refined bounded integer alias propagating into checker, MIR guards, SMT, and Lean.
  - Target overrides — a function may define a portable `default` body plus `target(native|wasm|c|...)` override bodies checked and proved against the same signature/contract.
  - `record Account ... end` and linear `must record Handle ... end` — field syntax `name: Type`; construct with named fields `Account(balance: 100 Cents)`.
  - `choice Status<a> Ok(value: a) Err(code: Int) end` — algebraic sum type; construct with named fields and match positionally (`case Ok(v)`). Recursive `record`/`choice` types must break cycles through `Own<T>` or heap containers (`List<T>`, `Map<K, V>`, `Pool<T>`, etc.).
  - `interface Reader ... end` — method signature contract.
  - `function name<a>(mode x: a) returns R effects [...] [requires ...] [ensures ...] do ... end` — `do` is optional on functions/tests and **mandatory** on closures. Omit `returns Unit` for void functions and omit `effects none` for pure functions.
  - `[private] extern function cSymbol(x: Int) returns Int effects [ffi]` — typed C-ABI FFI boundary (`private extern function` keeps the FFI import namespace-local).
  - `test "description" [effects [...]] do ... end` and `law propName(x: UInt32) requires ... let ... ensures ... [proof auto|lean Mod.Thm|tested] end`.

### Types & Core Intrinsics

| Category | Types & Constructors |
| --- | --- |
| Signed integers (checked; overflow/div-0 traps) | `Int8`, `Int16`, `Int32`, `Int64` (`Int`), `Int128` (`Int128::MIN`, `Int128::MAX`) |
| Unsigned integers (checked) | `UInt8`, `UInt16`, `UInt32`, `UInt64`, `UInt128` (`UInt128::MIN`, `UInt128::MAX`) |
| Float & exact decimal | `Float32`, `Float64` (`Float`), `Decimal` (Decimal128: <= 34 digits, scale <= 28; `decimalFromInt`, `decimalFromScaled`, `decimalAdd`/`Sub`/`Mul`/`Equals`/`LessThan`/`Mantissa`/`Scale`) |
| Core & nominal | `Bool`, `Unit`, `String` (UTF-8), `Bytes` (`bytesNew()`), `unit Name: NumericType` |
| Fixed arrays & borrowed views | `Array<T, N>` (`[1, 2, 3]` or plain-data `[0; N]`, `N <= 65536`); non-escaping `Slice<T>` (`asSlice`), `edit Slice<T>` (`asEditSlice`), `StrSlice` (`asStrSlice`) |
| Heap box & confidentiality | `Own<T>` (`own(v)` with `effects [alloc]`, `unbox(b)`), `Secret<T>` (volatile scrub-on-drop) |
| Sum types | `Option<T>` (`Some(v)`, `None`), `Result<T, E>` (`Ok(v)`, `Ok()` for `Unit`, `Err(e)`) |
| Heap containers (`effects [alloc]`) | `List<T>` (`listNew()`), `Map<K, V>` (`mapNew()`), `Set<T>` (`setNew()`), `Queue<T>` (`queueNew()`), `Pool<T>` (`poolNew()`, `poolNewBounded(cap)`) + `Id<T>` |
| Functions & generics | `Fn(mode T, ...) returns R effects [...]`, `FnOnce(...)`; lowercase opaque type params `<a>`, `<a, b>` |
| Assertions, bits & wrapping math | `assert(cond)`, `assertEq(actual, expected)`, `hash(x) -> UInt64`, `min`/`max`, `wrappingAdd`/`wrappingSub`/`wrappingMul`, `rotateLeft`/`rotateRight`, `popCount`/`leadingZeros`/`trailingZeros`, `printInt`/`printText` (`effects [io]`) |
| Pure float & GPU intrinsics | 28 pure `f32*`/`f64*` math builtins (`f32Sqrt`/`Abs`/`Floor`/`Min`/`Max`/`Sin`/`Cos`/`Exp`/`Pow`/`Atan2`, etc.; `f64*` needs 64-bit scalar targets) and GPU-only `gpuSampleR`/`G`/`B`/`A(u, v)` texture reads |

### Bindings, Loops, Strings & Expressions

- **Bindings:** `let x = 1` (immutable), `var count = 0` (mutable; **never write `let mut`**), record destructuring `let Rec(a, b: renamed, c: _) = take src`.
- **Branches & Match (statement or expression):**
  - `if cond ... else if cond2 ... else ... end` (expression `if` requires `else`).
  - `match value case Variant(a, b) ... case _ ... end` (exhaustive).
- **Loops:**
  - `for i in lo..hi ... end` — half-open range `lo <= i < hi` (same integer type, immutable `i`).
  - `for item in collection ... end` — iterates over `Array<T, N>` (including inline array literals `for target in ["#comments", "#types"]`), `List<T>`, or `Slice<T>`.
  - `while cond ... end`, `break`, `continue` (cannot abandon unconsumed `must` values).
- **Error propagation:** `try expr` unwraps `Result::Ok` or early-returns `Err`.
- **Strings:** `String + String` and `$"hello {name}"` interpolation require `effects [alloc]` and **`String` operands only** (format numbers explicitly via `stdlib::text::formatInt64`, etc.; escape literal braces as `{{` / `}}`).
- **Bitwise & casts:** Explicit checked `x as T`; bitwise `&`, `|`, `^`, `~`, `<<`, `>>` on fixed-width integers only (shift/rotate count matches operand type or `UInt32`).

### Built-In Methods & UFCS

Method calls `receiver.method(args...)` resolve in order: (1) interface method, (2) record `Fn` field, (3) built-in type method, (4) type-namespace UFCS (`N::method` when `receiver: N::T`), (5) same-file / current-namespace UFCS (`method` whose parameter 0 matches `T`). `edit` methods require a mutable place (`var` or `edit` parameter); `take` is **never** implicit (`docDrop(take doc)`, `keyringClose(take ring)` stay explicit). Note: `Result<T, E>`'s `unwrapOr` method maps to the `unwrapOrResult` free function when called unqualified.

| Receiver | Full-Word Built-In Methods |
| --- | --- |
| `String` | `length`, `byteAt`, `equals`, `slice`, `concat`, `toBytes`, `asStrSlice` |
| `Bytes` | `length`, `push`, `get`, `set`, `slice`, `append`, `toString`, `drop` |
| `StrSlice` | `length`, `byteAt`, `equals`, `slice` / `subSlice` |
| `Array<T, N>` | `length`, `get`, `set` (`edit`), `slice` / `asSlice` (also `xs[i]`) |
| `Slice<T>` | `length`, `get`, `set` (`edit`), `slice` / `subSlice` |
| `List<T>` | `length`, `push`, `get`, `set`, `slice` / `asSlice`, `clone`, `drop` |
| `Map<K, V>` | `length`, `get`, `set`, `remove`, `contains`, `keyAt`, `valueAt`, `clone`, `drop` |
| `Set<T>` | `length`, `insert`, `remove`, `contains`, `getAt`, `clone`, `drop` |
| `Queue<T>` | `length`, `push`, `pop`, `peek`, `clone`, `drop` |
| `Pool<T>` | `length`, `capacity`, `allocate`, `get`, `set`, `free`, `isLive`, `drop` |
| `Option<T>` | `isSome`, `isNone`, `unwrapOr`, `okOr` |
| `Result<T, E>` | `isOk`, `isErr`, `unwrapOr` (free fn: `unwrapOrResult`), `withContext` |

### Ownership, Effects, Secrets & Contracts

- **MVS parameter modes:** `read` (default, immutable), `edit` (exclusive mutable place; call as `fn(edit x)` or `x.method()`), `take` (moves whole variable; call as `fn(take x)`). Disjoint sibling fields (`edit a.left`, `edit a.right`) are allowed concurrently; overlapping paths with any `edit`/`take` are rejected.
- **Linearity (`must record` & `FnOnce`):** Must be consumed exactly once on every path (`take`, `return`, or record constructor). Never `try` a fallible call while holding an open linear handle unless the handle is already consumed.
- **Confidentiality (`Secret<T>`):** Volatile zeroized on drop. Forbidden at `io`/`log`/`net`/`hw`/`ffi` sinks, non-secret closure returns, and `==`/`assertEq`/`<`/`hash`. Compare secrets exclusively with `stdlib::crypto::secretEq`.
- **Effects:** Pure by default (omit `effects none`). Effects: `alloc`, `io`, `log`, `net`, `hw`, `ffi`. Caller budget must include every callee's effects.
- **Contracts & proofs:** `requires <Bool>`, `ensures <Bool>` (with `result` and `old(paramExpr)`), loop `invariant <Bool>`, `while` `decreases <Int>`, `forall x in lo..hi => P`, `exists x in lo..hi => P`, `a implies b`.

---

## 2. CLI Commands

Every command except `fmt` accepts `--manifest <path>` (auto-discovers `sal.manifest.json` in input directories), `--diag-format=text|json`, and `--stdlib[=<dir>]` (defaults to `$SAL_STDLIB_DIR`, `./stdlib`, `<exe_dir>/stdlib`, `<exe_dir>/../share/sal/stdlib`).

```bash
sal check <path>...
sal fmt   [--check] [--stdout] <path>...
sal run   [--proofs <facts> [--elide=certified|smt]] <path> <functionName> [intArgs...]
sal bench [--proofs <facts> [--elide=certified|smt]] <path> <functionName> [intArgs...]
sal test  [--filter <substr>] [--prop-cases <n>] [--prop-seed <0xhex|u64>] [--exhaustive-limit <n>] [--no-prop-cache] [--replay <trace.itf.json>] <path>...
sal build [--target native|wasm|web] [--release] [--size] [--wasm-memory-pages <1..=1024>] [-g] [--proofs <facts> [--elide=certified|smt]] [--entry <fn>]... [--link <lib_or_path>]... <path>... -o <out_path>
sal emit  <c|rust|swift|kotlin|js|st|wgsl> [--header] [--abi=auto|native] [--fault=abort|flag] [--proofs <facts> [--elide=certified|smt]] [--entry <fn>]... <path>...
sal emit  <wgsl|glsl> [--stage=library|compute|fragment|points] [--entry <fn>]... <path>...
sal emit  llvm [--size] [-g] [--proofs <facts> [--elide=certified|smt]] [--entry <fn>]... <path>...
sal emit  lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <path>...
sal emit  quint [--module <name>] [--int-domain=<lo>..=<hi>] [--entry <fn>]... [-o out.qnt] <path>...
sal prove [--solver auto|rust|bitwuzla|z3|cross] [--jobs N] [--timeout-ms N] [--lean] [--json] [--emit-facts <path>] [--cache-dir <dir>] [--no-cache] [--entry <fn>]... <path>...
```

- **Target-specific flags:** `--header`, `--abi=auto|native`, and `--fault=abort|flag` are `c`-only. `-g` emits DWARF debug info on `sal build` and `sal emit llvm`. On `sal emit <wgsl|glsl>`, `--stage=compute` aliases `library`. `--elide=certified` is the default when `--proofs <facts>` is passed; `--elide=smt` also elides on two-solver SMT facts.
- **WASM & Web parity:** `--target wasm` (and `--target web`) ships full lazy linear-memory heap parity with Native (all 8 container families, `SAL-7` multi-word elements, generational ABA-safe handles, `Secret<T>` zero-scrub, `--entry` tree-shaking, and pure stdlib modules including `json`/`text`/`bytes`/`utf8`/`encoding`/`hash`/`math`/`gfx`/`audio`) while emitting `0` heap bytes for zero-alloc modules.

---

## 3. Complete 18-Module Stdlib v1 API Summary (`v1.1.7`)

Pass `--stdlib=stdlib` (95 `.sal` files across 18 modules / 19 namespaces counting `stdlib::crypto::compat`) and import with `use stdlib::<module>` or `use stdlib::<module> as <alias>`.

### 1. `stdlib::bytes` — Binary Reader/Writer, Endian Packing & Varints

- **Types:** `choice BufError { UnexpectedEof | InvalidVarint | VarintOverflow | OutOfBounds | LengthTooLarge }`, `record ByteReader(data: Bytes, pos: Int)`, `record ByteWriter(data: Bytes)`, `record Octets2`/`Octets3`/`Octets4`/`Octets6`/`Octets8`.
- **Reader:** `readerNew(data: Bytes) -> ByteReader`; `position(r)`, `remaining(r)`, `isEmpty(r)`; `readU8`, `readU16Be`/`Le`, `readU32Be`/`Le`, `readU64Be`/`Le`, `readI32Be`/`Le`, `readI64Be`/`Le`, `readVarintU64` (`edit r: ByteReader -> Result<T, BufError>`); `readExact(edit r, n: Int)` & `readLengthPrefixed(edit r, maxLen: Int)` (`effects [alloc]`); `skip(edit r, n: Int)`.
- **Writer (`effects [alloc]`):** `writerNew() -> ByteWriter`, `writerLen(w) -> Int` (pure), `writerFinish(take w: ByteWriter) -> Bytes` (pure); `writeU8`, `writeU16Be`/`Le`, `writeU32Be`/`Le`, `writeU64Be`/`Le`, `writeI32Be`/`Le`, `writeI64Be`/`Le`, `writeBytes`, `writeVarintU64`, `writeLengthPrefixed`.
- **Bounded helpers (`bounded.sal`):** constants `UINT24_MAX`, `INT24_MIN`/`MAX`, `UINT48_MAX`, `PORT_MIN`/`MAX`; validators `isValidUInt24`/`Int24`/`UInt48`/`Port`; `i24ToU24`/`u24ToI24`; `pack`/`unpack` and `read`/`write` for `U24Be`/`Le`, `I24Be`/`Le`, `U48Be`/`Le`, and `Port`.
- **Pure packing & utilities:** `packU16Be`/`Le`, `unpackU16Be`/`Le`, `packU32Be`/`Le`, `unpackU32Be`/`Le`, `packU64Be`/`Le`, `unpackU64Be`/`Le`, `high32`, `low32`, `join32`, `u32ToI32`, `i32ToU32`, `u64ToI64`, `i64ToU64`, `varintLenU64`; `bytesEquals`, `bytesCompare`, `bytesIndexOf`, `bytesStartsWith`, `bytesEndsWith`, `bytesClone` (`alloc`), `bytesIntoString(take output: Bytes)` (`alloc`), `bytesPushString(edit output: Bytes, s: String)` (`alloc`).

### 2. `stdlib::utf8` — Fallible UTF-8 Validation & Codepoints

- **Types:** `choice Utf8ErrorKind { Truncated | InvalidLead | InvalidContinuation | Overlong | Surrogate | OutOfRange }`, `record Utf8Error(offset: Int, kind: Utf8ErrorKind)`, `record DecodedChar(codepoint: UInt32, width: Int)`.
- **Functions:** `fromBytes(data: Bytes) -> Result<String, Utf8Error>` (`alloc`), `toBytes(text: String) -> Bytes` (`alloc`), `encodeCodepoint(cp: UInt32, edit dst: Bytes) -> Result<Int, Utf8Error>` (`alloc`), `codepointCount(text: String) -> Int`, `decodeAt(data: Bytes, offset: Int) -> Result<DecodedChar, Utf8Error>`, `validate(data: Bytes) -> Result<Int, Utf8Error>`, `isValid(data: Bytes) -> Bool`, `isAscii(data: Bytes) -> Bool`, `isScalarValue(cp: UInt32) -> Bool`, `encodedLen(cp: UInt32) -> Int`.

### 3. `stdlib::text` — Formatting, Parsing, Search & Transforms

- **Types:** `choice ParseErrorKind { Empty | InvalidChar | Overflow | InvalidFormat }`, `record ParseError(offset: Int, kind: ParseErrorKind)`.
- **Format (`alloc` except `formatBool`):** `formatInt64`, `formatUInt64`, `formatInt128`, `formatUInt128`, `formatHexLower(v: UInt64)`, `formatHexUpper(v: UInt64)`, `formatBool(v: Bool)`.
- **Parse (pure):** `parseInt64`, `parseUInt64`, `parseInt128`, `parseUInt128`, `parseHexUInt64`, `parseBool`, `parseDecimal` -> `Result<T, ParseError>`.
- **Query (pure):** `isEmpty(s)`, `compare(a, b) -> Int`, `startsWith(s, prefix)`, `endsWith(s, suffix)`, `contains(s, needle)`, `indexOf(s, needle) -> Option<Int>`, `lastIndexOf(s, needle) -> Option<Int>`.
- **Transform (`alloc`):** `trimStart`, `trimEnd`, `trim`, `toAsciiLower`, `toAsciiUpper`, `split(s, sep) -> List<String>`, `splitLines(s) -> List<String>`, `join(parts: List<String>, sep) -> String`, `replace(s, from, to) -> String`, `repeat(s, count: Int) -> String`, `padLeft(s, width: Int, padByte: UInt8)`, `padRight(s, width: Int, padByte: UInt8)`.
- **ASCII byte helpers (pure):** `isAsciiWhitespace`, `isAsciiDigit`, `isAsciiUpper`, `isAsciiLower`, `isAsciiHexDigit`, `isAsciiAlpha`, `isAsciiAlnum`, `asciiToLowerByte`, `asciiToUpperByte`, `digitValue`, `hexValue`.

### 4. `stdlib::encoding` — Hex & Base64/Base64URL (`effects [alloc]`)

- **Types:** `choice DecodeErrorKind { InvalidChar | InvalidLength | InvalidPadding | NonCanonicalBits }`, `record DecodeError(offset: Int, kind: DecodeErrorKind)`.
- **Functions:** `hexEncodeLower(data: Bytes) -> String`, `hexEncodeUpper(data: Bytes) -> String`, `hexDecode(text: String) -> Result<Bytes, DecodeError>`, `base64Encode`, `base64Decode`, `base64UrlEncode`, `base64UrlDecode`, `base64UrlEncodeNoPad`, `base64UrlDecodeNoPad`.

### 5. `stdlib::hash` — Pure Non-Cryptographic Hashing (Zero-Alloc)

- **Functions (pure):** `xxHash64(data: Bytes, seed: UInt64) -> UInt64`, `xxHash64String(text: String, seed: UInt64) -> UInt64`, `sipHash24(k0: UInt64, k1: UInt64, data: Bytes) -> UInt64`, `sipHash24String(k0, k1, text: String) -> UInt64`, `crc32(data: Bytes) -> UInt32`, `crc32String(text: String) -> UInt32`, `fnv1a64(data: Bytes) -> UInt64`, `fnv1a64String(text: String) -> UInt64`.

### 6. `stdlib::json` — Arena-Backed Deterministic JSON (`effects [alloc]`)

- **Types:** `record JsonDoc`, `choice JsonKind { Null | Bool | Int | Number | Str | Array | Object }`, `record ObjectEntry(key: String, valueId: Int)`, `record JsonError(offset: Int, line: Int, col: Int, kind: JsonErrorKind)`.
- **Build & lifecycle:** `docNew() -> JsonDoc`, `docDrop(take doc: JsonDoc)`, `setRoot(edit doc, id: Int) -> Bool` (pure), `addNull(edit doc) -> Int`, `addBool(edit doc, value: Bool) -> Int`, `addInt(edit doc, value: Int64) -> Int`, `addNumberText(edit doc, text: String) -> Option<Int>`, `addString(edit doc, value: String) -> Int`, `addArray(edit doc) -> Int`, `addObject(edit doc) -> Int`, `arrayPush(edit doc, arrId: Int, child: Int) -> Bool`, `objectSet(edit doc, objectId: Int, entry: ObjectEntry) -> Bool`.
- **Parse & inspect:** `parse(text: String) -> Result<JsonDoc, JsonError>`; `root(doc) -> Int`, `nodeCount(doc)`, `isNode(doc, id)`, `kind(doc, id) -> Option<JsonKind>`, `asBool`, `asInt`, `asNumberText` (`alloc`), `asString` (`alloc`), `arrayLen`, `arrayGet(doc, arrId, index)`, `objectLen`, `objectGet(doc, objId, key)`, `objectKeyAt(doc, objId, index)` (`alloc`), `objectValueAt(doc, objId, index)`, `objectKeys(doc, objId) -> List<String>` (`alloc`).
- **Serialize:** `stringify(doc) -> String`, `stringifyCanonical(doc) -> String` (sorted keys), `stringifyPretty(doc, indentSpaces: Int) -> String` (`0 <= indentSpaces <= 8`).

### 7. `stdlib::time` — Monotonic Clock, Deadlines & RFC 3339

- **Types:** `record Instant(ns: Int64)`, `record Duration(ns: Int64)`, `record CivilDate(year: Int64, month: Int64, day: Int64)`.
- **Hosted (`effects [io]`):** `nowMonotonic() -> Instant`, `elapsed(since: Instant) -> Duration`, `deadlineExceeded(start: Instant, timeout: Duration) -> Bool`, `sleepMs(ms: Int64)`, `unixTimeMs() -> Int64`.
- **Pure / `alloc`:** `fromMs(ms: Int64) -> Duration`, `durationNs(d)`, `durationMs(d)`, `elapsedNs(startNs, endNs)`, `msToNs`, `secsToMs`, `isLeapYear`, `daysInMonth`, `daysToCivilDate`, `civilDateToDays`, `formatRfc3339Utc(unixMs: Int64) -> String` (`alloc`, 24-byte UTC string).

### 8. `stdlib::log` — Structured Logging (`effects [alloc, log]`)

- **Types:** `choice Level { Trace | Debug | Info | Warn | Error }`, `record LogField(key: String, value: String)`, `record Logger(minLevel: Level, jsonMode: Bool)`, `record LogEntry(level: Level, message: String, fields: List<LogField>)`.
- **Functions:** `loggerNew(minLevel, jsonMode) -> Logger` (pure), `field(key, value) -> LogField` (pure), `enabled(logger, level) -> Bool` (pure), `log(logger, entry: LogEntry)`, `trace`/`debug`/`info`/`warn`/`error(logger, msg: String, fields: List<LogField>)`, `formatTextLine`/`formatJsonLine(level, msg, fields) -> String` (`alloc`), `captureStart()`, `captureStop()` (`log`), `captureTake() -> String` (`alloc, log`).

### 9. `stdlib::os` — CLI Args, Env, Stdio & Shutdown (`effects [io]` / `[alloc, io]`)

- **Types:** `choice OsError { NotFound | Permission | Io | InvalidArg | Eof }`.
- **Functions:** `args() -> List<String>`, `envVar(name: String) -> Option<String>`, `cwd() -> Result<String, OsError>`, `exit(code: Int32)`, `stdoutWrite(text: String) -> Result<Unit, OsError>`, `stderrWrite(text: String) -> Result<Unit, OsError>`, `stdinReadLine() -> Result<Option<String>, OsError>`, `installShutdownHandler() -> Result<Unit, OsError>`, `shutdownRequested() -> Bool`.

### 10. `stdlib::fs` — Atomic Files, Directory Walk & Linear File Locks (`effects [io]` / `[alloc, io]`)

- **Types:** `choice FsError { NotFound | Permission | Io | InvalidArg | WouldBlock | Limit }`, `choice LockMode { Shared | Exclusive }`, `must record FileLock`.
- **Functions:** `readFile(path) -> Result<Bytes, FsError>`, `readText(path) -> Result<String, FsError>`, `writeFileAtomic(path, data: Bytes) -> Result<Unit, FsError>`, `writeTextAtomic(path, text: String) -> Result<Unit, FsError>`, `exists(path) -> Bool`, `isFile(path) -> Bool`, `isDir(path) -> Bool`, `fileSize(path) -> Result<Int, FsError>`, `mkdirAll(path)`, `removeFile(path)`, `removeDirAll(path)`, `tempDir() -> Result<String, FsError>`, `walkDir(root: String, maxDepth: Int) -> Result<List<String>, FsError>`, `lockFile(path, mode: LockMode) -> Result<FileLock, FsError>`, `tryLockFile(path, mode)`, `unlock(take lock: FileLock) -> Result<Unit, FsError>`. `writeFileAtomic` / `writeTextAtomic` return directory-sync errors (fail-closed) instead of ignoring them.
- **Durable types:** `choice SyncStrength { Ordered | PowerLoss }`, `choice AchievedDurability { Ordered | PowerLoss | Degraded }` (`Degraded` = `PowerLoss` asked on a target whose `fsync` is not a certified barrier; Apple `F_FULLFSYNC` and Linux `fsync` are), `must record File`, `must record Dir`, `must record StagedWrite`, `must record SyncedWrite`.
- **Durable files:** `openFile(path)` / `createFile(path) -> Result<File, FsError>` (read-write, never truncating), `readExactAt(edit file, offset, len) -> Result<Bytes, FsError>` (`alloc, io`; a range crossing EOF is `InvalidArg`), `writeAllAt(edit file, offset, data)`, `appendAll(edit file, data) -> Result<Int, FsError>` (start offset), `truncate(edit file, len)`, `fileLen(edit file)`, `sync(edit file, strength) -> Result<AchievedDurability, FsError>`, `close(take file)`; `openDir(path) -> Result<Dir, FsError>`, `syncDir(edit dir, strength)`, `syncDirPath(path, strength)`, `closeDir(take dir)`.
- **Staged replacement:** `stageWrite(dest) -> Result<StagedWrite, FsError>`, `stagedWriteAll(edit staged, data)`, `stagedWriteAt(edit staged, offset, data)`, `syncStaged(take staged, strength) -> Result<SyncedWrite, FsError>`, `commitRename(take synced, edit dir) -> Result<AchievedDurability, FsError>` (rename + directory sync; refuses a `Dir` that is not the destination's directory), `abortStaged(take staged)`, `abortSynced(take synced)`, `writeAtomicDurable(path, data, strength) -> Result<AchievedDurability, FsError>`. Only a `SyncedWrite` can be committed, so renaming an unsynced temp file is a compile error.

### 11. `stdlib::ipc` — Linear Unix Domain Sockets (`effects [io, net]`)

- **Types:** `choice IpcError { NotFound | Permission | Io | Timeout | InvalidArg | Closed }`, `must record UnixListener`, `must record UnixStream`.
- **Functions:** `unixBind(path) -> Result<UnixListener, IpcError>`, `unixAccept(edit listener, timeoutMs: Int64) -> Result<UnixStream, IpcError>`, `unixListenerClose(take listener)`, `unixConnect(path) -> Result<UnixStream, IpcError>`, `unixSetTimeout(edit stream, readMs: Int64, writeMs: Int64)`, `unixRead(edit stream, maxBytes: Int64) -> Result<Bytes, IpcError>` (`alloc, io, net`), `unixWriteAll(edit stream, data: Bytes)`, `unixShutdownWrite(edit stream)`, `unixStreamClose(take stream)`, `ipcOpenCount() -> Int64` (`io`).

### 12. `stdlib::proc` — Subprocesses (`effects [io]` / `[alloc, io]`)

- **Types:** `choice ProcError { NotFound | Permission | Io | Timeout | InvalidArg | Limit }`, `record RunOutput(exitCode: Int32, stdout: Bytes, stderr: Bytes)`, `record ProcessRunSpec(program: String, args: List<String>, stdinData: Bytes, timeoutMs: Int64)`, `must record ChildProcess`.
- **Functions:** `spawn(program, args: List<String>) -> Result<ChildProcess, ProcError>`, `tryWait(edit child) -> Result<Option<Int32>, ProcError>`, `wait(edit child, timeoutMs: Int64) -> Result<Int32, ProcError>`, `kill(edit child)`, `close(take child)`, `runCapture(spec: ProcessRunSpec) -> Result<RunOutput, ProcError>`, `runCaptureCapped(spec: ProcessRunSpec, maxOutputBytes: Int64) -> Result<RunOutput, ProcError>`.

### 13. `stdlib::crypto` & `stdlib::crypto::compat` — Native Post-Quantum Crypto (`effects [alloc]`)

- **Enums & linear handles:** `choice CryptoPolicy { PostQuantumStrict | HybridPreferred }`, `choice KemAlg { MlKem768 | MlKem1024 | X25519MlKem768 }`, `choice SigAlg { MlDsa65 | MlDsa87 | SlhDsa128s }`, `choice AeadAlg { ChaCha20Poly1305 | Aes256Gcm }`, `choice CryptoError { PolicyRejected | AuthFailed | InvalidKey | InvalidParam | RevokedKey | NoActiveKey | Internal }`, `choice KeyStatus { Active | Retired | Revoked }`, `must record EphemeralNonce`, `must record KeyRing`.
- **Typed input/output records:** `KemKeypair(publicKey: Bytes, secretKey: Secret<Bytes>)`, `KemEncap(ciphertext: Bytes, sharedSecret: Secret<Bytes>)`, `SigKeypair(publicKey: Bytes, secretKey: Secret<Bytes>)`, `SealedBox(nonce: Bytes, ciphertext: Bytes)`, `SealedEnvelope(version: UInt32, algId: UInt32, keyId: UInt64, nonce: Bytes, ciphertext: Bytes)`, `SignedEnvelope(version: UInt32, algId: UInt32, keyId: UInt64, payload: Bytes, signature: Bytes)`, `AeadSealInput(algorithm: AeadAlg, plaintext: Bytes, associatedData: Bytes)`, `AeadOpenInput(algorithm: AeadAlg, sealed: SealedBox, associatedData: Bytes)`, `SignRequest(algorithm: SigAlg, keyId: UInt64, payload: Bytes, context: Bytes)`, `VerifyEnvelopeRequest(algorithm: SigAlg, publicKey: Bytes, envelope: SignedEnvelope, context: Bytes)`, `SealInput(plaintext: Bytes, context: Bytes)`.
- **Primitives:** `randomBytes(n)`, `sha3_256(data)`, `sha3_512(data)`, `shake256(data, outLen)`, `blake3(data)`, `blake3Keyed(key: Secret<Bytes>, data)`, `constantTimeEq(a, b) -> Bool`, `secretEq(a: Secret<Bytes>, b: Secret<Bytes>) -> Bool`, `nonceNew() -> Result<EphemeralNonce, CryptoError>`, `nonceDiscard(take nonce)`, `aeadKeygen(alg) -> Result<Secret<Bytes>, CryptoError>`, `aeadSeal(key, take nonce, input: AeadSealInput) -> Result<SealedBox, CryptoError>`, `aeadOpen(key, input: AeadOpenInput) -> Result<Bytes, CryptoError>`.
- **KEM, signatures & KeyRing:** `kemKeygen(alg)`, `kemPublicKey(alg, secretKey)`, `kemEncapsulate(alg, publicKey)`, `kemDecapsulate(alg, secretKey, ciphertext)`; `sigKeygen(alg)`, `sigPublicKey(alg, secretKey)`, `signEnvelope(secretKey, request: SignRequest)`, `verifyEnvelope(request: VerifyEnvelopeRequest)`; `keyringNew(policy, alg) -> Result<KeyRing, CryptoError>`, `keyringRotate(edit ring) -> Result<UInt64, CryptoError>`, `keyringActiveId(edit ring)`, `keyringKeyStatus(edit ring, keyId)`, `keyringRetire(edit ring, keyId)`, `keyringRevoke(edit ring, keyId)`, `keyringSeal(edit ring, take nonce, input: SealInput) -> Result<SealedEnvelope, CryptoError>`, `keyringOpen(edit ring, envelope, context: Bytes) -> Result<Bytes, CryptoError>`, `keyringClose(take ring)`, `envelopeEncode(envelope) -> Bytes`, `envelopeDecode(wire) -> Result<SealedEnvelope, CryptoError>`.
- **Quarantined `stdlib::crypto::compat` (always returns `Err(CryptoError::PolicyRejected)` under `PostQuantumStrict`):** `record VerifyInput(publicKey: Bytes, message: Bytes, signature: Bytes)`; `ed25519Keygen(policy)`, `ed25519Sign(policy, secretKey, message)`, `ed25519Verify(policy, input: VerifyInput)`, `p256Keygen(policy)`, `p256Sign(policy, secretKey, message)`, `p256Verify(policy, input: VerifyInput)`, `p256Ecdh(policy, secretKey, peerPublicKey)`, `rsaPssVerify(policy, input: VerifyInput)`, `sha256(policy, data)`.

### 14. `stdlib::http` — HTTP/1.1 & PQ-First TLS 1.3 (`effects [alloc, io, net]`)

- **Types:** `choice TlsPolicy { PostQuantumStrict | HybridPreferred }`, `choice HttpError { InvalidUrl | ConnectFailed | TlsHandshakeFailed | PolicyRejected | Timeout | ProtocolError | BodyTooLarge | Io | InvalidArg }`, `record Header(name: String, value: String)`, `record TlsInfo(isTls: Bool, isPostQuantum: Bool, negotiatedGroup: String, cipherSuite: String)`, `record HttpResponse(status: Int32, headers: List<Header>, body: Bytes, tls: TlsInfo)`, `record HttpRequest(method: String, path: String, headers: List<Header>, body: Bytes, tls: TlsInfo)`, `record HttpClientConfig(policy: TlsPolicy, timeoutMs: Int64, maxBodyBytes: Int64, customCaPem: String)`, `record HttpRequestSpec(method: String, url: String, headers: List<Header>, body: Bytes)`, `record PostRequest(url: String, contentType: String, body: Bytes)`, `record TlsServerConfig(address: String, certPem: String, keyPem: String, policy: TlsPolicy)`, `record HttpReply(status: Int32, headers: List<Header>, body: Bytes)`, `must record HttpServer`, `must record HttpExchange(handle, method, path, headers, body, tls)`, `must record PendingRequest`.
- **Client & server:** `defaultConfig() -> HttpClientConfig` (pure), `request(config, spec: HttpRequestSpec)`, `get(config, url)`, `post(config, spec: PostRequest)`, `requestStart(config, spec) -> Result<PendingRequest, HttpError>`, `requestFinish(take pending) -> Result<HttpResponse, HttpError>`; `serverBind(addr)`, `serverBindTls(config: TlsServerConfig)`, `serverPort(edit server) -> Result<Int64, HttpError>`, `serverAccept(edit server, timeoutMs: Int64) -> Result<HttpExchange, HttpError>`, `respond(take exchange, reply: HttpReply)`, `exchangeClose(take ex)`, `serverClose(take server)`.

### 15. `stdlib::sqlite` — Bundled SQLite (`effects [io]` / `[alloc, io]`)

- **Types:** `choice SqlError { Sql | Busy | Constraint | NotFound | TypeMismatch | TxActive | InvalidArg | Io }`, `choice SqlValue { Null | Int(value: Int64) | Float(value: Float64) | Text(value: String) | Blob(value: List<UInt8>) }`, `record SqlRow(values: List<SqlValue>)`, `record SqlTable(columns: List<String>, rows: List<SqlRow>)`, `must record Connection`, `must record Transaction`.
- **Connections & transactions:** `open(path)`, `openReadOnly(path)`, `openMemory()` -> `Result<Connection, SqlError>`, `close(take conn)`; `exec(edit conn, sql, params: List<SqlValue>) -> Result<Int64, SqlError>`, `execSimple(edit conn, sql)`, `query(edit conn, sql, params) -> Result<SqlTable, SqlError>`, `lastInsertRowId(edit conn)`, `lastErrorMessage(edit conn)`; `begin(edit conn)` / `beginImmediate(edit conn) -> Result<Transaction, SqlError>`, `txExec(edit tx, sql, params)`, `txQuery(edit tx, sql, params)`, `commit(take tx)`, `rollback(take tx)`.
- **Table/value helpers (pure except `blobValue`/`blobBytes`/`asBlob` `alloc`):** `rowCount(t)`, `colCount(t)`, `cellAt(t, row, col)`, `isNull(v)`, `asInt(v)`, `asFloat(v)`, `asText(v)`, `blobValue(b: Bytes) -> SqlValue`, `asBlob(v) -> Result<Bytes, SqlError>`.

### 16. `stdlib::math` — Pure Integer, Fixed-Point Trig & Float Math (Zero-Alloc)

- **Int64 & Int32:** `minInt`, `maxInt`, `clampInt`, `absInt`, `signInt`, `isqrtInt`, `gcdInt`, `powInt`; `minI32`, `maxI32`, `clampI32`, `absI32`, `signI32`, `lerpI32(a, b, tQ8)`, `isqrtI32`.
- **Float64:** `minF64`, `maxF64`, `clampF64`, `absF64`, `lerpF64`.
- **Fixed-point trig & geometry (1024-step phase, Q15):** `sinQ15(phase)`, `cosQ15(phase)`, `atan2Phase(dy, dx)`, `hypotI32(dx, dy)`, `dist2I32(x0, y0, x1, y1)`.

### 17. `stdlib::gfx` — Pure 2D Software Rasterizer, Color & Bitmap Fonts (Zero-Alloc)

- **Types & color (`UInt32` RGBA):** `record Point2(x: Int32, y: Int32)`, `record Rect(x: Int32, y: Int32, w: Int32, h: Int32)`; `rgba`, `rgb`, `rgbaR`/`G`/`B`/`A`, `lerpColor`, `blendOver`, `scaleColor(c, factorQ8)`.
- **Geometry & raster (`edit pixels: Slice<UInt32>`):** `rectRight`, `rectBottom`, `rectContains`, `rectIntersects`, `rectClip`, `pointInCircle`, `pointInRoundedRect`; `clearPixels`, `getPixel`, `setPixel`, `blendPixel`, `fillRect`, `strokeRect`, `strokeRectThick`, `fillCircle`, `fillRoundedRect`, `drawLine`.
- **Bitmap fonts (3x5 & 5x7):** `foldUpperAscii`, `glyph3x5`/`glyph5x7`, `glyph3x5Pixel`/`glyph5x7Pixel`, `glyph3x5Width`/`Advance`, `textWidth3x5`, `glyph5x7Width`/`Advance`, `textWidth5x7`.

### 18. `stdlib::audio` — Pure Fixed-Point Oscillators, Envelopes & Mixing (Zero-Alloc)

- **Envelopes (Q10):** `record Adsr(attackSamples, decaySamples, sustainQ10, releaseSamples)`; `clampQ10`, `adsrHoldGainQ10(env, elapsed)`, `adsrGainQ10(env, elapsed, releaseAt)`, `applyGainQ10(sample, gainQ10)`, `expDecayQ10(envQ10, rateShift)`.
- **Oscillators & PCM16:** `wrapPhase`, `clampPcm16`, `sineQuarter`, `sineOsc`, `triOsc`, `sawOsc`, `squareOsc(phase, duty)`, `fmOsc(carrierPhase, modPhase, modIndex)`, `noiseNext`, `noiseSample`, `mixClamp`, `phaseStep(freqHz, sampleRate)`, `midiToHz(note)`.

---

## 4. Idiomatic v1.1.7 Patterns

### Canonical JSON + `for item in [...]` + UFCS

```sal
use stdlib::json

function buildTagPayload(service: String) returns String effects [alloc]
do
  var document = docNew()
  let rootId = document.addObject()
  let nameId = document.addString(service)
  document.objectSet(rootId, ObjectEntry(key: "service", valueId: nameId))

  let tagsId = document.addArray()
  for tag in ["verified", "pqc", "zero-gc"]
    let tagId = document.addString(tag)
    document.arrayPush(tagsId, tagId)
  end
  document.objectSet(rootId, ObjectEntry(key: "tags", valueId: tagsId))

  document.setRoot(rootId)
  let output = document.stringifyCanonical()
  docDrop(take document)
  return output
end
```

### Linear `must record` + `Secret<T>` Pattern (Always Close Before Returning)

```sal
use stdlib::crypto

function sealNote(note: String, context: String) returns Result<SealedEnvelope, CryptoError>
  effects [alloc]
do
  var ring = try keyringNew(CryptoPolicy::PostQuantumStrict, AeadAlg::ChaCha20Poly1305)
  let nonceResult = nonceNew()
  let sealed: Result<SealedEnvelope, CryptoError> = match nonceResult
    case Ok(nonce)
      ring.keyringSeal(take nonce, SealInput(plaintext: note.toBytes(), context: context.toBytes()))
    case Err(error)
      Err(error)
  end
  try keyringClose(take ring)
  return sealed
end
```

### SQLite Transaction Pattern (Explicit `commit(take tx)` / `rollback(take tx)`)

```sal
use stdlib::sqlite

function insertUser(edit conn: Connection, name: String) returns Result<Int64, SqlError>
  effects [alloc, io]
do
  var tx = try conn.beginImmediate()
  var params: List<SqlValue> = listNew()
  params.push(SqlValue::Text(value: name))
  let rows = tx.txExec("INSERT INTO users(name) VALUES (?1)", params)
  match rows
    case Ok(count)
      try commit(take tx)
      return Ok(count)
    case Err(error)
      let _ = rollback(take tx)
      return Err(error)
  end
end
```

---

## 5. Idiomatic SAL Rules & Common Pitfalls

1. **Never write `let mut`:** Use `var name = ...` for mutable locals and `let name = ...` for immutable bindings.
2. **Omit defaults:** Never write `effects none` on pure functions or `returns Unit` on void functions.
3. **Group >3 parameters into a typed `record`:** Follow Stdlib v1 (`ObjectEntry`, `SealInput`, `ProcessRunSpec`, `HttpRequestSpec`, `TlsServerConfig`) so every function stays at `<= 3` parameters.
4. **Use full English words:** Write `document`, `length`, `toBytes`, `outputPath` — avoid cryptic abbreviations (`doc`, `len`, `buf`, `cfg`, `str`).
5. **Respect MVS exclusivity in nested expressions:** Do not pass `document.buildChild()` inside `document.arrayPush(arrId, ...)` when both edit `document`; bind `let childId = document.buildChild()` on the preceding line first.
6. **Consume linear `must` handles on every path:** Capture fallible work in a local `Result`, close/commit/rollback the linear handle with `take`, then return the result.
7. **Keep `Secret<T>` out of sinks and equality:** Never pass `Secret<T>` to `log`, `io`, `net`, `==`, or `assertEq`; compare secrets exclusively with `stdlib::crypto::secretEq`.
8. **Format numbers before string interpolation:** `$"..."` and `+` accept only `String`; wrap numbers with `stdlib::text::formatInt64(...)` / `formatUInt64(...)`.
9. **Annotate bare `Err`/`None` expressions:** When assigning a `match`/`if` expression whose arm returns `Err(...)` or `None`, write the explicit type (`let sealed: Result<SealedEnvelope, CryptoError> = match ...`).
10. **Always verify before finishing:** Run `sal fmt --check`, `sal check --stdlib=stdlib`, and `sal test --stdlib=stdlib`. Keep `.sal` files `<= 450` lines and functions `<= 120` lines.
