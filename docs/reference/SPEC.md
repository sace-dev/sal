<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL language specification

Normative reference for SAL's symbol model, grammar, type system, ownership and aliasing rules, effects, specifications, and formal proof boundary. See [CHEATSHEET.md](CHEATSHEET.md) for quick lookup and [SYMBOL_STORE_CONTRACT.md](SYMBOL_STORE_CONTRACT.md) for symbol storage.

## Symbols, projections, and visibility

SAL is symbol-addressed: every top-level declaration carries stable identity (`sal:<namespace>:<qualified_name>`), a typed contract, and resolved dependency edges independent of file layout.

| Top-level item | Symbol namespace | Notes |
| --- | --- | --- |
| `unit`, `type` (refined alias), `record`, `must record`, `choice`, `interface` | `type` | Nominal types, refined bounded integers (`where`), algebraic sums, and method contracts. |
| `function`, `extern function` | `value` | Checked functions and typed host FFI boundaries. |
| `test` | `test` | Parameterless test bodies (`sal test`); always public, not callable. |
| `law` | `law` | Universally quantified specifications; always public, not callable. |

- **Namespaces and visibility.** Declarations may be nested inside `namespace a.b ... end` blocks and referenced from outside as `a::b::Name` (choice variants as `a::b::Choice::Variant` or `a::b::Variant`). Items are `public` by default; `private` restricts visibility to the declaring namespace and its nested sub-namespaces. `use a::b` (or `use a::b as alias`) is lexical and takes no visibility modifier.
- **Order-independent projections.** A `.sal` file is a text projection (`ordering_sensitive = false`). Declaration order has no semantic effect, and SAL has no file-path `import`, `mod`, header files, include paths, or file-private visibility; `use` imports logical namespaces into lexical scope.
- **Domain-agnostic core.** Host libraries supply UI, HMI, PLC, and cryptographic bindings over the same core. Planned host and cryptographic extensions are tracked in [FUTURE_ARCHITECTURE.md](../design/FUTURE_ARCHITECTURE.md).

## Lexical rules and grammar

- `--` begins a line comment. Indentation is non-significant, and blocks close with `end`.
- Canonical names use complete English words without underscores: `PascalCase` for types, units, and variants; `camelCase` for functions, locals, parameters, and fields.
- **`do` rules.** `do` is optional before a `function` or `test` body and **mandatory** before a closure literal body (`function(...) [returns T] [effects ...] do ... end`). Records, choices, interfaces, `if`, `while`, `for`, `match`, `namespace`, `law`, and `default` / `target(...)` override bodies open directly without `do`.
- **Punctuation.** Statement semicolons are outside the grammar (`;` is valid exclusively inside `[value; count]` repeat array literals). Braces are outside statement and expression grammar *except* inside `$"..."` interpolated strings, where `{expr}` interpolates an expression and `{{` / `}}` escape literal braces.
- **Contextual words.** `namespace`, `public`, `private`, `use`, `type`, `where`, `defer`, `in`, `implies`, `default`, `target`, `test`, `law`, `proof`, `auto`, `lean`, `tested`, `var`, `invariant`, `decreases`, `forall`, and `exists` are contextual and remain usable as ordinary identifiers elsewhere.
- **Expression-valued `if` and `match`.** Both work as statements or expressions. Expression `if` requires `else`; `match` must be exhaustive (all variants or a `case _` / `else` catch-all; open integer domains require a catch-all). Each arm's last statement yields its value, all arms unify to one type, and bare integer literals inherit a typed sibling's or expected result's width with compile-time range checks.
- **Bindings, construction, and literals.** `var` is shorthand for `let mut`. Records and payload variants are constructed with named fields and matched positionally. Record destructuring supports nested patterns (`let Outer(inner: Inner(x, y: _)) = take src`), moving a whole record variable into field bindings. Postfix `xs[i]` desugars to `arrayGet(xs, i)`. Integer literals accept decimal, hex (`0x...`), binary (`0b...`), and `_` separators; `Int128::MIN`, `Int128::MAX`, `UInt128::MIN`, and `UInt128::MAX` name 128-bit extrema.
- **Loops and `defer`.** `for x in start..end` iterates half-open integer ranges (`start <= x < end`, immutable `x`). `for x in collection` iterates `Array`, `Slice`, or `List` elements while immutably borrowing `collection` for the loop duration (mutating or moving `collection` inside the loop is rejected). `defer <stmt>` schedules cleanup to run in LIFO order on every exit from the enclosing block.

## Type system

| Type family | Normative semantics |
| --- | --- |
| `Int8`, `Int16`, `Int32`, `Int64` (`Int`), `Int128` | Checked signed fixed-width integers. Overflow, underflow, divide/remainder by zero, and `MIN / -1` or `MIN % -1` trap. |
| `UInt8`, `UInt16`, `UInt32`, `UInt64`, `UInt128` | Checked unsigned fixed-width integers. |
| `Float32`, `Float64` (`Float`) | IEEE binary floating point (`Float` aliases `Float64`); float `%` is forbidden. |
| `Decimal` | Exact base-10 arithmetic: up to 34 coefficient digits and scale ≤ 28; `+`, `-`, `*` check range and scale (`/` and `%` are forbidden). |
| `Bool`, `Unit`, `String`, `Bytes` | Booleans, empty unit type, UTF-8 text (`String + String` requires `alloc`), and raw byte buffers. |
| `unit Name: NumericType` | Nominal numeric wrapper (`expr Name` wraps; explicit `as` converts in both directions between unit and base, never `UnitA as UnitB`). Distinct units never mix. |
| `type Name = BaseInt [where <pred>]` | Refined bounded integer alias (e.g., `type Port = UInt16 where self >= 1 and self <= 65535`); optional `where` predicates propagate into checker, MIR guards, SMT, and Lean. |
| `Array<T, N>` | Fixed-size array with positive integer length `N`. |
| `Slice<T>`, `edit Slice<T>`, `StrSlice` | Non-escaping zero-copy borrowed views over `Array`, `List`, or `String`. |
| `Own<T>` | Heap-allocated owned CoW box (`own(v)` requires `alloc`; `unbox(b)` copies or `unbox(take x)` moves `T`). |
| `Option<T>`, `Result<T, E>` | Built-in sum types (`Some`/`None`, `Ok`/`Err`). In `Result<Unit, E>` context, `Ok()` means `Ok(Unit)`. |
| `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`, `Id<T>` | Deterministic heap collections (`Map`/`Set` ordered, `Queue` FIFO) and generational arena pools (`Pool<T>` / `Id<T>`). |
| `Fn(...)`, `FnOnce(...)` | Checked function/closure types carrying parameter modes, return type, and effect set. |

**Numeric casts, wrapping, and bit operations.** Explicit `as` performs checked conversion; arithmetic inside `(expr) as T` evaluates at its own operand width before converting. `Int128` and `UInt128` casts require integer operands. `wrappingAdd`, `wrappingSub`, and `wrappingMul` provide explicit modular two's-complement arithmetic on identical integer types without trapping. Bitwise `&`, `|`, `^`, `~`, `<<`, `>>`, `rotateLeft`, and `rotateRight` require fixed-width integers (never `Bool`, floats, `Decimal`, or units). Shift and rotate counts must match the operand's integer width or be `UInt32`; constant counts outside `0..bitWidth` are rejected statically and dynamic counts outside `0..bitWidth` trap. `popCount`, `leadingZeros`, `trailingZeros` (returning `Int`) and `min`/`max` (identical integer or integer-backed `unit` types) are pure and never trap.

**Container element and key rules.** Typed heap containers (`List`, `Queue`, `Map`, `Set`, `Pool`) reject linear `must` values, `Own<T>` boxes, `Pool`s, bare `Bytes`, non-escaping views (`Slice`/`StrSlice`), and elements exceeding the container slot limit; `Map` keys and `Set` elements must satisfy `Hash` (and `Eq`).

**Generics and nested destructuring.** `record`, `choice`, and `function` declarations accept Gleam-style lowercase opaque type parameters (`<a>`, `<a, b>`), explicit or inferred in order of first appearance in function signatures, and lower via monomorphization. Any function type parameter not physically contained in a `read` or `edit` parameter may instantiate to a linear `must` type and is checked linearly in the generic body. `let` record destructuring supports arbitrary nesting (`let Outer(a, inner: Inner(b, c: _)) = take src`).

**Method / UFCS resolution.** `receiver.method(args...)` (with `receiver: T`) resolves in 5 steps: (1) interface method if `T` is an interface, (2) `Fn`-typed record field call, (3) built-in type method, (4) nominal type-namespace UFCS (`N::method` for a record/choice/unit in `N`), (5) current-namespace (`caller_ns::method`) or root UFCS matching parameter 0. MVS receiver-mode rules are never relaxed: `edit` methods require a mutable place (`var` or `edit` param), and `take` methods reject implicit moves.

**FFI (`extern function`).** User `extern function` and `private extern function` declarations must declare `effects [ffi]` and use C-ABI-compatible parameter and return types. Names prefixed with `sal_std_` are reserved for `namespace stdlib.*`, where subsystem policy enforces effect budgets and permits `String`/`Bytes`/`Secret` handles. Names prefixed with `sal_rt_` are reserved for the runtime; only its allocation probes, releases, hash helpers and fiber calls (`effects [concurrent]`) may be declared, with their exact signatures.

**Target overrides.** Functions may declare one checked signature and contract with a portable `default` body (no `do` after `default`) plus optional `target(...)` override bodies across the 9 target keywords (`native`, `wasm`, `c`, `rust`, `swift`, `kotlin`, `js`, `wgsl`, `st`); every override is type-checked and proved against the same contract with zero preprocessor conditionals.

### Structural traits (`Eq`, `Ord`, `Hash`)

Structural equality (`==`, `!=`, `assertEq`), ordering (`<`, `<=`, `>`, `>=`), and hashing (`hash(x) -> UInt64`) are derived directly from type shape:

| Trait | Supported shapes | Exact exclusions |
| --- | --- | --- |
| `Eq` | Scalars, `String`, `Bytes`, `Decimal`, `StrSlice`, `Id<T>`, units, `Array`, concrete records/choices, `Option`, `Result`, `Own`. | `Secret<T>` (or any secret-bearing aggregate), linear `must` values, opaque type parameters, interfaces, `Fn`/`FnOnce`, `List`/`Map`/`Set`/`Queue`/`Pool`/`Slice`. |
| `Ord` | Lexicographic over `Eq` shapes (choice variants in declaration order, then fields; `None < Some`; `Ok < Err`); top-level scalar floats and float units retain IEEE `<`. | All `Eq` exclusions, plus `StrSlice`, `Id<T>`, and floats inside any aggregate (NaN breaks total order). |
| `Hash` | `Eq` shapes without floats or `Id<T>`. | All `Eq` exclusions, plus `Float`, `Float32`, `Float64` (top-level or nested; NaN/`-0.0`) and `Id<T>`. |

## Memory, aliasing, and mutable value semantics

1. **Parameter modes (`read` / `edit` / `take`).** SAL provides Mutable Value Semantics without a tracing garbage collector. `read` (default, the in-mode) grants immutable access; `edit` grants exclusive mutable access to a writable place; `take` transfers ownership of a whole variable, making it unavailable thereafter. Call-site modes must match parameter contracts.
2. **Disjoint field-path prefix rules.** Each argument of a call accesses a place path (`bank`, `bank.low`, ...). Two accesses conflict iff one path is a segment-prefix of (or equal to) the other and at least one access is `edit` or `take`. Disjoint sibling fields may be edited concurrently (`move(edit bank.low, edit bank.high, 5)`), while overlapping paths (`edit bank.low` with `read bank`, or `take bank` with `read bank.high`) are rejected. `take` moves only whole variables.
3. **Non-escaping slice and handle borrow rules.** `Slice<T>` and `StrSlice` never escape: they cannot be returned, stored in records/choices/arrays/containers, or captured by escaping closures. A `let` slice binding must borrow a named variable or field (`asSlice([1, 2, 3])` is valid only as a call-argument temporary). While any local view or call temporary borrows storage (including transitively via `subSlice`/`strSubSlice`, view copies, or handle alias closures), mutating (`edit`, assignment, `arraySet`, container mutators) or moving (`take`) that backing storage is rejected. Reassigning a mutable view retains earlier origins and requires new storage to outlive the view; branch-valued views cannot borrow branch-local bindings.
4. **CoW heap boxes (`Own<T>`).** `own(v)` allocates a reference-counted box (requires `alloc`); `unbox(b)` reads/copies `T`, whereas `unbox(take x)` moves `T` out without cloning when `x` is unshared. Copying an `Own<T>` place performs an O(1) CoW clone (retains refcount; requires `alloc` on place copy unless moved via `take`). Mutating through a shared box (`rc > 1`) triggers path-copy `make_unique`, while `rc == 1` updates in place; Wave 4B-2 `excl_cow` statically proves exclusive ownership (`rc == 1`) to elide uniqueness checks. `Own<T>` drops iteratively (preventing stack overflow on deep recursive structures) and forbids boxing non-escaping views (`Slice`/`StrSlice`), linear `must` values, `Pool`s, or closures.
5. **`[value; count]` plain-data restrictions.** `count` must be a positive integer literal of at most `65536`. `value` is evaluated once and must be plain data: `String`, `Bytes`, containers, `Own<T>`, linear `must` values, and closures are rejected.
6. **Nested `arraySet` evaluation order.** `arrayGet` and `arraySet` accept `Int`, `Int32`, or `UInt32` indices and trap out of bounds. `arraySet(edit xs, i, v)` evaluates the index and value before writing, allowing plain-data self-reads such as `arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)`. Nested updates (`arraySet(edit a[i], j, v)`, `arraySet(edit s.pages[p], off, v)`, `arraySet(edit rows[i].cells, j, v)`) require a mutable plain-data root, bounds-check each outer index before evaluating the next operand, permit overlapping reads, and forbid nested edits of the root.

## Effects, linearity, confidentiality, and closures

- **Effects.** Functions are pure by default (`effects none`). Recognized effects are `alloc`, `io`, `log`, `net`, `hw`, `ffi`, and `concurrent`. Callee effects must be a subset of the caller's declared budget.
- **Fibers.** `scope name do ... end`, `spawn(edit scope, take value) do ... end` and `select` (arms `recv`, `send`, `after`, `cancelled`, `closed`) need `concurrent` in the effects around them. `scope`, `spawn` and `select` stay ordinary names elsewhere. A `spawn` body returns `Unit`, owns what `take` gives it and only reads other outer bindings. Exactly one `select` arm runs. Stage 0 parses and checks these statements and rejects compiling them; `sal3` compiles them.
- **Linearity (`must`).** Every `must record`, aggregate containing a linear field, or `FnOnce` value must be consumed or transferred (`take`, `return`, or constructor sink) exactly once along every path. `break` and `continue` cannot abandon an unconsumed `must` value, and loops cannot consume an outer `must` binding.
- **Confidentiality (`Secret<T>`).** `Secret<T>` propagates structurally and via taint flow across closure bodies. The checker rejects secret flows to calls with `io`, `log`, `net`, `ffi`, or `hw` effects, to non-secret closure return values or outer `edit` captures, and to `==`, `assertEq`, `<`, or `hash`. Host `extern` functions must honor their declared boundary.
- **Closures and `may_suspend` polymorphism.** A closure captures each free outer local by the weakest mode its body needs: `take` when moved or linear `must`, `edit` when mutated, else `read`. Any `take` capture produces a linear single-use `FnOnce` (consumed on its first call; uncallable through a borrowed binding or field path). Closures capturing by `edit` or borrowing non-escaping views/closures cannot escape their scope, and no call argument may alias a closure's live `edit` captures. Higher-order calls instantiate effects as `sig(ho) ∪ sig(cb)`, propagating `may_suspend` (`io`, `net` or `concurrent`) polymorphically through callbacks.

## Specifications, contracts, laws, and runtime traps

- **Function contracts.** `requires` and `ensures` place pure Boolean clauses before a function body. In `ensures`, `result` binds the return value and `old(expr)` evaluates entry parameter state (never locals); `old(...)` snapshots are permitted `alloc` when cloning heap values. Pure spec contexts forbid moves, `edit` arguments, closures, `try`, and calls through callback parameters.
- **Loops and quantifiers.** `while` and `for` accept `invariant <Bool>` clauses at loop entry; `while` also accepts `decreases <Int>`. Bounded quantifiers `forall x in lo..hi => P` and `exists x in lo..hi => P` range over `lo <= x < hi`. `a implies b` is lowest-precedence, right-associative, and lowers to `(not a) or b`.
- **Laws.** `law name(params)` declares universally quantified properties over read-only parameters with `requires`, `let`, and at least one `ensures` clause, paired with `proof auto` (default Lean kernel tactic), `proof lean Module.Theorem` (companion Lean theorem), or `proof tested` (`sal test` property testing only).
- **Runtime traps (`TrapCode`).** Runtime failures trap fail-closed (`abort`, or `--fault=flag` in emitted C) with six canonical trap codes: `Overflow` (integer/decimal overflow, underflow, `MIN / -1`), `DivZero` (divide/remainder by zero), `Cast` (out-of-range numeric cast or shift/rotate count), `Contract` (violated `requires`/`ensures`/`invariant`), `Bounds` (out-of-bounds array/slice/container index), and `Assert` (failed `assert`/`assertEq`).
- **Proof-carrying check elision (`--proofs`).** Obligations proved via `sal prove --emit-facts` can elide proved runtime checks under `--proofs <facts>` with strict trust separation:
  - `--elide=smt` admits `SmtChecked` facts **only for contract clause elision**; body-check elision, `f$proved` clones, and `ProvedVariant` thinning require **`Certified` (Lean kernel / Tier 0) facts only**.
  - `requires` elision applies only to internal functions; exported `--entry` functions always keep their `requires` guards.
  - **Always preserved:** `assert`/`assertEq`, runtime error-flag checks, explicit overflow traps, exported `requires`, generic functions, and functions with stale FIR hashes. Passing `sal check` validates language semantics; backends remain final authority for target lowering limits.

## Formal proof scope

All Lean 4 proof suites compile with zero `sorry` and standard axioms only ([AxiomAudit.lean](../../proofs/SAL/AxiomAudit.lean), [VERIFIED_CORE_AND_SACE.md](../papers/VERIFIED_CORE_AND_SACE.md)). Bounded Quint models and [differential_conformance.rs](../../crates/sal-codegen/tests/differential_conformance.rs) provide complementary executable checks.

| Lean 4 suite | Mechanized guarantees |
| --- | --- |
| [CoreSoundness](../../proofs/SAL/CoreSoundness.lean), [Check](../../proofs/SAL/Check.lean) | Typing, effect budgets, pure determinism, `Secret` non-flow, linear conservation, checker soundness. |
| [MvsMemory](../../proofs/SAL/MvsMemory.lean) | Exclusive mutation, copy-on-write deep-copy equivalence, deterministic scope-exit deallocation. |
| [ChoiceAndArena](../../proofs/SAL/ChoiceAndArena.lean), [Numeric](../../proofs/SAL/Numeric.lean) | Exhaustive `choice` elimination, generational `Pool`/`Id` safety, exact `Decimal128`, checked integer widths. |
| [SaceLocality](../../proofs/SAL/SaceLocality.lean), [HotSwap](../../proofs/SAL/HotSwap.lean), [InterSymbolCalls](../../proofs/SAL/InterSymbolCalls.lean), [UnifiedSoundness](../../proofs/SAL/UnifiedSoundness.lean) | `O(1)` body-edit work set, direct-caller impact, reverse-index exactness, epoch-pinned contract-preserving hot-swap and rollback. |
| [CodegenRefinement](../../proofs/SAL/CodegenRefinement.lean) | Behavior-preserving erasure and lowering of the core calculus to WASM with caller-frame preservation. |
| [Phase1](../../proofs/SAL/Phase1.lean) | Closure capture exclusivity, linear conservation across cancellation (`CancelSafety`), `SuspendPoly`, `SymbolicRegions`, `CryptoSecret` scrub-on-drop and PQ non-downgrade. |
| [Prove](../../proofs/SAL/Prove.lean) | Tier 0 interval soundness, SMT VC and model-replay soundness, check-elision soundness, proof-cache soundness. |
| [Extract/RtBridge](../../proofs/SAL/Extract/RtBridge.lean), [Extract/Rt](../../proofs/SAL/Extract/Rt.lean) | Machine-checked semantics and bridge proofs for `sal emit lean` extracted integer, wide, slice, and sequence runtime operations. |

[Documentation hub](../README.md) · [Cheat sheet](CHEATSHEET.md) · [Symbol-store contract](SYMBOL_STORE_CONTRACT.md)
