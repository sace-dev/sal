<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL cheat sheet

Look up SAL syntax, types, and CLI commands. A `.sal` file is a text projection. Symbols carry identity and dependencies in [SalStore v1](SYMBOL_STORE_CONTRACT.md).

## Phase 0 · Syntax and effects

| Need | Syntax |
| --- | --- |
| Declare a symbol | `unit Cents: Int`, `record Account … end`, `must record Receipt … end`, `choice Outcome … end` |
| Define a function | `function total(read account: Account) returns Cents do … end` |
| Declare a host function | `extern function write(text: String) effects [io]` |
| Bind or assign | `let total = 0`, `let mut count: Int = 0`, `count = count + 1` |
| Branch or loop | `if … else if … else … end`, `while … end` |
| Match exhaustively | `match … case Applied(fee) … else … end` |
| Compare and combine | `==` `!=` `<` `<=` `>` `>=` · `and` `or` `not` |
| Work with bits | `&` `\|` `^` `~` `<<` `>>` on integer types. Use `and`, `or`, and `not` for `Bool`. `rotateLeft(x, n)` / `rotateRight(x, n)` trap unless `0 <= n < width`. `popCount(x)` counts the set bits of `x`'s own width as an `Int` (`popCount(-1 as Int8) == 8`). It never traps and compiles to one `CNT` / `POPCNT`. |
| Compute and convert | `+` `-` `*` `/` `%` where supported by the type · `value as Int8` · `20 Cents` |
| Declare effects | Omit the clause or use `effects none` for purity. Declare effects with `effects [alloc, io, log, net, hw, ffi]`. Printing builtins use `io`. |
| State contracts | Put Boolean `requires` and `ensures` clauses before `do`. Use `old(expression)` in `ensures` for the entry value. |
| Comment and name | `--` starts a line comment. Use complete words in `PascalCase` for types and variants and `camelCase` for other names. |

| Mode | At the call |
| --- | --- |
| `read` | Pass `value` for immutable access. This is the default. |
| `edit` | Pass `edit value` for exclusive mutable access to a writable place. |
| `take` | Pass `take value` to transfer ownership. The moved value is unavailable to the caller. |

## Phase 1.1 · Everyday syntax

| Need | Syntax |
| --- | --- |
| Declare a mutable local | `var count = 0` or `var count: Int = 0`. This is shorthand for `let mut`. |
| Skip `do` | `do` is optional before a function or `test` body. `function f() returns Int` can go straight to the body on the next line. |
| Loop over a range | `for index in 0..limit … end` runs `index` from `0` up to, but not including, `limit`. Both bounds share one integer type. `index` is immutable. |
| Leave a loop | `break` and `continue` inside `while` or `for`. They cannot abandon an unconsumed `must` value. |
| Branch to a value | `let sign = if x > 0`, then `1` / `else` / `-1` / `end`. `match` also works as a value. Each branch's last line is its value. Expression `if` needs `else`, and all branches share one type. Bare integers take the width of a typed sibling or the expected result, with range checks. |
| Return success without data | In a `Result<Unit, E>` context, `Ok()` means `Ok(Unit)`. Match with `case Ok(v)` (where `v` is `Unit`) and `case Err(e)`. |
| Compare integers | `min(a, b)` and `max(a, b)` are pure and never trap. Both operands and the result share one signed or unsigned integer type. |
| Build an array | `let xs = [1, 2, 3]` or `let ys: Array<UInt8, 2> = [250, 5]`. Literals need at least one element and the declared size. |
| Repeat one value | `var counts = [0; 128]` or `[blank; 8]` builds `Array<T, N>` from one value evaluated once. `N` is a positive integer literal of at most 65536. The value must be plain data, so `String`, `Bytes`, containers, `Own`, `must` values, and closures are rejected. Native code fills zero values with one `memset`. |
| Read or write an element | `arrayGet(xs, index)` and `arraySet(edit xs, index, value)`. Indices can be `Int`, `Int32`, or `UInt32`. Out-of-range access traps. The index and value are read before the store, so `arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)` is allowed for plain-data elements. |
| Update nested arrays | `arraySet(edit a[i], j, value)`, `arraySet(edit s.pages[p], off, value)` or `arraySet(edit rows[i].cells, j, value)`. Use a mutable plain-data root. Each outer index is checked before the next operand. Reads may overlap the destination, but nested edits of the root are forbidden. |
| Borrow a temporary array | `sliceGet(asSlice([1, 2, 3]), 0)` or `sum(asSlice(makeArr()))`. To keep the view in a binding, name the array first. |
| Edit disjoint fields | `move(edit bank.low, edit bank.high, 5)` is allowed. Overlapping paths such as `bank` and `bank.low` still conflict. `take` moves only whole variables. |
| Group names | `namespace bank.core … end`. Blocks nest. Refer to members from outside as `bank::core::open`, `bank::core::Account`, or `bank::core::Outcome::Applied`. |
| Hide a declaration | Prefix an item with `private` so only its namespace can use it. Items are `public` by default. |
| Write a test | `test "adds totals" … end`, with `assert(condition)` and `assertEq(actual, expected)` in the body. Tests take no arguments and are not callable. |

`namespace`, `public`, `private`, and `test` are keywords only at the start of a declaration. Elsewhere they work as ordinary names. Check target capabilities before exporting: backend support varies.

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
  let mut account = bank::Account(balance: 10)
  assertEq(bank::withdraw(edit account, 3), 5)
end
```

## Phase 0 · Types

| Type | Use |
| --- | --- |
| `Int` / `Int64` | Signed 64-bit integer with checked arithmetic. Also `Int8`, `Int16`, `Int32`, `UInt8`, `UInt16`, `UInt32`, `UInt64`. |
| `Decimal` | Exact base-10 arithmetic within the supported range. For example, `0.1 + 0.2 == 0.3` with `Decimal` operands. |
| `Float32`, `Float64` / `Float` | Binary floating point. `Float` means `Float64`. |
| `Bool`, `Unit` | `true` / `false` for conditions and an empty return value, respectively. |
| `String`, `Bytes`, `Array<Item, size>` | UTF-8 text, raw bytes, and fixed-size arrays. Support varies by target. |
| `unit Name: NumericType` | Distinct numeric units. Assignments and arithmetic must respect unit identity. |
| `Secret<Value>`, `must record` | Secret tracking at covered effectful sinks and resources that must be consumed or transferred exactly once. |

Phase 0 includes prototype collection and typed-outcome features. Phase 1 plans the standard `List<Item>`, `Map<Key, Value>`, `Set<Item>`, `Queue<Item>`, `Option<Value>`, and `Result<Value, Error>` APIs and generic functions. See the [spec](SPEC.md) for the boundary and the [roadmap](../ROADMAP.md) for phase status.

## Phase 0 · CLI

Run from the workspace with `cargo run -q -p sal-cli --` followed by a command.

`check`, `test`, `prove`, `emit` and `build` accept one or more files or directories (e.g. `sal check src/`, `sal build a.sal b.sal -o out.o`). `run` and `bench` take one file or directory. Each directory contributes its immediate `.sal` files. Write complete declarations in each file: SAL checks one symbol graph in canonical path order, with no file imports or folder namespaces. The default cache sits beside the first file in that order.

| Command | Result |
| --- | --- |
| `check projection.sal` | Parse and check the declarations. |
| `run projection.sal functionName [intArgs...]` | Call a supported integer entry point in the native JIT. |
| `bench projection.sal functionName [intArgs...]` | Time repeated native JIT calls. |
| `build --target native projection.sal -o program.o` | Write a native object file. |
| `build --target wasm projection.sal -o program.wasm` | Write a WebAssembly module. |
| `emit c`, `emit rust`, `emit swift`, `emit kotlin`, `emit js`, `emit st`, `emit wgsl`, each followed by `projection.sal` | Write the selected target source to stdout. WGSL accepts supported 32-bit types such as `Int32` and excludes `Int`. |

## Phase 0 · Try the CLI

Save this projection as `projection.sal`.

```sal
function addAmounts(left: Int, right: Int) returns Int do
  return left + right
end
```

Run `cargo run -q -p sal-cli -- run projection.sal addAmounts 20 22`. The result starts with `addAmounts([20, 22]) = 42`.

[Documentation hub](../README.md) · [Language specification](SPEC.md)
