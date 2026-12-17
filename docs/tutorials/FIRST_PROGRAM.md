<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Write your first SAL program

In about five minutes, write a zero-GC ledger in SAL, test and formally prove its balance-conservation contract, run it in the native JIT, and build it for WebAssembly and optimized native code. Start in the SAL repository root with Rust 1.96 or later (allow extra time for the first Cargo build).

## 1. Write the ledger

Save this complete projection as `ledger.sal`.

```sal
unit Cents: Int

record Account
  balance: Cents
end

function transfer(edit source: Account, edit destination: Account, amount: Cents) returns Bool
  effects none
  requires source.balance >= 0 Cents and source.balance <= 1000000000 Cents
  requires destination.balance >= 0 Cents and destination.balance <= 1000000000 Cents
  requires amount <= 1000000000 Cents
  ensures source.balance + destination.balance == old(source.balance) + old(destination.balance)
do
  if amount <= 0 Cents or source.balance < amount
    return false
  end
  source.balance = source.balance - amount
  destination.balance = destination.balance + amount
  return true
end

function transferDemo() returns Int
  effects none
do
  var checking = Account(balance: 1000 Cents)
  var savings = Account(balance: 10 Cents)
  if transfer(edit checking, edit savings, 250 Cents)
    if checking.balance == 750 Cents and savings.balance == 260 Cents
      return 1
    end
  end
  return 0
end
```

`Cents` is a nominal unit backed by `Int`, so amounts never mix silently with untagged integers or other units. The two `edit` parameters enforce exclusive mutable access (Mutable Value Semantics) so `source` and `destination` cannot alias. `effects none` guarantees zero ambient I/O or heap allocation, and `requires` / `ensures` state the checked contract with `old(...)` capturing entry values.

## 2. Check and run it

```bash
cargo run -p sal-cli -- check ledger.sal
cargo run -p sal-cli -- run ledger.sal transferDemo
```

The checker verifies types, nominal units, MVS exclusivity, effects, and linearity and reports `4 symbol(s) verified`. The Cranelift JIT executes `transferDemo` natively and prints `transferDemo([]) = 1` before its timing line.

## 3. Test and prove the contract

Append a helper, a unit `test`, and a universal `law` to `ledger.sal`:

```sal
function totalAfterTransfer(src: Int, dst: Int, amount: Int) returns Int
  effects none
  requires src >= 0 and src <= 1000000000
  requires dst >= 0 and dst <= 1000000000
  requires amount <= 1000000000
  ensures result == src + dst
do
  var checking = Account(balance: src Cents)
  var savings = Account(balance: dst Cents)
  if transfer(edit checking, edit savings, amount Cents)
    return (checking.balance + savings.balance) as Int
  end
  return (checking.balance + savings.balance) as Int
end

test "transfer moves 250 cents"
  assertEq(transferDemo(), 1)
  assertEq(totalAfterTransfer(1000, 10, 250), 1010)
  assertEq(totalAfterTransfer(100, 10, 250), 110)
end

law transferConservesTotal(src: UInt16, dst: UInt16, amount: UInt16)
  let total = totalAfterTransfer(src as Int, dst as Int, amount as Int)
  ensures total == (src as Int) + (dst as Int)
end
```

Run the unit test and property-based law harness, then discharge every overflow, contract, and law obligation formally:

```bash
cargo run -p sal-cli -- test ledger.sal
cargo run -p sal-cli -- prove ledger.sal
```

`sal test` executes `test` blocks on the native JIT and tests `transferConservesTotal` over 1,000 boundary-biased inputs. `sal prove` proves the obligations mathematically via Tier 0 and any installed SMT solvers (`bitwuzla` / `z3`); pass `--lean` to upgrade proofs to the Lean 4.36 kernel.

## 4. Build for WebAssembly or native

```bash
cargo run -p sal-cli -- build --target wasm ledger.sal -o ledger.wasm
```

Look for `ledger.wasm` and its JS loader `ledger.wasm.mjs` (or pass `--target web` to emit a self-contained browser bundle). For an LLVM `-O3` native object (and optional proof-carrying check elision with `--proofs`), run:

```bash
cargo run -p sal-cli -- build --release ledger.sal -o ledger.o
```

[Prove and test SAL](../guides/PROVING_AND_TESTING.md) · [Build for another target](../guides/MULTI_TARGET.md) · [Syntax cheat sheet](../reference/CHEATSHEET.md)
