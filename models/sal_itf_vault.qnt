// -*- mode: Bluespec; -*-
/// Wave 5B ITF replay: an escrow vault state machine mirrored one-to-one by the SAL program
/// `VAULT` in `crates/sal-cli/tests/quint_itf_replay.rs`. `quint run --mbt --out-itf` traces of
/// this model replay through the JIT-compiled SAL code with
/// `sal test --replay <trace.itf.json> vault.sal` (zero model-vs-code drift).
///
/// `InvTotalFitsInt32` is the width obligation of the planted `Int32` bug: SAL code that stores
/// `total` in an `Int32` must trap with an overflow at the exact deposit where Quint's
/// counterexample (`--invariant=InvTotalFitsInt32`) crosses 2^31 - 1.
module sal_itf_vault {
  type Phase = Open | Locked(int) | Closed

  var total: int
  var deposits: int
  var phase: Phase
  var slots: List[int]
  var sealed: bool
  var owner: str

  pure val INT32_MAX = 2147483647
  pure val AMOUNTS = Set(3, 4, 5, 9, 1500000000)

  action init = all {
    total' = 0,
    deposits' = 0,
    phase' = Open,
    slots' = [0, 0, 0],
    sealed' = false,
    owner' = "escrow",
  }

  action deposit(slot: int, amount: int): bool = all {
    phase == Open,
    total' = total + amount,
    deposits' = deposits + 1,
    slots' = slots.replaceAt(slot, slots[slot] + amount),
    phase' = phase,
    sealed' = sealed,
    owner' = owner,
  }

  /// A withdrawal larger than the slot's balance is refused (a no-op step).
  action withdraw(slot: int, amount: int): bool = all {
    phase == Open,
    val ok = amount <= slots[slot]
    all {
      total' = if (ok) total - amount else total,
      slots' = if (ok) slots.replaceAt(slot, slots[slot] - amount) else slots,
    },
    deposits' = deposits,
    phase' = phase,
    sealed' = sealed,
    owner' = owner,
  }

  action lock(who: int): bool = all {
    phase == Open,
    phase' = Locked(who),
    sealed' = true,
    total' = total,
    deposits' = deposits,
    slots' = slots,
    owner' = owner,
  }

  action step = {
    nondet slot = 0.to(2).oneOf()
    nondet amount = AMOUNTS.oneOf()
    nondet who = 0.to(9).oneOf()
    any {
      deposit(slot, amount),
      withdraw(slot, amount),
      lock(who),
    }
  }

  val InvNoOverdraft = slots.foldl(true, (acc, s) => acc and s >= 0)
  val InvTotalMatchesSlots = total == slots.foldl(0, (acc, s) => acc + s)
  val InvTotalFitsInt32 = total <= INT32_MAX
  val InvAll = InvNoOverdraft and InvTotalMatchesSlots
}
