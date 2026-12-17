// -*- mode: Bluespec; -*-
/// PLANTED BUG copy of `sal_itf_vault.qnt`: `withdraw` lost its balance check, so Quint finds
/// an `InvNoOverdraft` counterexample (`--invariant=InvAll`). Replayed with
/// `sal test --replay`, that trace diverges from the fixed SAL vault at the exact overdrawing
/// withdrawal, and drives SAL code with the same missing check into its `invSlotsNonNegative`
/// invariant violation (see `crates/sal-cli/tests/quint_itf_replay.rs`).
module sal_itf_vault_overdraft_bug {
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

  /// PLANTED BUG: the balance check is gone, so a withdrawal can overdraw its slot.
  action withdraw(slot: int, amount: int): bool = all {
    phase == Open,
    val ok = true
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
