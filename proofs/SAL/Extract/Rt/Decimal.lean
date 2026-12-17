import SAL.Extract.Rt.LeadingWidth
/-!
# `SalRt` decimals: `Decimal128` as an exact fixed-point integer

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). A SAL `Decimal`
(`SAL.Numeric.Decimal`: a mantissa of at most 34 digits and a scale of at most 28) is extracted as
the exact integer `v = mantissa * 10^(28 - scale)` (an `Int`). Comparisons compare `v`; `+`, `-` and
negation are exact; `*` is `v_a * v_b / 10^28`; and `decFits v` holds exactly when `v` is a
`Decimal128`. It is the `AddOverflow` / `SubOverflow` / `MulOverflow` check of `FIR` 3.1.
`SAL.Extract.RtBridge.Decimal` proves these agree with `SAL.Numeric.decAdd`, `decSub`, `decMul`
and `decNeg`.
-/
set_option autoImplicit false

namespace SalRt

/-- `v` has a `Decimal128` normal form of scale at least `28 - n`: some `k ≤ n` with `10^k ∣ v`
and `|v / 10^k| ≤ 10^34 - 1` (at most 34 digits at scale `28 - k`). -/
def decFitsAt (v : Int) : Nat → Bool
  | 0 => decide (-9999999999999999999999999999999999 ≤ v ∧ v ≤ 9999999999999999999999999999999999)
  | k + 1 => decide (v % 10 ^ (k + 1) = 0 ∧ -9999999999999999999999999999999999 ≤ v / 10 ^ (k + 1) ∧
      v / 10 ^ (k + 1) ≤ 9999999999999999999999999999999999) || decFitsAt v k

/-- `v` is a `Decimal128`: the `FIR` check of `Decimal` `+` and `-`. -/
def decFits (v : Int) : Bool := decFitsAt v 28

/-- `Decimal` `*` (exact whenever `decMulOk` holds). -/
def decMul (a b : Int) : Int := a * b / 10000000000000000000000000000

/-- `Decimal` `*` yields a `Decimal128`: a scale of at most 28, then at most 34 digits. -/
def decMulOk (a b : Int) : Bool :=
  decide (a * b % 10000000000000000000000000000 = 0) && decFits (a * b / 10000000000000000000000000000)

/-- An integer as a `Decimal` (exact). -/
def decOfInt (n : Int) : Int := n * 10000000000000000000000000000

theorem decFitsAt_of_small (v : Int)
    (h : -9999999999999999999999999999999999 ≤ v ∧ v ≤ 9999999999999999999999999999999999) :
    ∀ n, decFitsAt v n = true
  | 0 => by simp only [decFitsAt]; exact decide_eq_true h
  | k + 1 => by simp only [decFitsAt, decFitsAt_of_small v h k, Bool.or_true]

/-- A value of at most 34 digits at scale 28 is a `Decimal128`. -/
theorem decFits_small {v : Int} (h1 : -9999999999999999999999999999999999 ≤ v)
    (h2 : v ≤ 9999999999999999999999999999999999) : decFits v = true :=
  decFitsAt_of_small v ⟨h1, h2⟩ 28

/-- A product whose fixed-point value is an integer of at most 34 digits is a `Decimal128`. -/
theorem decMulOk_small {a b : Int} (h0 : a * b % 10000000000000000000000000000 = 0)
    (h1 : -9999999999999999999999999999999999 ≤ a * b / 10000000000000000000000000000)
    (h2 : a * b / 10000000000000000000000000000 ≤ 9999999999999999999999999999999999) : decMulOk a b = true := by
  simp only [decMulOk, decFits_small h1 h2, h0, decide_true, Bool.and_self]

/-- A `Decimal` product passing `decMulOk` is exact: no digit is lost below scale 28. -/
theorem decMul_exact {a b : Int} (h : decMulOk a b = true) : decMul a b * 10000000000000000000000000000 = a * b := by
  simp only [decMulOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.1)

/-- An extracted conjunction (`if c then b else false`) holds exactly when both conjuncts do;
`sal_dec` splits `requires` hypotheses with it. -/
theorem decIteTrue {c : Prop} [Decidable c] (b : Bool) : ((if c then b else false) = true) = (c ∧ b = true) := by
  by_cases h : c <;> simp [h]

theorem decFits_zero : decFits 0 = true := decFits_small (by decide) (by decide)

/-- `Decimal` `*` and its check are symmetric, like `SAL.Numeric.decMul_comm`. -/
theorem decMul_comm (a b : Int) : decMul a b = decMul b a := by simp only [decMul, Int.mul_comm]
theorem decMulOk_comm (a b : Int) : decMulOk a b = decMulOk b a := by simp only [decMulOk, Int.mul_comm]

/-- Integer-to-`Decimal` conversion is additive. -/
theorem decOfInt_add (m n : Int) : decOfInt (m + n) = decOfInt m + decOfInt n := by simp only [decOfInt, Int.add_mul]

end SalRt

-- `Decimal` checks: widen machine-integer facts to `Int`, then rewrite every `decFits` /
-- `decMulOk` whose operand `omega` bounds to 34 digits at scale 28 to `true` (a `sal_ok` closer).
macro "sal_dec" : tactic => `(tactic| (
  (try simp only [SalRt.decOfInt, SalRt.decMul, SalRt.valI8, SalRt.valI16, SalRt.valI32, SalRt.valI64, SalRt.valU8,
    SalRt.valU16, SalRt.valU32, SalRt.valU64, Int8.le_iff_toInt_le, Int8.lt_iff_toInt_lt, Int16.le_iff_toInt_le,
    Int16.lt_iff_toInt_lt, Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt,
    Int8.toInt_ofNat, Int16.toInt_ofNat, Int32.toInt_ofNat, Int64.toInt_ofNat, Int8.size, Int16.size, Int32.size,
    Int64.size, Nat.reducePow, Int.reduceBmod, Int.cast_ofNat_Int, SalRt.decIteTrue, decide_eq_true_eq, ge_iff_le,
    gt_iff_lt] at *)
  (try simp (disch := omega) only [SalRt.decFits_small, SalRt.decMulOk_small, Bool.true_eq_false, Bool.false_eq_true,
    not_true_eq_false, and_true, true_and] at *)
  all_goals omega))
