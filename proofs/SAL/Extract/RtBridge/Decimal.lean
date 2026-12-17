import SAL.Extract.Rt
import SAL.Numeric.DecimalProofs
/-!
# `SalRt` decimals agree with `SAL.Numeric.Decimal`

`sal emit lean` extracts a SAL `Decimal` as the exact fixed-point integer `decFixed d`
(`mantissa * 10^(28 - scale)`, see `SAL.Extract.Rt.Decimal`). For decimals of scale at most 28
this view is faithful: it preserves and reflects `eqVal` and `leVal` (so the extracted `==`, `<`, …
are SAL's), every valid decimal passes `SalRt.decFits`, and whenever `SAL.Numeric.decAdd`,
`decSub` or `decMul` succeed their result is the extracted `+`, `-` or `SalRt.decMul` (and
`decNeg` is negation). So a property kernel-checked against extracted code is one of SAL.
-/
set_option autoImplicit false
namespace SalRt.Bridge
open SAL.Numeric

/-- The fixed-point integer a `Decimal` of scale at most 28 is extracted as. -/
def decFixed (d : Decimal) : Int := d.mantissa * (10 : Int) ^ (28 - d.scale)

theorem pow10_split {s : Nat} (h : s ≤ 28) :
    (10 : Int) ^ (28 - s) * (10 : Int) ^ s = 10000000000000000000000000000 := by
  rw [← Int.pow_add, Nat.sub_add_cancel h]; rfl

-- `eqVal` / `leVal` scaled by the positive `10^(28 - a.scale) * 10^(28 - b.scale)`.
theorem cross_scaled (a b : Decimal) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    a.mantissa * (10 : Int) ^ b.scale * ((10 : Int) ^ (28 - a.scale) * (10 : Int) ^ (28 - b.scale)) =
      decFixed a * 10000000000000000000000000000 ∧
    b.mantissa * (10 : Int) ^ a.scale * ((10 : Int) ^ (28 - a.scale) * (10 : Int) ^ (28 - b.scale)) =
      decFixed b * 10000000000000000000000000000 := by
  unfold decFixed; constructor
  · rw [← pow10_split hb]; grind
  · rw [← pow10_split ha]; grind

theorem scale_pos (a b : Decimal) : 0 < (10 : Int) ^ (28 - a.scale) * (10 : Int) ^ (28 - b.scale) := Int.mul_pos (pow10_pos _) (pow10_pos _)

/-- The extracted `==` is SAL's value equality. -/
theorem decFixed_eq_iff (a b : Decimal) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed a = decFixed b ↔ a.eqVal b := by
  obtain ⟨h1, h2⟩ := cross_scaled a b ha hb; have hk := scale_pos a b
  unfold Decimal.eqVal; constructor
  · intro h; apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hk); rw [h1, h2, h]
  · intro h; have := congrArg (· * ((10 : Int) ^ (28 - a.scale) * (10 : Int) ^ (28 - b.scale))) h
    simp only [h1, h2] at this; omega

/-- The extracted `<=` (so `<`, `>`, `>=`) is SAL's value order. -/
theorem decFixed_le_iff (a b : Decimal) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed a ≤ decFixed b ↔ a.leVal b := by
  obtain ⟨h1, h2⟩ := cross_scaled a b ha hb; have hk := scale_pos a b
  unfold Decimal.leVal; constructor
  · intro h; apply Int.le_of_mul_le_mul_right _ hk; rw [h1, h2]; omega
  · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk); rw [h1, h2] at this; omega

/-- Negation is exact. -/
theorem decNeg_fixed (a : Decimal) : decFixed (decNeg a) = -decFixed a := by
  simp only [decFixed, decNeg, Int.neg_mul]

theorem decFitsAt_mono (v : Int) (k : Nat) (hk : SalRt.decFitsAt v k = true) :
    ∀ n, k ≤ n → SalRt.decFitsAt v n = true
  | 0, h => by rw [Nat.le_zero.mp h] at hk; exact hk
  | n + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · simp only [SalRt.decFitsAt, decFitsAt_mono v k hk n (by omega), Bool.or_true]
    · rw [h] at hk; exact hk

/-- Every valid `Decimal` passes the extracted range check. -/
theorem decFits_of_valid {d : Decimal} (h : d.Valid) : SalRt.decFits (decFixed d) = true := by
  obtain ⟨⟨hlo, hhi⟩, hs⟩ := h
  have hc : (decMaxCoeff : Int) = 9999999999999999999999999999999999 := by decide
  rw [hc] at hlo hhi
  apply decFitsAt_mono _ (28 - d.scale) _ 28 (by omega)
  unfold decFixed
  cases hk : 28 - d.scale with
  | zero => simp only [SalRt.decFitsAt, Int.pow_zero, Int.mul_one]; exact decide_eq_true ⟨hlo, hhi⟩
  | succ k =>
    have e1 : d.mantissa * (10 : Int) ^ (k + 1) % (10 : Int) ^ (k + 1) = 0 := Int.mul_emod_left _ _
    have e2 : d.mantissa * (10 : Int) ^ (k + 1) / (10 : Int) ^ (k + 1) = d.mantissa := Int.mul_ediv_cancel _ (pow10_ne_zero _)
    rw [SalRt.decFitsAt, e1, e2]
    simp only [hlo, hhi, and_self, decide_true, Bool.true_or]

-- The exact-value equations of `SAL.Numeric` scaled to fixed point: every scale is at most 28, so
-- multiplying through by `10^(28 - s)` turns each `10^s` into the common `10^28`.
theorem fixed_add_core {am bm cm A B C A' B' C' P : Int} (ka : A' * A = P) (kb : B' * B = P)
    (kc : C' * C = P) (he : cm * (A * B) = (am * B + bm * A) * C) :
    cm * C' * (P * P) = (am * A' + bm * B') * (P * P) := by
  subst ka; grind
theorem fixed_sub_core {am bm cm A B C A' B' C' P : Int} (ka : A' * A = P) (kb : B' * B = P)
    (kc : C' * C = P) (he : cm * (A * B) = (am * B - bm * A) * C) :
    cm * C' * (P * P) = (am * A' - bm * B') * (P * P) := by
  subst ka; grind
theorem fixed_mul_core {am bm cm A B C A' B' C' P : Int} (ka : A' * A = P) (kb : B' * B = P)
    (kc : C' * C = P) (he : cm * (A * B) = am * bm * C) :
    cm * C' * P * P = am * A' * (bm * B') * P := by
  subst ka; grind

/-- When `SAL.Numeric.decAdd` succeeds, its result is the extracted `+`. -/
theorem decAdd_fixed {a b c : Decimal} (h : decAdd a b = .ok c) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed c = decFixed a + decFixed b := by
  obtain ⟨⟨_, hc⟩, he⟩ := decAdd_exact h
  unfold decFixed; refine Int.eq_of_mul_eq_mul_right (show (10000000000000000000000000000 * 10000000000000000000000000000 : Int) ≠ 0 by decide) ?_
  exact fixed_add_core (pow10_split ha) (pow10_split hb) (pow10_split (s := c.scale) hc) he

/-- When `SAL.Numeric.decSub` succeeds, its result is the extracted `-`. -/
theorem decSub_fixed {a b c : Decimal} (h : decSub a b = .ok c) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed c = decFixed a - decFixed b := by
  obtain ⟨⟨_, hc⟩, he⟩ := decSub_exact h
  unfold decFixed; refine Int.eq_of_mul_eq_mul_right (show (10000000000000000000000000000 * 10000000000000000000000000000 : Int) ≠ 0 by decide) ?_
  exact fixed_sub_core (pow10_split ha) (pow10_split hb) (pow10_split (s := c.scale) hc) he

/-- When `SAL.Numeric.decMul` succeeds, its result is the extracted `SalRt.decMul`. -/
theorem decMul_fixed {a b c : Decimal} (h : SAL.Numeric.decMul a b = .ok c) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed c = SalRt.decMul (decFixed a) (decFixed b) := by
  obtain ⟨⟨_, hc⟩, he⟩ := SAL.Numeric.decMul_exact h
  have hP : (10000000000000000000000000000 : Int) ≠ 0 := by decide
  have key : decFixed c * 10000000000000000000000000000 = decFixed a * decFixed b :=
    Int.eq_of_mul_eq_mul_right hP
      (fixed_mul_core (pow10_split ha) (pow10_split hb) (pow10_split (s := c.scale) hc) he)
  rw [SalRt.decMul, ← key, Int.mul_ediv_cancel _ hP]

end SalRt.Bridge
