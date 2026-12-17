import SAL.Extract.RtBridge.Core
import SAL.Extract.RtBridge.Decimal
/-!
# `SalRt` decimal checks: the converse direction

`SAL.Extract.RtBridge.Decimal` shows every valid `Decimal` passes `SalRt.decFits`; conversely every
value passing it is a valid `Decimal` (`valid_of_decFits`). A normal form equal in value to a valid
`Decimal` is itself valid (`norm_valid`), so `mkCheckedDec` succeeds on it, and it only ever fails
with an overflow (`mkCheckedDec_fault`). `check_bridge` turns these into the success/fault bridge
`SAL.Extract.RtBridge.DecimalIff` proves for `decAdd`, `decSub` and `decMul`.
-/
set_option autoImplicit false
namespace SalRt.Bridge
open SAL.Numeric

/-- A `SAL.Numeric` decimal result as the extracted fixed-point integer (or the extracted fault). -/
def liftDec : Except ArithError Decimal → Except SalFault Int
  | .ok d => .ok (decFixed d)
  | .error e => .error (faultOf e)

theorem coeff_int : (decMaxCoeff : Int) = 9999999999999999999999999999999999 := by decide

theorem decFitsAt_witness (v : Int) : ∀ n, n ≤ 28 → SalRt.decFitsAt v n = true →
    ∃ d : Decimal, d.Valid ∧ decFixed d = v
  | 0, _, h => by
    simp only [SalRt.decFitsAt, decide_eq_true_eq] at h
    exact ⟨⟨v, 28⟩, ⟨⟨by dsimp only; rw [coeff_int]; omega, by dsimp only; rw [coeff_int]; omega⟩, Nat.le_refl _⟩, by simp [decFixed]⟩
  | k + 1, hn, h => by
    simp only [SalRt.decFitsAt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hm, hlo, hhi⟩ | h
    · refine ⟨⟨v / 10 ^ (k + 1), 28 - (k + 1)⟩, ⟨⟨by dsimp only; rw [coeff_int]; omega, by dsimp only; rw [coeff_int]; omega⟩,
        show 28 - (k + 1) ≤ 28 by omega⟩, ?_⟩
      simp only [decFixed, show 28 - (28 - (k + 1)) = k + 1 by omega]
      exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm)
    · exact decFitsAt_witness v k (by omega) h

/-- Every value passing the extracted range check is a valid `Decimal`. -/
theorem valid_of_decFits {v : Int} (h : SalRt.decFits v = true) : ∃ d : Decimal, d.Valid ∧ decFixed d = v :=
  decFitsAt_witness v 28 (Nat.le_refl _) h

theorem normAux_shape : ∀ (s : Nat) (m : Int),
    (decNormalizeAux m s).scale = 0 ∨ (decNormalizeAux m s).mantissa % 10 ≠ 0
  | 0, _ => .inl rfl
  | s + 1, m => by
    unfold decNormalizeAux; split
    · exact normAux_shape s (m / 10)
    · rename_i h; exact .inr (by simpa using h)

/-- A normal form equal in value to a valid `Decimal` is valid: it has no trailing zero to strip. -/
theorem norm_valid {x d : Decimal} (hd : d.Valid) (h : d.eqVal x) : (decNormalize x).Valid := by
  have hn : (decNormalize x).scale = 0 ∨ (decNormalize x).mantissa % 10 ≠ 0 := by
    unfold decNormalize; split
    · exact .inl rfl
    · exact normAux_shape _ _
  have he := eqVal_trans h (eqVal_symm (decNormalize_eqVal x))
  generalize decNormalize x = n at hn he ⊢
  obtain ⟨⟨hlo, hhi⟩, hs⟩ := hd
  unfold Decimal.eqVal at he
  by_cases hle : n.scale ≤ d.scale
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [hj, Int.pow_add] at he
    have hdn : d.mantissa = n.mantissa * 10 ^ j :=
      Int.eq_of_mul_eq_mul_right (pow10_ne_zero n.scale) (by rw [he]; grind)
    have h1 : (1 : Int) ≤ 10 ^ j := pow10_pos j
    have hle' : n.scale ≤ decMaxScale := by unfold decMaxScale at hs ⊢; omega
    by_cases h0 : 0 ≤ n.mantissa
    · have := Int.mul_le_mul_of_nonneg_left h1 h0
      exact ⟨⟨by omega, by rw [Int.mul_one] at this; omega⟩, hle'⟩
    · have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge h0)) h1
      exact ⟨⟨by rw [Int.mul_one] at this; omega, by omega⟩, hle'⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le hle)
    rw [hj, Int.pow_add, Int.pow_succ] at he
    have hnd : n.mantissa = d.mantissa * 10 ^ j * 10 :=
      Int.eq_of_mul_eq_mul_right (pow10_ne_zero d.scale) (by rw [← he]; grind)
    rcases hn with hn | hn
    · omega
    · exact absurd (by rw [hnd]; exact Int.mul_emod_left _ _) hn

theorem mkCheckedDec_of_valid {m : Int} {s : Nat} {d : Decimal} (hd : d.Valid) (h : d.eqVal ⟨m, s⟩) :
    ∃ c, mkCheckedDec m s = .ok c := by
  obtain ⟨hr, hs⟩ := norm_valid hd h
  refine ⟨decNormalize ⟨m, s⟩, ?_⟩; unfold mkCheckedDec; dsimp only
  simp [Nat.not_lt_of_le hs, (inDecRangeBool_iff _).mpr hr]

theorem mkCheckedDec_fault {m : Int} {s : Nat} {e : ArithError} (h : mkCheckedDec m s = .error e) :
    faultOf e = .overflow := by
  unfold mkCheckedDec at h; dsimp only at h; split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

/-- An extracted check `ok` guarding the value `v` (else `overflow`) is `liftDec r` when `ok` holds
exactly when `r` succeeds, success yields `v` and every `r` error is an overflow. -/
theorem check_bridge {r : Except ArithError Decimal} {ok : Bool} {v : Int} (hiff : (∃ c, r = .ok c) ↔ ok = true)
    (hv : ∀ c, r = .ok c → decFixed c = v) (hf : ∀ e, r = .error e → faultOf e = .overflow) :
    (if ok then .ok v else .error .overflow : Except SalFault Int) = liftDec r := by
  cases h : r with
  | ok c => simp [hiff.mp ⟨c, h⟩, liftDec, hv c h]
  | error e =>
    have : ok = false := by cases hk : ok; rfl; obtain ⟨c, hc⟩ := hiff.mpr hk; rw [h] at hc; cases hc
    simp [this, liftDec, hf e h]

end SalRt.Bridge
