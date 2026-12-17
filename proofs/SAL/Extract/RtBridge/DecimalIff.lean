import SAL.Extract.RtBridge.DecimalConverse
/-!
# `SalRt` decimal checks hold exactly when `SAL.Numeric` succeeds

For valid operands the extracted checks `decFits (a + b)`, `decFits (a - b)` and `decMulOk a b`
hold exactly when `SAL.Numeric.decAdd`, `decSub` and `decMul` succeed (`decAdd_ok_iff` …). So
extracted `Decimal` code faults (`overflow`) exactly where SAL does and otherwise yields SAL's
value (`decAdd_bridge` … `decMul_bridge`, the `Decimal` analogue of `range_bridge`).
-/
set_option autoImplicit false
namespace SalRt.Bridge
open SAL.Numeric

theorem decFixed_mk (m : Int) (s : Nat) : decFixed ⟨m, s⟩ = m * (10 : Int) ^ (28 - s) := rfl

theorem align_fixed (x : Decimal) {s : Nat} (h1 : x.scale ≤ s) (h2 : s ≤ 28) :
    alignMantissa x s * (10 : Int) ^ (28 - s) = decFixed x := by
  unfold alignMantissa decFixed; rw [Int.mul_assoc, ← Int.pow_add]; congr 2; omega

/-- The aligned sum / difference `decAdd` / `decSub` normalize, as a fixed-point value. -/
theorem align_add (a b : Decimal) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed ⟨alignMantissa a (max a.scale b.scale) + alignMantissa b (max a.scale b.scale), max a.scale b.scale⟩ =
      decFixed a + decFixed b := by
  rw [decFixed_mk, Int.add_mul, align_fixed a (Nat.le_max_left _ _) (Nat.max_le.mpr ⟨ha, hb⟩),
    align_fixed b (Nat.le_max_right _ _) (Nat.max_le.mpr ⟨ha, hb⟩)]
theorem align_sub (a b : Decimal) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed ⟨alignMantissa a (max a.scale b.scale) - alignMantissa b (max a.scale b.scale), max a.scale b.scale⟩ =
      decFixed a - decFixed b := by
  rw [decFixed_mk, Int.sub_mul, align_fixed a (Nat.le_max_left _ _) (Nat.max_le.mpr ⟨ha, hb⟩),
    align_fixed b (Nat.le_max_right _ _) (Nat.max_le.mpr ⟨ha, hb⟩)]

/-- The extracted `+` check holds exactly when `SAL.Numeric.decAdd` succeeds. -/
theorem decAdd_ok_iff {a b : Decimal} (ha : a.Valid) (hb : b.Valid) :
    (∃ c, decAdd a b = .ok c) ↔ SalRt.decFits (decFixed a + decFixed b) = true := by
  refine ⟨fun ⟨c, h⟩ => decAdd_fixed h ha.2 hb.2 ▸ decFits_of_valid (decAdd_exact h).1, fun h => ?_⟩
  obtain ⟨d, hd, hv⟩ := valid_of_decFits h
  exact mkCheckedDec_of_valid hd ((decFixed_eq_iff _ _ hd.2 (Nat.max_le.mpr ⟨ha.2, hb.2⟩)).mp (by rw [hv, align_add a b ha.2 hb.2]))

/-- The extracted `-` check holds exactly when `SAL.Numeric.decSub` succeeds. -/
theorem decSub_ok_iff {a b : Decimal} (ha : a.Valid) (hb : b.Valid) :
    (∃ c, decSub a b = .ok c) ↔ SalRt.decFits (decFixed a - decFixed b) = true := by
  refine ⟨fun ⟨c, h⟩ => decSub_fixed h ha.2 hb.2 ▸ decFits_of_valid (decSub_exact h).1, fun h => ?_⟩
  obtain ⟨d, hd, hv⟩ := valid_of_decFits h
  exact mkCheckedDec_of_valid hd ((decFixed_eq_iff _ _ hd.2 (Nat.max_le.mpr ⟨ha.2, hb.2⟩)).mp (by rw [hv, align_sub a b ha.2 hb.2]))

theorem fixed_mul_rev {am bm cm A B C A' B' C' P : Int} (ka : A' * A = P) (kb : B' * B = P) (kc : C' * C = P)
    (hz : A' * B' * C' ≠ 0) (h : cm * C' * P = am * A' * (bm * B')) : cm * (A * B) = am * bm * C := by
  refine Int.eq_of_mul_eq_mul_right hz ?_; subst ka; grind

theorem decMul_scaled {a b c : Decimal} (h : SAL.Numeric.decMul a b = .ok c) (ha : a.scale ≤ 28) (hb : b.scale ≤ 28) :
    decFixed c * 10000000000000000000000000000 = decFixed a * decFixed b := by
  obtain ⟨⟨_, hc⟩, he⟩ := SAL.Numeric.decMul_exact h
  exact Int.eq_of_mul_eq_mul_right (by decide) (fixed_mul_core (pow10_split ha) (pow10_split hb) (pow10_split (s := c.scale) hc) he)

/-- The extracted `*` check `SalRt.decMulOk` holds exactly when `SAL.Numeric.decMul` succeeds. -/
theorem decMul_ok_iff {a b : Decimal} (ha : a.Valid) (hb : b.Valid) :
    (∃ c, SAL.Numeric.decMul a b = .ok c) ↔ SalRt.decMulOk (decFixed a) (decFixed b) = true := by
  have hP : (10000000000000000000000000000 : Int) ≠ 0 := by decide
  constructor
  · rintro ⟨c, h⟩
    rw [SalRt.decMulOk, ← decMul_scaled h ha.2 hb.2, Int.mul_emod_left, Int.mul_ediv_cancel _ hP,
      decFits_of_valid (SAL.Numeric.decMul_exact h).1]; rfl
  · intro h
    simp only [SalRt.decMulOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, hv⟩ := valid_of_decFits h.2
    have hk : decFixed d * 10000000000000000000000000000 = decFixed a * decFixed b := by
      rw [hv]; exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.1)
    refine mkCheckedDec_of_valid hd ?_
    unfold Decimal.eqVal decFixed at *; dsimp only; rw [Int.pow_add]
    exact fixed_mul_rev (pow10_split ha.2) (pow10_split hb.2) (pow10_split (s := d.scale) hd.2)
      (Int.mul_ne_zero (Int.mul_ne_zero (pow10_ne_zero _) (pow10_ne_zero _)) (pow10_ne_zero _)) (by rw [hk])

/-- Extracted `a + b` under its check (else `overflow`) is `SAL.Numeric.decAdd`. -/
theorem decAdd_bridge {a b : Decimal} (ha : a.Valid) (hb : b.Valid) :
    (if SalRt.decFits (decFixed a + decFixed b) then .ok (decFixed a + decFixed b) else .error .overflow :
      Except SalFault Int) = liftDec (decAdd a b) :=
  check_bridge (decAdd_ok_iff ha hb) (fun _ h => decAdd_fixed h ha.2 hb.2) (fun _ h => mkCheckedDec_fault h)

/-- Extracted `a - b` under its check (else `overflow`) is `SAL.Numeric.decSub`. -/
theorem decSub_bridge {a b : Decimal} (ha : a.Valid) (hb : b.Valid) :
    (if SalRt.decFits (decFixed a - decFixed b) then .ok (decFixed a - decFixed b) else .error .overflow :
      Except SalFault Int) = liftDec (decSub a b) :=
  check_bridge (decSub_ok_iff ha hb) (fun _ h => decSub_fixed h ha.2 hb.2) (fun _ h => mkCheckedDec_fault h)

/-- Extracted `SalRt.decMul a b` under `SalRt.decMulOk` (else `overflow`) is `SAL.Numeric.decMul`. -/
theorem decMul_bridge {a b : Decimal} (ha : a.Valid) (hb : b.Valid) :
    (if SalRt.decMulOk (decFixed a) (decFixed b) then .ok (SalRt.decMul (decFixed a) (decFixed b)) else .error .overflow :
      Except SalFault Int) = liftDec (SAL.Numeric.decMul a b) :=
  check_bridge (decMul_ok_iff ha hb) (fun _ h => decMul_fixed h ha.2 hb.2) (fun _ h => mkCheckedDec_fault h)

end SalRt.Bridge
