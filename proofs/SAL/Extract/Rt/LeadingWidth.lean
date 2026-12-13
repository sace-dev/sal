import SAL.Extract.Rt.CastSigned
import SAL.Extract.Rt.CastUnsigned

/-! Kernel bridges for the leading-zero scan and checked width arithmetic. -/
set_option autoImplicit false

namespace SalRt

-- The scan stops at the highest set bit. Carry the zero upper suffix
-- through the induction so the result covers the all-zero input as well.
theorem leadingWidth (n bits : Nat) (h : n >>> bits = 0) :
    let z := countZeros true bits n
    z ≤ bits ∧ n >>> (bits - z) = 0 ∧ (z < bits → n >>> (bits - z - 1) = 1) := by
  induction bits with
  | zero =>
    simp [countZeros] at *
    exact h
  | succ k ih =>
    rw [Nat.shiftRight_succ] at h
    simp only [countZeros, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq,
      ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
    split
    · simp [Nat.shiftRight_succ, h]; omega
    · have hk : n >>> k = 0 := by omega
      specialize ih hk
      rw [show k + 1 - (1 + countZeros true k n) = k - countZeros true k n by omega]
      exact ⟨by omega, ih.2.1, fun _ => ih.2.2 (by omega)⟩

-- Keep the two boundary guards: UInt64 shifts reduce their count modulo 64.
theorem leadingWidth64 (x : UInt64) :
    let z := Int64.ofNat (countZeros true 64 x.toBitVec.toNat)
    let r := cvtI64U32 (64 - z)
    subOkI64 64 z = true ∧ inRangeU32 (valI64 (64 - z)) = true ∧ r ≤ 64 ∧
    (r ≠ 64 → countOk 64 (valU64 (cvtU32U64 r)) = true ∧ x >>> cvtU32U64 r = 0) ∧
    (r ≠ 0 → subOkU32 r 1 = true ∧ countOk 64 (valU64 (cvtU32U64 (r - 1))) = true ∧
      x >>> cvtU32U64 (r - 1) = 1) := by
  have upper : x.toNat >>> 64 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt x.toNat_lt
  obtain ⟨bound, above, top⟩ := leadingWidth x.toNat 64 upper
  rw [UInt64.toNat_toBitVec]
  generalize countZeros true 64 x.toNat = k at *
  have hz : (Int64.ofNat k).toInt = k := by
    rw [Int64.toInt_ofNat', Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega
  have hd : (64 - Int64.ofNat k).toInt = 64 - (k : Int) := by
    rw [Int64.toInt_sub, hz, show (64 : Int64).toInt = 64 by rfl, Int.bmod_eq_of_le] <;> omega
  have hr : (cvtI64U32 (64 - Int64.ofNat k)).toNat = 64 - k := by
    simp only [cvtI64U32, hd, UInt32.toNat_ofNat']; omega
  dsimp only
  generalize cvtI64U32 (64 - Int64.ofNat k) = r at *
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · simp [subOkI64, valI64, inRangeI64, hz]; omega
  · simp [inRangeU32, valI64, hd]; omega
  · rw [UInt32.le_iff_toNat_le, hr]; exact Nat.sub_le 64 k
  · have ne : r.toNat ≠ 64 := fun e => h (UInt32.toNat_inj.mp e)
    have lt : r.toNat < 64 := by omega
    constructor
    · simp [countOk, valU64, cvtU32U64_toNat]; omega
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, cvtU32U64_toNat, Nat.mod_eq_of_lt lt, hr]
      exact above
  · have ne : r.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
    have pos : 1 ≤ r := by
      rw [UInt32.le_iff_toNat_le]; change 1 ≤ r.toNat; omega
    have pred : (r - 1).toNat = 64 - k - 1 := by
      rw [UInt32.toNat_sub_of_le r 1 pos, hr]; rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [subOkU32, valU32, inRangeU32]; omega
    · simp [countOk, valU64, cvtU32U64_toNat]; omega
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, cvtU32U64_toNat, Nat.mod_eq_of_lt (by omega), pred]
      exact top (by omega)
scoped grind_pattern leadingWidth64 => countZeros true 64 x.toBitVec.toNat

-- The wide emitter uses BitVec directly, rather than a UInt wrapper.
@[simp] theorem leadingWidth128 (x : BitVec 128) :
    Int64.ofNat (countZeros true 128 x.toNat) ≤ 128 := by
  have upper : x.toNat >>> 128 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt x.isLt
  have bound := (leadingWidth x.toNat 128 upper).1
  generalize countZeros true 128 x.toNat = k at *
  rw [Int64.le_iff_toInt_le, Int64.toInt_ofNat', show (128 : Int64).toInt = 128 by rfl,
    Int.bmod_eq_of_le] <;> (try simp only [Int64.size]) <;> omega

end SalRt
