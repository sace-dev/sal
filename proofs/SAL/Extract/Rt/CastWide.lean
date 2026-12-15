import SAL.Extract.Rt.Wide

set_option autoImplicit false
namespace SalRt

local macro "sal_to_wide" src:ident srcTy:ident : command =>
  let valS := Lean.mkIdent (Lean.Name.mkSimple ("val" ++ src.getId.toString))
  `(
    sal_cast $src I128 (a : $srcTy) : I128 := BitVec.ofInt 128 ($valS a)
    sal_cast $src U128 (a : $srcTy) : U128 := BitVec.ofInt 128 ($valS a)
  )

local macro "sal_from_wide" src:ident srcTy:ident : command =>
  let valS := Lean.mkIdent (Lean.Name.mkSimple ("val" ++ src.getId.toString))
  `(
    sal_cast $src I8  (a : $srcTy) : Int8   := Int8.ofInt ($valS a)
    sal_cast $src I16 (a : $srcTy) : Int16  := Int16.ofInt ($valS a)
    sal_cast $src I32 (a : $srcTy) : Int32  := Int32.ofInt ($valS a)
    sal_cast $src I64 (a : $srcTy) : Int64  := Int64.ofInt ($valS a)
    sal_cast $src U8  (a : $srcTy) : UInt8  := UInt8.ofBitVec (a.setWidth 8)
    sal_cast $src U16 (a : $srcTy) : UInt16 := UInt16.ofBitVec (a.setWidth 16)
    sal_cast $src U32 (a : $srcTy) : UInt32 := UInt32.ofBitVec (a.setWidth 32)
    sal_cast $src U64 (a : $srcTy) : UInt64 := UInt64.ofBitVec (a.setWidth 64)
  )

sal_to_wide I8 Int8
sal_to_wide I16 Int16
sal_to_wide I32 Int32
sal_to_wide I64 Int64
sal_to_wide U8 UInt8
sal_to_wide U16 UInt16
sal_to_wide U32 UInt32
sal_to_wide U64 UInt64
sal_from_wide I128 I128
sal_cast I128 U128 (a : I128) : U128 := BitVec.ofInt 128 (valI128 a)
sal_from_wide U128 U128
sal_cast U128 I128 (a : U128) : I128 := BitVec.ofInt 128 (valU128 a)

/-! Widening a `UInt64` to 128 bits leaves headroom: these checks of a widened operand and a
small literal (or a second widened operand) always pass, and masking with a literal below
`2^64` always narrows back. `no_index` lets `simp` match any numeric literal; the side
conditions are closed literal comparisons. -/
theorem cvtU64U128_toNat (x : UInt64) : (cvtU64U128 x).toNat = x.toNat := by
  have := x.toNat_lt; simp [cvtU64U128, valU64]; omega
theorem addOkU128_cvtU64_lit (x : UInt64) (n : Nat) (h : n ≤ 340282366920938463444927863358058659840) :
    addOkU128 (cvtU64U128 x) (no_index (OfNat.ofNat n)) = true := by
  have := x.toNat_lt; simp [addOkU128, inRangeU128, valU128, cvtU64U128_toNat]; omega
theorem addOkU128_lit_cvtU64 (x : UInt64) (n : Nat) (h : n ≤ 340282366920938463444927863358058659840) :
    addOkU128 (no_index (OfNat.ofNat n)) (cvtU64U128 x) = true := by
  have := x.toNat_lt; simp [addOkU128, inRangeU128, valU128, cvtU64U128_toNat]; omega
theorem addOkU128_cvtU64_cvtU64 (x y : UInt64) : addOkU128 (cvtU64U128 x) (cvtU64U128 y) = true := by
  have := x.toNat_lt; have := y.toNat_lt; simp [addOkU128, inRangeU128, valU128, cvtU64U128_toNat]; omega
theorem mulOkU128_cvtU64_lit (x : UInt64) (n : Nat) (h : n ≤ 18446744073709551617) :
    mulOkU128 (cvtU64U128 x) (no_index (OfNat.ofNat n)) = true := by
  have hn : n % 2^128 = n := Nat.mod_eq_of_lt (by omega)
  have : x.toNat * n < 2^128 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt x.toNat_lt) h) (by decide)
  simp only [mulOkU128, inRangeU128, valU128, cvtU64U128_toNat, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, hn,
    ← Int.natCast_mul, decide_eq_true_eq]; omega
theorem mulOkU128_lit_cvtU64 (x : UInt64) (n : Nat) (h : n ≤ 18446744073709551617) :
    mulOkU128 (no_index (OfNat.ofNat n)) (cvtU64U128 x) = true := by
  have hn : n % 2^128 = n := Nat.mod_eq_of_lt (by omega)
  have : n * x.toNat < 2^128 := Nat.lt_of_le_of_lt (Nat.mul_le_mul h (Nat.le_pred_of_lt x.toNat_lt)) (by decide)
  simp only [mulOkU128, inRangeU128, valU128, cvtU64U128_toNat, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, hn,
    ← Int.natCast_mul, decide_eq_true_eq]; omega
theorem mulOkU128_cvtU64_cvtU64 (x y : UInt64) : mulOkU128 (cvtU64U128 x) (cvtU64U128 y) = true := by
  have : x.toNat * y.toNat < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt x.toNat_lt) (Nat.le_pred_of_lt y.toNat_lt)) (by decide)
  simp only [mulOkU128, inRangeU128, valU128, cvtU64U128_toNat, ← Int.natCast_mul, decide_eq_true_eq]; omega
theorem inRangeU64_and_lit (a : U128) (n : Nat) (h : n < 18446744073709551616) :
    inRangeU64 (valU128 (a &&& no_index (OfNat.ofNat n))) = true := by
  have hn : n % 2^128 = n := Nat.mod_eq_of_lt (by omega)
  have := Nat.and_le_right (n := a.toNat) (m := n)
  simp only [inRangeU64, valU128, BitVec.toNat_and, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, hn, decide_eq_true_eq]; omega
end SalRt
