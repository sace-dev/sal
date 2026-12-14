import SAL.Extract.Rt.Wide

set_option autoImplicit false
namespace SalRt
def cvtI8I128 (a : Int8) : I128 := BitVec.ofInt 128 (valI8 a)
def castI8I128 (a : Int8) : Except SalFault I128 := if inRangeI128 (valI8 a) then .ok (cvtI8I128 a) else .error .cast
def cvtI8U128 (a : Int8) : U128 := BitVec.ofInt 128 (valI8 a)
def castI8U128 (a : Int8) : Except SalFault U128 := if inRangeU128 (valI8 a) then .ok (cvtI8U128 a) else .error .cast
def cvtI16I128 (a : Int16) : I128 := BitVec.ofInt 128 (valI16 a)
def castI16I128 (a : Int16) : Except SalFault I128 := if inRangeI128 (valI16 a) then .ok (cvtI16I128 a) else .error .cast
def cvtI16U128 (a : Int16) : U128 := BitVec.ofInt 128 (valI16 a)
def castI16U128 (a : Int16) : Except SalFault U128 := if inRangeU128 (valI16 a) then .ok (cvtI16U128 a) else .error .cast
def cvtI32I128 (a : Int32) : I128 := BitVec.ofInt 128 (valI32 a)
def castI32I128 (a : Int32) : Except SalFault I128 := if inRangeI128 (valI32 a) then .ok (cvtI32I128 a) else .error .cast
def cvtI32U128 (a : Int32) : U128 := BitVec.ofInt 128 (valI32 a)
def castI32U128 (a : Int32) : Except SalFault U128 := if inRangeU128 (valI32 a) then .ok (cvtI32U128 a) else .error .cast
def cvtI64I128 (a : Int64) : I128 := BitVec.ofInt 128 (valI64 a)
def castI64I128 (a : Int64) : Except SalFault I128 := if inRangeI128 (valI64 a) then .ok (cvtI64I128 a) else .error .cast
def cvtI64U128 (a : Int64) : U128 := BitVec.ofInt 128 (valI64 a)
def castI64U128 (a : Int64) : Except SalFault U128 := if inRangeU128 (valI64 a) then .ok (cvtI64U128 a) else .error .cast
def cvtU8I128 (a : UInt8) : I128 := BitVec.ofInt 128 (valU8 a)
def castU8I128 (a : UInt8) : Except SalFault I128 := if inRangeI128 (valU8 a) then .ok (cvtU8I128 a) else .error .cast
def cvtU8U128 (a : UInt8) : U128 := BitVec.ofInt 128 (valU8 a)
def castU8U128 (a : UInt8) : Except SalFault U128 := if inRangeU128 (valU8 a) then .ok (cvtU8U128 a) else .error .cast
def cvtU16I128 (a : UInt16) : I128 := BitVec.ofInt 128 (valU16 a)
def castU16I128 (a : UInt16) : Except SalFault I128 := if inRangeI128 (valU16 a) then .ok (cvtU16I128 a) else .error .cast
def cvtU16U128 (a : UInt16) : U128 := BitVec.ofInt 128 (valU16 a)
def castU16U128 (a : UInt16) : Except SalFault U128 := if inRangeU128 (valU16 a) then .ok (cvtU16U128 a) else .error .cast
def cvtU32I128 (a : UInt32) : I128 := BitVec.ofInt 128 (valU32 a)
def castU32I128 (a : UInt32) : Except SalFault I128 := if inRangeI128 (valU32 a) then .ok (cvtU32I128 a) else .error .cast
def cvtU32U128 (a : UInt32) : U128 := BitVec.ofInt 128 (valU32 a)
def castU32U128 (a : UInt32) : Except SalFault U128 := if inRangeU128 (valU32 a) then .ok (cvtU32U128 a) else .error .cast
def cvtU64I128 (a : UInt64) : I128 := BitVec.ofInt 128 (valU64 a)
def castU64I128 (a : UInt64) : Except SalFault I128 := if inRangeI128 (valU64 a) then .ok (cvtU64I128 a) else .error .cast
def cvtU64U128 (a : UInt64) : U128 := BitVec.ofInt 128 (valU64 a)
def castU64U128 (a : UInt64) : Except SalFault U128 := if inRangeU128 (valU64 a) then .ok (cvtU64U128 a) else .error .cast
def cvtI128I8 (a : I128) : Int8 := Int8.ofInt (valI128 a)
def castI128I8 (a : I128) : Except SalFault Int8 := if inRangeI8 (valI128 a) then .ok (cvtI128I8 a) else .error .cast
def cvtI128I16 (a : I128) : Int16 := Int16.ofInt (valI128 a)
def castI128I16 (a : I128) : Except SalFault Int16 := if inRangeI16 (valI128 a) then .ok (cvtI128I16 a) else .error .cast
def cvtI128I32 (a : I128) : Int32 := Int32.ofInt (valI128 a)
def castI128I32 (a : I128) : Except SalFault Int32 := if inRangeI32 (valI128 a) then .ok (cvtI128I32 a) else .error .cast
def cvtI128I64 (a : I128) : Int64 := Int64.ofInt (valI128 a)
def castI128I64 (a : I128) : Except SalFault Int64 := if inRangeI64 (valI128 a) then .ok (cvtI128I64 a) else .error .cast
def cvtI128U8 (a : I128) : UInt8 := UInt8.ofBitVec (a.setWidth 8)
def castI128U8 (a : I128) : Except SalFault UInt8 := if inRangeU8 (valI128 a) then .ok (cvtI128U8 a) else .error .cast
def cvtI128U16 (a : I128) : UInt16 := UInt16.ofBitVec (a.setWidth 16)
def castI128U16 (a : I128) : Except SalFault UInt16 := if inRangeU16 (valI128 a) then .ok (cvtI128U16 a) else .error .cast
def cvtI128U32 (a : I128) : UInt32 := UInt32.ofBitVec (a.setWidth 32)
def castI128U32 (a : I128) : Except SalFault UInt32 := if inRangeU32 (valI128 a) then .ok (cvtI128U32 a) else .error .cast
def cvtI128U64 (a : I128) : UInt64 := UInt64.ofBitVec (a.setWidth 64)
def castI128U64 (a : I128) : Except SalFault UInt64 := if inRangeU64 (valI128 a) then .ok (cvtI128U64 a) else .error .cast
def cvtI128U128 (a : I128) : U128 := BitVec.ofInt 128 (valI128 a)
def castI128U128 (a : I128) : Except SalFault U128 := if inRangeU128 (valI128 a) then .ok (cvtI128U128 a) else .error .cast
def cvtU128I8 (a : U128) : Int8 := Int8.ofInt (valU128 a)
def castU128I8 (a : U128) : Except SalFault Int8 := if inRangeI8 (valU128 a) then .ok (cvtU128I8 a) else .error .cast
def cvtU128I16 (a : U128) : Int16 := Int16.ofInt (valU128 a)
def castU128I16 (a : U128) : Except SalFault Int16 := if inRangeI16 (valU128 a) then .ok (cvtU128I16 a) else .error .cast
def cvtU128I32 (a : U128) : Int32 := Int32.ofInt (valU128 a)
def castU128I32 (a : U128) : Except SalFault Int32 := if inRangeI32 (valU128 a) then .ok (cvtU128I32 a) else .error .cast
def cvtU128I64 (a : U128) : Int64 := Int64.ofInt (valU128 a)
def castU128I64 (a : U128) : Except SalFault Int64 := if inRangeI64 (valU128 a) then .ok (cvtU128I64 a) else .error .cast
def cvtU128U8 (a : U128) : UInt8 := UInt8.ofBitVec (a.setWidth 8)
def castU128U8 (a : U128) : Except SalFault UInt8 := if inRangeU8 (valU128 a) then .ok (cvtU128U8 a) else .error .cast
def cvtU128U16 (a : U128) : UInt16 := UInt16.ofBitVec (a.setWidth 16)
def castU128U16 (a : U128) : Except SalFault UInt16 := if inRangeU16 (valU128 a) then .ok (cvtU128U16 a) else .error .cast
def cvtU128U32 (a : U128) : UInt32 := UInt32.ofBitVec (a.setWidth 32)
def castU128U32 (a : U128) : Except SalFault UInt32 := if inRangeU32 (valU128 a) then .ok (cvtU128U32 a) else .error .cast
def cvtU128U64 (a : U128) : UInt64 := UInt64.ofBitVec (a.setWidth 64)
def castU128U64 (a : U128) : Except SalFault UInt64 := if inRangeU64 (valU128 a) then .ok (cvtU128U64 a) else .error .cast
def cvtU128I128 (a : U128) : I128 := BitVec.ofInt 128 (valU128 a)
def castU128I128 (a : U128) : Except SalFault I128 := if inRangeI128 (valU128 a) then .ok (cvtU128I128 a) else .error .cast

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
