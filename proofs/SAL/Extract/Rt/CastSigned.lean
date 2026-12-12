import SAL.Extract.Rt.Signed
import SAL.Extract.Rt.Unsigned
/-!
# `SalRt` conversions from signed integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). `cvtAB` is the total
conversion `FIR` uses after a `CastOk` check (exact whenever the value fits `B`; each form is
one `grind` reasons about); `castAB` is the checked SAL cast (`.cast` out of range).
-/
set_option autoImplicit false

namespace SalRt

def cvtI8I16 (a : Int8) : Int16 := a.toInt16
def castI8I16 (a : Int8) : Except SalFault Int16 := if inRangeI16 (valI8 a) then .ok (cvtI8I16 a) else .error .cast
def cvtI8I32 (a : Int8) : Int32 := a.toInt32
def castI8I32 (a : Int8) : Except SalFault Int32 := if inRangeI32 (valI8 a) then .ok (cvtI8I32 a) else .error .cast
def cvtI8I64 (a : Int8) : Int64 := a.toInt64
def castI8I64 (a : Int8) : Except SalFault Int64 := if inRangeI64 (valI8 a) then .ok (cvtI8I64 a) else .error .cast
def cvtI8U8 (a : Int8) : UInt8 := UInt8.ofNat a.toInt.toNat
def castI8U8 (a : Int8) : Except SalFault UInt8 := if inRangeU8 (valI8 a) then .ok (cvtI8U8 a) else .error .cast
def cvtI8U16 (a : Int8) : UInt16 := UInt16.ofNat a.toInt.toNat
def castI8U16 (a : Int8) : Except SalFault UInt16 := if inRangeU16 (valI8 a) then .ok (cvtI8U16 a) else .error .cast
def cvtI8U32 (a : Int8) : UInt32 := UInt32.ofNat a.toInt.toNat
def castI8U32 (a : Int8) : Except SalFault UInt32 := if inRangeU32 (valI8 a) then .ok (cvtI8U32 a) else .error .cast
def cvtI8U64 (a : Int8) : UInt64 := UInt64.ofNat a.toInt.toNat
def castI8U64 (a : Int8) : Except SalFault UInt64 := if inRangeU64 (valI8 a) then .ok (cvtI8U64 a) else .error .cast
def cvtI16I8 (a : Int16) : Int8 := a.toInt8
def castI16I8 (a : Int16) : Except SalFault Int8 := if inRangeI8 (valI16 a) then .ok (cvtI16I8 a) else .error .cast
def cvtI16I32 (a : Int16) : Int32 := a.toInt32
def castI16I32 (a : Int16) : Except SalFault Int32 := if inRangeI32 (valI16 a) then .ok (cvtI16I32 a) else .error .cast
def cvtI16I64 (a : Int16) : Int64 := a.toInt64
def castI16I64 (a : Int16) : Except SalFault Int64 := if inRangeI64 (valI16 a) then .ok (cvtI16I64 a) else .error .cast
def cvtI16U8 (a : Int16) : UInt8 := UInt8.ofNat a.toInt.toNat
def castI16U8 (a : Int16) : Except SalFault UInt8 := if inRangeU8 (valI16 a) then .ok (cvtI16U8 a) else .error .cast
def cvtI16U16 (a : Int16) : UInt16 := UInt16.ofNat a.toInt.toNat
def castI16U16 (a : Int16) : Except SalFault UInt16 := if inRangeU16 (valI16 a) then .ok (cvtI16U16 a) else .error .cast
def cvtI16U32 (a : Int16) : UInt32 := UInt32.ofNat a.toInt.toNat
def castI16U32 (a : Int16) : Except SalFault UInt32 := if inRangeU32 (valI16 a) then .ok (cvtI16U32 a) else .error .cast
def cvtI16U64 (a : Int16) : UInt64 := UInt64.ofNat a.toInt.toNat
def castI16U64 (a : Int16) : Except SalFault UInt64 := if inRangeU64 (valI16 a) then .ok (cvtI16U64 a) else .error .cast
def cvtI32I8 (a : Int32) : Int8 := a.toInt8
def castI32I8 (a : Int32) : Except SalFault Int8 := if inRangeI8 (valI32 a) then .ok (cvtI32I8 a) else .error .cast
def cvtI32I16 (a : Int32) : Int16 := a.toInt16
def castI32I16 (a : Int32) : Except SalFault Int16 := if inRangeI16 (valI32 a) then .ok (cvtI32I16 a) else .error .cast
def cvtI32I64 (a : Int32) : Int64 := a.toInt64
def castI32I64 (a : Int32) : Except SalFault Int64 := if inRangeI64 (valI32 a) then .ok (cvtI32I64 a) else .error .cast
def cvtI32U8 (a : Int32) : UInt8 := UInt8.ofNat a.toInt.toNat
def castI32U8 (a : Int32) : Except SalFault UInt8 := if inRangeU8 (valI32 a) then .ok (cvtI32U8 a) else .error .cast
def cvtI32U16 (a : Int32) : UInt16 := UInt16.ofNat a.toInt.toNat
def castI32U16 (a : Int32) : Except SalFault UInt16 := if inRangeU16 (valI32 a) then .ok (cvtI32U16 a) else .error .cast
def cvtI32U32 (a : Int32) : UInt32 := UInt32.ofNat a.toInt.toNat
def castI32U32 (a : Int32) : Except SalFault UInt32 := if inRangeU32 (valI32 a) then .ok (cvtI32U32 a) else .error .cast
def cvtI32U64 (a : Int32) : UInt64 := UInt64.ofNat a.toInt.toNat
def castI32U64 (a : Int32) : Except SalFault UInt64 := if inRangeU64 (valI32 a) then .ok (cvtI32U64 a) else .error .cast
def cvtI64I8 (a : Int64) : Int8 := a.toInt8
def castI64I8 (a : Int64) : Except SalFault Int8 := if inRangeI8 (valI64 a) then .ok (cvtI64I8 a) else .error .cast
def cvtI64I16 (a : Int64) : Int16 := a.toInt16
def castI64I16 (a : Int64) : Except SalFault Int16 := if inRangeI16 (valI64 a) then .ok (cvtI64I16 a) else .error .cast
def cvtI64I32 (a : Int64) : Int32 := a.toInt32
def castI64I32 (a : Int64) : Except SalFault Int32 := if inRangeI32 (valI64 a) then .ok (cvtI64I32 a) else .error .cast
def cvtI64U8 (a : Int64) : UInt8 := UInt8.ofNat a.toInt.toNat
def castI64U8 (a : Int64) : Except SalFault UInt8 := if inRangeU8 (valI64 a) then .ok (cvtI64U8 a) else .error .cast
def cvtI64U16 (a : Int64) : UInt16 := UInt16.ofNat a.toInt.toNat
def castI64U16 (a : Int64) : Except SalFault UInt16 := if inRangeU16 (valI64 a) then .ok (cvtI64U16 a) else .error .cast
def cvtI64U32 (a : Int64) : UInt32 := UInt32.ofNat a.toInt.toNat
def castI64U32 (a : Int64) : Except SalFault UInt32 := if inRangeU32 (valI64 a) then .ok (cvtI64U32 a) else .error .cast
def cvtI64U64 (a : Int64) : UInt64 := UInt64.ofNat a.toInt.toNat
def castI64U64 (a : Int64) : Except SalFault UInt64 := if inRangeU64 (valI64 a) then .ok (cvtI64U64 a) else .error .cast

/-- `cvtI64U64` as `Nat`: exact (`Int.toNat` clamps negatives to 0), for `grind`. -/
theorem cvtI64U64_toNat (a : Int64) : (cvtI64U64 a).toNat = a.toInt.toNat := by
  have := Int64.toInt_lt a
  simp only [cvtI64U64, UInt64.toNat_ofNat']; omega

-- ── remainder bounds (kernel-proved; `sal_ok` rewrites with them) ──
/-- Truncating `a % b < b` for a positive divisor, whatever the sign of `a`. -/
theorem modLtI8 (a b : Int8) (hb : 0 < b) : a % b < b := by
  rw [Int8.lt_iff_toInt_lt, Int8.toInt_mod] at *; exact Int.tmod_lt_of_pos _ hb
theorem modLtI16 (a b : Int16) (hb : 0 < b) : a % b < b := by
  rw [Int16.lt_iff_toInt_lt, Int16.toInt_mod] at *; exact Int.tmod_lt_of_pos _ hb
theorem modLtI32 (a b : Int32) (hb : 0 < b) : a % b < b := by
  rw [Int32.lt_iff_toInt_lt, Int32.toInt_mod] at *; exact Int.tmod_lt_of_pos _ hb
theorem modLtI64 (a b : Int64) (hb : 0 < b) : a % b < b := by
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_mod] at *; exact Int.tmod_lt_of_pos _ hb
/-- A non-negative dividend leaves a non-negative truncating remainder. -/
theorem modNonnegI8 (a b : Int8) (ha : 0 ≤ a) : 0 ≤ a % b := by
  rw [Int8.le_iff_toInt_le, Int8.toInt_mod] at *; simp at *; exact Int.tmod_nonneg _ ha
theorem modNonnegI16 (a b : Int16) (ha : 0 ≤ a) : 0 ≤ a % b := by
  rw [Int16.le_iff_toInt_le, Int16.toInt_mod] at *; simp at *; exact Int.tmod_nonneg _ ha
theorem modNonnegI32 (a b : Int32) (ha : 0 ≤ a) : 0 ≤ a % b := by
  rw [Int32.le_iff_toInt_le, Int32.toInt_mod] at *; simp at *; exact Int.tmod_nonneg _ ha
theorem modNonnegI64 (a b : Int64) (ha : 0 ≤ a) : 0 ≤ a % b := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_mod] at *; simp at *; exact Int.tmod_nonneg _ ha

end SalRt
