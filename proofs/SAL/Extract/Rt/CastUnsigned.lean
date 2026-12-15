import SAL.Extract.Rt.Signed
import SAL.Extract.Rt.Unsigned
/-!
# `SalRt` conversions from unsigned integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). `cvtAB` is the total
conversion `FIR` uses after a `CastOk` check; `castAB` is the checked SAL cast (`.cast` out of
range).
-/
set_option autoImplicit false

namespace SalRt

local macro "sal_u_to_i" src:ident srcTy:ident : command =>
  `(
    sal_cast $src I8  (a : $srcTy) : Int8  := Int8.ofInt (a.toNat : Int)
    sal_cast $src I16 (a : $srcTy) : Int16 := Int16.ofInt (a.toNat : Int)
    sal_cast $src I32 (a : $srcTy) : Int32 := Int32.ofInt (a.toNat : Int)
    sal_cast $src I64 (a : $srcTy) : Int64 := Int64.ofInt (a.toNat : Int)
  )

sal_u_to_i U8 UInt8
sal_cast U8  U16 (a : UInt8)  : UInt16 := UInt16.ofNat a.toNat
sal_cast U8  U32 (a : UInt8)  : UInt32 := UInt32.ofNat a.toNat
sal_cast U8  U64 (a : UInt8)  : UInt64 := UInt64.ofNat a.toNat
sal_u_to_i U16 UInt16
sal_cast U16 U8  (a : UInt16) : UInt8  := UInt8.ofNat a.toNat
sal_cast U16 U32 (a : UInt16) : UInt32 := UInt32.ofNat a.toNat
sal_cast U16 U64 (a : UInt16) : UInt64 := UInt64.ofNat a.toNat
sal_u_to_i U32 UInt32
sal_cast U32 U8  (a : UInt32) : UInt8  := UInt8.ofNat a.toNat
sal_cast U32 U16 (a : UInt32) : UInt16 := UInt16.ofNat a.toNat
sal_cast U32 U64 (a : UInt32) : UInt64 := UInt64.ofNat a.toNat
sal_u_to_i U64 UInt64
sal_cast U64 U8  (a : UInt64) : UInt8  := UInt8.ofNat a.toNat
sal_cast U64 U16 (a : UInt64) : UInt16 := UInt16.ofNat a.toNat
sal_cast U64 U32 (a : UInt64) : UInt32 := UInt32.ofNat a.toNat

/-- `cvtU64I64` is exact below `2^63`, for `grind`. -/
theorem cvtU64I64_toInt (a : UInt64) (h : a.toNat < 2 ^ 63) : (cvtU64I64 a).toInt = a.toNat := by
  simp only [cvtU64I64, Int64.toInt_ofInt]; rw [Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega

/-- `cvtU32U64` zero-extends, for `grind`. -/
theorem cvtU32U64_toNat (a : UInt32) : (cvtU32U64 a).toNat = a.toNat := by
  have := UInt32.toNat_lt a
  simp only [cvtU32U64, UInt64.toNat_ofNat']; omega

-- ── remainder and bitwise laws (kernel-proved; `sal_ok` rewrites with them) ──
/-- `a % b < b` for a nonzero unsigned divisor (`ringSlot`-style slot bounds). -/
theorem modLtU8 (a b : UInt8) (h : b ≠ 0) : a % b < b := UInt8.mod_lt a (UInt8.pos_iff_ne_zero.mpr h)
theorem modLtU16 (a b : UInt16) (h : b ≠ 0) : a % b < b := UInt16.mod_lt a (UInt16.pos_iff_ne_zero.mpr h)
theorem modLtU32 (a b : UInt32) (h : b ≠ 0) : a % b < b := UInt32.mod_lt a (UInt32.pos_iff_ne_zero.mpr h)
theorem modLtU64 (a b : UInt64) (h : b ≠ 0) : a % b < b := UInt64.mod_lt a (UInt64.pos_iff_ne_zero.mpr h)
/-- `x` has no bit outside `x ||| y` (raising flags keeps every old flag). -/
theorem andNotOrSelfU32 (x y : UInt32) : x &&& ~~~(x ||| y) = 0 := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _; simp; intro h1 _ h2; simp_all
theorem andNotOrSelfU64 (x y : UInt64) : x &&& ~~~(x ||| y) = 0 := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _; simp; intro h1 _ h2; simp_all
/-- A raised bit `k` reads back as `1` (shift counts are taken modulo the width, as in Lean). -/
theorem bitSetReadU32 (x k : UInt32) : ((x ||| (1 <<< k)) >>> k) &&& 1 = 1 := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight]; intro; right; constructor <;> omega
theorem bitSetReadU64 (x k : UInt64) : ((x ||| (1 <<< k)) >>> k) &&& 1 = 1 := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]; intro; right; constructor <;> omega

local macro "sal_cvt_u_i64" src:ident ty:ident : command =>
  let cvt := Lean.mkIdent (Lean.Name.mkSimple ("cvt" ++ src.getId.toString ++ "I64"))
  let thm := Lean.mkIdent (Lean.Name.mkSimple ("cvt" ++ src.getId.toString ++ "I64_toInt"))
  `(
    theorem $thm (a : $ty) : ($cvt a).toInt = a.toNat := by
      have h := a.toNat_lt
      simp only [$cvt:term, Int64.toInt_ofInt]; rw [Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega
  )

sal_cvt_u_i64 U8 UInt8
sal_cvt_u_i64 U16 UInt16
sal_cvt_u_i64 U32 UInt32

-- Expose the bit representation without reducing a cast to modular arithmetic.
theorem cvtU8U32_bits (a : UInt8) : (cvtU8U32 a).toBitVec = a.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [cvtU8U32]
theorem cvtU32U8_bits (a : UInt32) : (cvtU32U8 a).toBitVec = a.toBitVec.setWidth 8 := by rfl
theorem cvtU32U64_bits (a : UInt32) : (cvtU32U64 a).toBitVec = a.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp [cvtU32U64_toNat]
theorem cvtU64U32_bits (a : UInt64) : (cvtU64U32 a).toBitVec = a.toBitVec.setWidth 32 := by rfl
end SalRt
