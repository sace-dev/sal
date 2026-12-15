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

local macro "sal_i_to_u" src:ident srcTy:ident : command =>
  `(
    sal_cast $src U8  (a : $srcTy) : UInt8  := UInt8.ofNat a.toInt.toNat
    sal_cast $src U16 (a : $srcTy) : UInt16 := UInt16.ofNat a.toInt.toNat
    sal_cast $src U32 (a : $srcTy) : UInt32 := UInt32.ofNat a.toInt.toNat
    sal_cast $src U64 (a : $srcTy) : UInt64 := UInt64.ofNat a.toInt.toNat
  )

sal_cast I8  I16 (a : Int8)  : Int16 := a.toInt16
sal_cast I8  I32 (a : Int8)  : Int32 := a.toInt32
sal_cast I8  I64 (a : Int8)  : Int64 := a.toInt64
sal_i_to_u I8 Int8
sal_cast I16 I8  (a : Int16) : Int8  := a.toInt8
sal_cast I16 I32 (a : Int16) : Int32 := a.toInt32
sal_cast I16 I64 (a : Int16) : Int64 := a.toInt64
sal_i_to_u I16 Int16
sal_cast I32 I8  (a : Int32) : Int8  := a.toInt8
sal_cast I32 I16 (a : Int32) : Int16 := a.toInt16
sal_cast I32 I64 (a : Int32) : Int64 := a.toInt64
sal_i_to_u I32 Int32
sal_cast I64 I8  (a : Int64) : Int8  := a.toInt8
sal_cast I64 I16 (a : Int64) : Int16 := a.toInt16
sal_cast I64 I32 (a : Int64) : Int32 := a.toInt32
sal_i_to_u I64 Int64

/-- `cvtI64U64` as `Nat`: exact (`Int.toNat` clamps negatives to 0), for `grind`. -/
theorem cvtI64U64_toNat (a : Int64) : (cvtI64U64 a).toNat = a.toInt.toNat := by
  have := Int64.toInt_lt a
  simp only [cvtI64U64, UInt64.toNat_ofNat']; omega

-- ── remainder bounds (kernel-proved; `sal_ok` rewrites with them) ──
local macro "sal_mod_signed" suf:ident ty:ident : command =>
  let modLt := Lean.mkIdent (Lean.Name.mkSimple ("modLt" ++ suf.getId.toString))
  let modNn := Lean.mkIdent (Lean.Name.mkSimple ("modNonneg" ++ suf.getId.toString))
  let ltIff := Lean.mkIdent (ty.getId ++ `lt_iff_toInt_lt)
  let leIff := Lean.mkIdent (ty.getId ++ `le_iff_toInt_le)
  let toMod := Lean.mkIdent (ty.getId ++ `toInt_mod)
  `(
    theorem $modLt (a b : $ty) (hb : 0 < b) : a % b < b := by
      rw [$ltIff:term, $toMod:term] at *; exact Int.tmod_lt_of_pos _ hb
    theorem $modNn (a b : $ty) (ha : 0 ≤ a) : 0 ≤ a % b := by
      rw [$leIff:term, $toMod:term] at *; simp at *; exact Int.tmod_nonneg _ ha
  )

sal_mod_signed I8 Int8
sal_mod_signed I16 Int16
sal_mod_signed I32 Int32
sal_mod_signed I64 Int64

end SalRt
