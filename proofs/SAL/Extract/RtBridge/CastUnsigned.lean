import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: casts from unsigned sources

Every checked `SalRt` cast agrees with `SAL.Numeric.narrow`: a `.cast` fault exactly when the
value is out of the target range, otherwise the same exact integer.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

local macro "sal_bridge_u2i" src:ident dst:ident srcTy:ident dstTy:ident dstW:term : command =>
  let s := src.getId.eraseMacroScopes.toString; let d := dst.getId.eraseMacroScopes.toString
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple p)
  let (thm, cast, cvt) := (mk ("cast_" ++ s ++ d), mk ("cast" ++ s ++ d), mk ("cvt" ++ s ++ d))
  let (valS, valD, inR, fixS) := (mk ("val" ++ s), mk ("val" ++ d), mk ("inRange" ++ d), mk ("fix" ++ s))
  let dt := dstTy.getId.eraseMacroScopes
  let (ofInt, sz) := (Lean.mkIdent (dt ++ `toInt_ofInt), Lean.mkIdent (dt ++ `size))
  `(
    theorem $thm (a : $srcTy) : ($cast a).map $valD = lift (narrow $dstW ($fixS a)) := by
      unfold $cast narrow
      exact range_bridge (by unfold $inR $valS $fixS; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fixS:term] at h; unfold $valD $cvt $fixS; rw [$ofInt:term, Int.bmod_eq_of_le] <;> simp only [$sz:term] <;> omega) rfl
  )

local macro "sal_bridge_u_to_i" src:ident srcTy:ident : command =>
  `(
    sal_bridge_u2i $src I8  $srcTy Int8  .i8
    sal_bridge_u2i $src I16 $srcTy Int16 .i16
    sal_bridge_u2i $src I32 $srcTy Int32 .i32
    sal_bridge_u2i $src I64 $srcTy Int64 .i64
  )

sal_bridge_u_to_i U8 UInt8
sal_bridge_cast U8  U16 UInt8  .u16
sal_bridge_cast U8  U32 UInt8  .u32
sal_bridge_cast U8  U64 UInt8  .u64
sal_bridge_u_to_i U16 UInt16
sal_bridge_cast U16 U8  UInt16 .u8
sal_bridge_cast U16 U32 UInt16 .u32
sal_bridge_cast U16 U64 UInt16 .u64
sal_bridge_u_to_i U32 UInt32
sal_bridge_cast U32 U8  UInt32 .u8
sal_bridge_cast U32 U16 UInt32 .u16
sal_bridge_cast U32 U64 UInt32 .u64
sal_bridge_u_to_i U64 UInt64
sal_bridge_cast U64 U8  UInt64 .u8
sal_bridge_cast U64 U16 UInt64 .u16
sal_bridge_cast U64 U32 UInt64 .u32

end SalRt.Bridge
