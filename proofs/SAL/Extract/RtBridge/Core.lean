import SAL.Extract.Rt
import SAL.Numeric.IntOps
/-!
# `SalRt` ↔ `SAL.Numeric` bridge: shared definitions

`faultOf` maps `SAL.Numeric.ArithError` onto the `SalRt.SalFault` the emitted Lean code raises;
`lift` forgets the width proof; `fixW` views a machine integer as a `FixedInt`. The three
`*_bridge` lemmas reduce every agreement theorem to its arithmetic facts.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

/-- The `SalFault` a `SAL.Numeric` error surfaces as in extracted code. -/
def faultOf : ArithError → SalFault
  | .overflow | .underflow | .scaleOverflow => .overflow
  | .divByZero => .divZero
  | .outOfRange => .cast

/-- A `SAL.Numeric` result as an exact integer (or the extracted fault). -/
def lift {w : IntWidth} : Except ArithError (FixedInt w) → Except SalFault Int
  | .ok s => .ok s.val
  | .error e => .error (faultOf e)

local macro "sal_fix" suf:ident ty:ident w:term:max toZ:ident : command =>
  let fix := Lean.mkIdent (Lean.Name.mkSimple ("fix" ++ suf.getId.toString))
  `(def $fix (a : $ty) : FixedInt $w := ⟨a.$toZ, by simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind⟩)

sal_fix I8 Int8 .i8 toInt
sal_fix I16 Int16 .i16 toInt
sal_fix I32 Int32 .i32 toInt
sal_fix I64 Int64 .i64 toInt
sal_fix U8 UInt8 .u8 toNat
sal_fix U16 UInt16 .u16 toNat
sal_fix U32 UInt32 .u32 toNat
sal_fix U64 UInt64 .u64 toNat

theorem range_bridge {α : Type} {w : IntWidth} {c : Bool} {x : α} {val : α → Int} {n : Int} {err : ArithError}
    {f : SalFault} (hc : c = true ↔ inRange w n) (hv : inRange w n → val x = n) (hf : f = faultOf err) :
    (if c then .ok x else .error f : Except SalFault α).map val = lift (FixedInt.mkChecked w n err) := by
  subst hf; by_cases h : inRange w n <;> simp_all [FixedInt.mkChecked, lift, Except.map]

theorem div_bridge {α : Type} {w : IntWidth} {nz ok : Bool} {x : α} {val : α → Int} {bz : Prop} [Decidable bz]
    {q : Int} (hz : nz = true ↔ ¬bz) (hok : ¬bz → (ok = true ↔ inRange w q)) (hv : ¬bz → inRange w q → val x = q) :
    (if nz then (if ok then .ok x else .error .overflow) else .error .divZero : Except SalFault α).map val =
      lift (if bz then .error .divByZero else FixedInt.mkChecked w q .overflow) := by
  by_cases hb : bz
  · simp_all [lift, Except.map, faultOf]
  · by_cases h : inRange w q <;> simp_all [FixedInt.mkChecked, lift, Except.map, faultOf]

theorem rem_bridge {α : Type} {w : IntWidth} {nz ok : Bool} {x : α} {val : α → Int} {bz m : Prop} [Decidable bz]
    [Decidable m] {q : Int} (hz : nz = true ↔ ¬bz) (hok : ¬bz → (ok = true ↔ ¬m))
    (hv : ¬bz → ¬m → val x = q ∧ inRange w q) :
    (if nz then (if ok then .ok x else .error .overflow) else .error .divZero : Except SalFault α).map val =
      lift (if bz then .error .divByZero else if m then .error .overflow else FixedInt.mkChecked w q .overflow) := by
  by_cases hb : bz
  · simp_all [lift, Except.map, faultOf]
  · by_cases hm : m <;> simp_all [FixedInt.mkChecked, lift, Except.map, faultOf]

local macro "sal_tdiv" suf:ident ty:ident lo:term : command =>
  let thm := Lean.mkIdent (Lean.Name.mkSimple ("tdiv" ++ suf.getId.toString))
  let minV := Lean.mkIdent (ty.getId ++ `minValue)
  let divR := Lean.mkIdent (ty.getId ++ `toInt_div_of_ne_right)
  let divL := Lean.mkIdent (ty.getId ++ `toInt_div_of_ne_left)
  `(
    theorem $thm (a b : $ty) (hm : ¬(a.toInt = $lo ∧ b.toInt = -1)) :
        a.toInt.tdiv b.toInt = (a / b).toInt := by
      by_cases ha : a = $minV
      · refine ($divR a b fun hb => hm ⟨?_, ?_⟩).symm <;> simp [ha, hb]
      · exact ($divL a b ha).symm
  )

sal_tdiv I8 Int8 (-128)
sal_tdiv I16 Int16 (-32768)
sal_tdiv I32 Int32 (-2147483648)
sal_tdiv I64 Int64 (-9223372036854775808)

macro "sal_bridge_cast" src:ident dst:ident srcTy:ident dstW:term : command =>
  let s := src.getId.eraseMacroScopes.toString; let d := dst.getId.eraseMacroScopes.toString
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple p)
  let (thm, cast, cvt) := (mk ("cast_" ++ s ++ d), mk ("cast" ++ s ++ d), mk ("cvt" ++ s ++ d))
  let (valS, valD, inR, fixS) := (mk ("val" ++ s), mk ("val" ++ d), mk ("inRange" ++ d), mk ("fix" ++ s))
  `(
    theorem $thm (a : $srcTy) : ($cast a).map $valD = lift (narrow $dstW ($fixS a)) := by
      unfold $cast narrow
      exact range_bridge (by unfold $inR $valS $fixS; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fixS:term] at h; unfold $valD $cvt $fixS; grind) rfl
  )

end SalRt.Bridge
