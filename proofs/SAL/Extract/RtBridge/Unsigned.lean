import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: unsigned arithmetic

For every width, the checked `SalRt` operation and the `SAL.Numeric` checked operation agree:
same fault, or the same exact integer result.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

local macro "sal_bridge_unsigned" suf:ident ty:ident : command =>
  let s := suf.getId.eraseMacroScopes.toString
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple (p ++ s))
  let (val, fix, inR, nz, divOk) := (mk "val", mk "fix", mk "inRange", mk "nonZero", mk "divOk")
  let (add, sub, mul, div, rem) := (mk "add", mk "sub", mk "mul", mk "div", mk "rem")
  let (addOk, subOk, mulOk) := (mk "addOk", mk "subOk", mk "mulOk")
  let (tAdd, tSub, tMul, tDiv, tRem) := (mk "add_", mk "sub_", mk "mul_", mk "div_", mk "rem_")
  let t := ty.getId.eraseMacroScopes
  let (toAdd, toMul) := (Lean.mkIdent (t ++ `toNat_add), Lean.mkIdent (t ++ `toNat_mul))
  let (toInj, toDiv, toMod) := (Lean.mkIdent (t ++ `toNat_inj), Lean.mkIdent (t ++ `toNat_div), Lean.mkIdent (t ++ `toNat_mod))
  `(
    theorem $tAdd (a b : $ty) : ($add a b).map $val = lift (checkedAdd ($fix a) ($fix b)) := by
      unfold $add checkedAdd; exact range_bridge (by unfold $addOk $inR $val $fix; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fix:term] at h; simp only [$val:term, $fix:term]; rw [$toAdd:term, Nat.mod_eq_of_lt] <;> omega) rfl
    theorem $tSub (a b : $ty) : ($sub a b).map $val = lift (checkedSub ($fix a) ($fix b)) := by
      unfold $sub checkedSub; exact range_bridge (by unfold $subOk $inR $val $fix; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fix:term] at h; unfold $val $fix; grind) rfl
    theorem $tMul (a b : $ty) : ($mul a b).map $val = lift (checkedMul ($fix a) ($fix b)) := by
      unfold $mul checkedMul; exact range_bridge (by unfold $mulOk $inR $val $fix; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fix:term] at h; simp only [$val:term, $fix:term]; rw [$toMul:term, Nat.mod_eq_of_lt] <;> omega) rfl
    theorem $tDiv (a b : $ty) : ($div a b).map $val = lift (checkedDiv ($fix a) ($fix b)) := by
      unfold $div checkedDiv
      refine div_bridge (by unfold $nz $fix; simp [← $toInj:term]) (fun hb => ?_) (fun hb h => ?_) <;>
        simp only [$divOk:term, $val:term, $fix:term, ← Int.ofNat_tdiv, ← $toDiv:term, inRange, IntWidth.minVal, IntWidth.maxVal] <;> grind
    theorem $tRem (a b : $ty) : ($rem a b).map $val = lift (checkedRem ($fix a) ($fix b)) := by
      unfold $rem checkedRem
      refine rem_bridge (by unfold $nz $fix; simp [← $toInj:term]) (fun hb => by simp [$divOk:term, IntWidth.isSigned]) (fun hb hm => ?_)
      simp only [$val:term, $fix:term, ← Int.ofNat_tmod, ← $toMod:term, inRange, IntWidth.minVal, IntWidth.maxVal]; grind
  )

sal_bridge_unsigned U8 UInt8
sal_bridge_unsigned U16 UInt16
sal_bridge_unsigned U32 UInt32
sal_bridge_unsigned U64 UInt64

end SalRt.Bridge
