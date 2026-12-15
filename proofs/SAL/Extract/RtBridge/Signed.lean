import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: signed arithmetic

For every width, the checked `SalRt` operation and the `SAL.Numeric` checked operation agree:
same fault, or the same exact integer result.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

local macro "sal_bridge_signed" suf:ident ty:ident lo:term : command =>
  let s := suf.getId.eraseMacroScopes.toString
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple (p ++ s))
  let (val, fix, inR, nz, divOk, tdiv) := (mk "val", mk "fix", mk "inRange", mk "nonZero", mk "divOk", mk "tdiv")
  let (add, sub, mul, div, rem) := (mk "add", mk "sub", mk "mul", mk "div", mk "rem")
  let (addOk, subOk, mulOk) := (mk "addOk", mk "subOk", mk "mulOk")
  let (tAdd, tSub, tMul, tDiv, tRem) := (mk "add_", mk "sub_", mk "mul_", mk "div_", mk "rem_")
  let t := ty.getId.eraseMacroScopes
  let (toAdd, toSub, toMul) := (Lean.mkIdent (t ++ `toInt_add), Lean.mkIdent (t ++ `toInt_sub), Lean.mkIdent (t ++ `toInt_mul))
  let (toInj, toMod) := (Lean.mkIdent (t ++ `toInt_inj), Lean.mkIdent (t ++ `toInt_mod))
  `(
    theorem $tAdd (a b : $ty) : ($add a b).map $val = lift (checkedAdd ($fix a) ($fix b)) := by
      unfold $add checkedAdd; exact range_bridge (by unfold $addOk $inR $val $fix; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fix:term] at h; unfold $val $fix; rw [$toAdd:term, Int.bmod_eq_of_le] <;> omega) rfl
    theorem $tSub (a b : $ty) : ($sub a b).map $val = lift (checkedSub ($fix a) ($fix b)) := by
      unfold $sub checkedSub; exact range_bridge (by unfold $subOk $inR $val $fix; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fix:term] at h; unfold $val $fix; rw [$toSub:term, Int.bmod_eq_of_le] <;> omega) rfl
    theorem $tMul (a b : $ty) : ($mul a b).map $val = lift (checkedMul ($fix a) ($fix b)) := by
      unfold $mul checkedMul; exact range_bridge (by unfold $mulOk $inR $val $fix; simp [inRange, IntWidth.minVal, IntWidth.maxVal])
        (fun h => by simp only [inRange, IntWidth.minVal, IntWidth.maxVal, $fix:term] at h; unfold $val $fix; rw [$toMul:term, Int.bmod_eq_of_le] <;> omega) rfl
    theorem $tDiv (a b : $ty) : ($div a b).map $val = lift (checkedDiv ($fix a) ($fix b)) := by
      unfold $div checkedDiv
      refine div_bridge (by unfold $nz $fix; simp [← $toInj:term]) (fun hb => ?_) (fun hb h => ?_)
      · unfold $divOk $val $fix; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]
        by_cases hm : a.toInt = $lo ∧ b.toInt = -1
        · simp only [hm]; decide
        · rw [$tdiv:term a b hm]; grind
      · simp only [$val:term, $fix:term]; by_cases hm : a.toInt = $lo ∧ b.toInt = -1
        · simp [$fix:term, hm, inRange, IntWidth.minVal, IntWidth.maxVal] at h
        · exact ($tdiv a b hm).symm
    theorem $tRem (a b : $ty) : ($rem a b).map $val = lift (checkedRem ($fix a) ($fix b)) := by
      unfold $rem checkedRem
      refine rem_bridge (by unfold $nz $fix; simp [← $toInj:term])
        (fun hb => by unfold $divOk $val $fix; simp [IntWidth.isSigned, IntWidth.minVal]; grind) (fun hb hm => ?_)
      rw [$fix:term, $fix:term, $val:term, ← $toMod:term]; simp only [inRange, IntWidth.minVal, IntWidth.maxVal]; grind
  )

sal_bridge_signed I8 Int8 (-128)
sal_bridge_signed I16 Int16 (-32768)
sal_bridge_signed I32 Int32 (-2147483648)
sal_bridge_signed I64 Int64 (-9223372036854775808)

end SalRt.Bridge
