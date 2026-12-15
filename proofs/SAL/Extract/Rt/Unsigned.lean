import SAL.Extract.Rt.Core
/-!
# `SalRt` unsigned integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Per width: the exact value
(`val`), range test, the `Bool` check predicates of `FIR` (`addOk`, `divOk`, ...), total rotates and `popCount`,
and the checked operations. Shifts and rotates trap unless `0 <= count < width`.
-/
set_option autoImplicit false

namespace SalRt

macro "sal_cast" src:ident dst:ident "(" v:ident ":" srcTy:ident ")" ":" dstTy:ident ":=" rhs:term : command =>
  let s := src.getId.eraseMacroScopes.toString; let d := dst.getId.eraseMacroScopes.toString
  let cvt := Lean.mkIdent (Lean.Name.mkSimple ("cvt" ++ s ++ d))
  let cast := Lean.mkIdent (Lean.Name.mkSimple ("cast" ++ s ++ d))
  let valS := Lean.mkIdent (Lean.Name.mkSimple ("val" ++ s))
  let inR := Lean.mkIdent (Lean.Name.mkSimple ("inRange" ++ d))
  `(
    def $cvt ($v : $srcTy) : $dstTy := $rhs
    def $cast (a : $srcTy) : Except SalFault $dstTy := if $inR ($valS a) then .ok ($cvt a) else .error .cast
  )

local macro "sal_unsigned_int" suf:ident ty:ident bits:num hi:term : command =>
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple (p ++ suf.getId.toString))
  let (val, inR) := (mk "val", mk "inRange")
  let (addOk, subOk, mulOk, negOk) := (mk "addOk", mk "subOk", mk "mulOk", mk "negOk")
  let (nz, divOk, rotl, rotr, popcnt) := (mk "nonZero", mk "divOk", mk "rotl", mk "rotr", mk "popcnt")
  let (add, sub, mul, neg, div, rem) := (mk "add", mk "sub", mk "mul", mk "neg", mk "div", mk "rem")
  let (shl, shr, rotlC, rotrC) := (mk "shl", mk "shr", mk "rotlChecked", mk "rotrChecked")
  let (ofBv, ofNat) := (Lean.mkIdent (ty.getId ++ `ofBitVec), Lean.mkIdent (ty.getId ++ `ofNat))
  `(
    def $val (a : $ty) : Int := (a.toNat : Int)
    def $inR (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ $hi)
    def $addOk (a b : $ty) : Bool := $inR ($val a + $val b)
    def $subOk (a b : $ty) : Bool := $inR ($val a - $val b)
    def $mulOk (a b : $ty) : Bool := $inR ($val a * $val b)
    def $negOk (a : $ty) : Bool := $inR (-$val a)
    def $nz (b : $ty) : Bool := decide (b ≠ 0)
    def $divOk (_a _b : $ty) : Bool := true
    def $rotl (a : $ty) (count : Nat) : $ty := $ofBv (a.toBitVec.rotateLeft count)
    def $rotr (a : $ty) (count : Nat) : $ty := $ofBv (a.toBitVec.rotateRight count)
    def $popcnt (a : $ty) : Int64 := Int64.ofNat (popcntNat $bits a.toBitVec.toNat)
    def $add (a b : $ty) : Except SalFault $ty := if $addOk a b then .ok (a + b) else .error .overflow
    def $sub (a b : $ty) : Except SalFault $ty := if $subOk a b then .ok (a - b) else .error .overflow
    def $mul (a b : $ty) : Except SalFault $ty := if $mulOk a b then .ok (a * b) else .error .overflow
    def $neg (a : $ty) : Except SalFault $ty := if $negOk a then .ok (-a) else .error .overflow
    def $div (a b : $ty) : Except SalFault $ty := if $nz b then (if $divOk a b then .ok (a / b) else .error .overflow) else .error .divZero
    def $rem (a b : $ty) : Except SalFault $ty := if $nz b then (if $divOk a b then .ok (a % b) else .error .overflow) else .error .divZero
    def $shl (a : $ty) (count : Int) : Except SalFault $ty := if countOk $bits count then .ok (a <<< $ofNat count.toNat) else .error .overflow
    def $shr (a : $ty) (count : Int) : Except SalFault $ty := if countOk $bits count then .ok (a >>> $ofNat count.toNat) else .error .overflow
    def $rotlC (a : $ty) (count : Int) : Except SalFault $ty := if countOk $bits count then .ok ($rotl a count.toNat) else .error .overflow
    def $rotrC (a : $ty) (count : Int) : Except SalFault $ty := if countOk $bits count then .ok ($rotr a count.toNat) else .error .overflow
  )

sal_unsigned_int U8 UInt8 8 255
sal_unsigned_int U16 UInt16 16 65535
sal_unsigned_int U32 UInt32 32 4294967295
sal_unsigned_int U64 UInt64 64 18446744073709551615

-- Balanced division: a nonempty remainder needs slack for one extra item.
theorem divBounds32 (n d : Nat) (hd : 0 < d) (lo : 32 * d < n + 32) (hi : n ≤ 32 * d) :
    1 ≤ n / d ∧ (16 ≤ n → 16 ≤ n / d) ∧ n / d ≤ 32 ∧ (0 < n % d → n / d < 32) := by
  have upper : n / d < 33 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨(Nat.le_div_iff_mul_le hd).mpr (by omega), fun h =>
    (Nat.le_div_iff_mul_le hd).mpr (by omega), by omega, fun h => ?_⟩
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  have : n ≠ 32 * d := by
    intro e
    simp [e] at h
  omega
scoped grind_pattern divBounds32 => n / d
end SalRt
