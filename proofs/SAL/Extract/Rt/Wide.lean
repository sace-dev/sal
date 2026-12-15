import SAL.Extract.Rt.Signed
import SAL.Extract.Rt.Unsigned

/-! Full-width integers share bits but not ordering, division or right shift. -/
set_option autoImplicit false
namespace SalRt

abbrev I128 := BitVec 128
abbrev U128 := BitVec 128
def valI128 (a : I128) : Int := a.toInt
def valU128 (a : U128) : Int := a.toNat
def inRangeI128 (x : Int) : Bool := decide (-170141183460469231731687303715884105728 ≤ x ∧ x < 170141183460469231731687303715884105728)
def inRangeU128 (x : Int) : Bool := decide (0 ≤ x ∧ x < 340282366920938463463374607431768211456)
def divOkI128 (a b : I128) : Bool := !(decide (valI128 a = -170141183460469231731687303715884105728) && decide (valI128 b = -1))
def divOkU128 (_a _b : U128) : Bool := true

local macro "sal_wide_ops" suf:ident ty:ident divOp:term:max remOp:term:max shrOp:term:max : command =>
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple (p ++ suf.getId.toString))
  let (val, inR, nz, divOk) := (mk "val", mk "inRange", mk "nonZero", mk "divOk")
  let (addOk, subOk, mulOk, negOk) := (mk "addOk", mk "subOk", mk "mulOk", mk "negOk")
  let (rotl, rotr, popcnt) := (mk "rotl", mk "rotr", mk "popcnt")
  let (add, sub, mul, neg, div, rem) := (mk "add", mk "sub", mk "mul", mk "neg", mk "div", mk "rem")
  let (shl, shr, rotlC, rotrC) := (mk "shl", mk "shr", mk "rotlChecked", mk "rotrChecked")
  `(
    def $nz (b : $ty) : Bool := decide (b ≠ 0)
    def $negOk (a : $ty) : Bool := $inR (-$val a)
    def $rotl (a : $ty) (n : Nat) : $ty := a.rotateLeft n
    def $rotr (a : $ty) (n : Nat) : $ty := a.rotateRight n
    def $popcnt (a : $ty) : Int64 := Int64.ofNat (popcntNat 128 a.toNat)
    def $neg (a : $ty) : Except SalFault $ty := if $negOk a then .ok (-a) else .error .overflow
    def $addOk (a b : $ty) : Bool := $inR ($val a + $val b)
    def $add (a b : $ty) : Except SalFault $ty := if $addOk a b then .ok (a + b) else .error .overflow
    def $subOk (a b : $ty) : Bool := $inR ($val a - $val b)
    def $sub (a b : $ty) : Except SalFault $ty := if $subOk a b then .ok (a - b) else .error .overflow
    def $mulOk (a b : $ty) : Bool := $inR ($val a * $val b)
    def $mul (a b : $ty) : Except SalFault $ty := if $mulOk a b then .ok (a * b) else .error .overflow
    def $div (a b : $ty) : Except SalFault $ty := if $nz b then (if $divOk a b then .ok ($divOp a b) else .error .overflow) else .error .divZero
    def $rem (a b : $ty) : Except SalFault $ty := if $nz b then (if $divOk a b then .ok ($remOp a b) else .error .overflow) else .error .divZero
    def $shl (a : $ty) (n : Int) : Except SalFault $ty := if countOk 128 n then .ok (a <<< n.toNat) else .error .overflow
    def $shr (a : $ty) (n : Int) : Except SalFault $ty := if countOk 128 n then .ok ($shrOp a n.toNat) else .error .overflow
    def $rotlC (a : $ty) (n : Int) : Except SalFault $ty := if countOk 128 n then .ok ($rotl a n.toNat) else .error .overflow
    def $rotrC (a : $ty) (n : Int) : Except SalFault $ty := if countOk 128 n then .ok ($rotr a n.toNat) else .error .overflow
  )

sal_wide_ops I128 I128 BitVec.sdiv BitVec.srem BitVec.sshiftRight
sal_wide_ops U128 U128 (fun a b => a / b) (fun a b => a % b) (fun a n => a >>> n)

theorem ltU128_iff (a b : U128) : (a < b) ↔ a.toNat < b.toNat := BitVec.lt_def
attribute [irreducible] inRangeI128 inRangeU128 addOkI128 addOkU128 subOkI128 subOkU128 mulOkI128 mulOkU128 negOkI128 negOkU128 divOkI128 divOkU128
end SalRt
