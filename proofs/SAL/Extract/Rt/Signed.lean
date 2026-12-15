import SAL.Extract.Rt.Core
import SAL.Extract.Rt.Seq
/-!
# `SalRt` signed integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Per width: the exact value
(`val`), range test, the `Bool` check predicates of `FIR` (`addOk`, `divOk`, ...), total rotates and `popCount`,
and the checked operations (the check, then the total Lean operation; Lean's `IntN` `/` and
`%` truncate toward zero like SAL). Shifts and rotates trap unless `0 <= count < width`.
-/
set_option autoImplicit false

namespace SalRt

local macro "sal_signed_int" suf:ident ty:ident bits:num lo:term:max hi:term:max : command =>
  let mk (p : String) := Lean.mkIdent (Lean.Name.mkSimple (p ++ suf.getId.toString))
  let (val, inR) := (mk "val", mk "inRange")
  let (addOk, subOk, mulOk, negOk) := (mk "addOk", mk "subOk", mk "mulOk", mk "negOk")
  let (nz, divOk, rotl, rotr, popcnt) := (mk "nonZero", mk "divOk", mk "rotl", mk "rotr", mk "popcnt")
  let (add, sub, mul, neg, div, rem) := (mk "add", mk "sub", mk "mul", mk "neg", mk "div", mk "rem")
  let (shl, shr, rotlC, rotrC) := (mk "shl", mk "shr", mk "rotlChecked", mk "rotrChecked")
  let (ofBv, ofNat) := (Lean.mkIdent (ty.getId ++ `ofBitVec), Lean.mkIdent (ty.getId ++ `ofNat))
  `(
    def $val (a : $ty) : Int := a.toInt
    def $inR (x : Int) : Bool := decide ($lo ≤ x ∧ x ≤ $hi)
    def $addOk (a b : $ty) : Bool := $inR ($val a + $val b)
    def $subOk (a b : $ty) : Bool := $inR ($val a - $val b)
    def $mulOk (a b : $ty) : Bool := $inR ($val a * $val b)
    def $negOk (a : $ty) : Bool := $inR (-$val a)
    def $nz (b : $ty) : Bool := decide (b ≠ 0)
    def $divOk (a b : $ty) : Bool := !(decide ($val a = $lo) && decide ($val b = -1))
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

sal_signed_int I8 Int8 8 (-128) 127
sal_signed_int I16 Int16 16 (-32768) 32767
sal_signed_int I32 Int32 32 (-2147483648) 2147483647
sal_signed_int I64 Int64 64 (-9223372036854775808) 9223372036854775807

/-- A checked read of a `[v; n]` repeat literal (`Array.replicate`) is `v` (`simp` uses it under the
`indexOk` guard every `arrayGet` carries, so long repeats never unfold element by element). -/
@[simp] theorem arrayGetD_replicate {α : Type} [Inhabited α] {n : Nat} {i : Int64} (v : α)
    (h : indexOk n (valI64 i) = true) : arrayGetD (Array.replicate n v) i = v := by
  have hr : 0 ≤ i.toInt ∧ i.toInt < n := of_decide_eq_true h
  have hn : i.toInt.toNat < (Array.replicate n v).size := by simp only [Array.size_replicate]; omega
  unfold arrayGetD; rw [Array.getD, dite_eq_left_of_eq_true (eq_true hn)]; exact Array.getElem_replicate ..
end SalRt
