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

def nonZeroI128 (b : I128) : Bool := decide (b ≠ 0)
def negOkI128 (a : I128) : Bool := inRangeI128 (-valI128 a)
def rotlI128 (a : I128) (n : Nat) : I128 := a.rotateLeft n
def rotrI128 (a : I128) (n : Nat) : I128 := a.rotateRight n
def popcntI128 (a : I128) : Int64 := Int64.ofNat (popcntNat 128 a.toNat)
def negI128 (a : I128) : Except SalFault I128 := if negOkI128 a then .ok (-a) else .error .overflow
def addOkI128 (a b : I128) : Bool := inRangeI128 (valI128 a + valI128 b)
def addI128 (a b : I128) : Except SalFault I128 := if addOkI128 a b then .ok (a + b) else .error .overflow
def subOkI128 (a b : I128) : Bool := inRangeI128 (valI128 a - valI128 b)
def subI128 (a b : I128) : Except SalFault I128 := if subOkI128 a b then .ok (a - b) else .error .overflow
def mulOkI128 (a b : I128) : Bool := inRangeI128 (valI128 a * valI128 b)
def mulI128 (a b : I128) : Except SalFault I128 := if mulOkI128 a b then .ok (a * b) else .error .overflow
def divI128 (a b : I128) : Except SalFault I128 :=
  if nonZeroI128 b then (if divOkI128 a b then .ok (BitVec.sdiv a b) else .error .overflow) else .error .divZero
def remI128 (a b : I128) : Except SalFault I128 :=
  if nonZeroI128 b then (if divOkI128 a b then .ok (BitVec.srem a b) else .error .overflow) else .error .divZero
def shlI128 (a : I128) (n : Int) : Except SalFault I128 := if countOk 128 n then .ok (a <<< n.toNat) else .error .overflow
def shrI128 (a : I128) (n : Int) : Except SalFault I128 := if countOk 128 n then .ok (BitVec.sshiftRight a n.toNat) else .error .overflow
def rotlCheckedI128 (a : I128) (n : Int) : Except SalFault I128 := if countOk 128 n then .ok (rotlI128 a n.toNat) else .error .overflow
def rotrCheckedI128 (a : I128) (n : Int) : Except SalFault I128 := if countOk 128 n then .ok (rotrI128 a n.toNat) else .error .overflow

def nonZeroU128 (b : U128) : Bool := decide (b ≠ 0)
def negOkU128 (a : U128) : Bool := inRangeU128 (-valU128 a)
def rotlU128 (a : U128) (n : Nat) : U128 := a.rotateLeft n
def rotrU128 (a : U128) (n : Nat) : U128 := a.rotateRight n
def popcntU128 (a : U128) : Int64 := Int64.ofNat (popcntNat 128 a.toNat)
def negU128 (a : U128) : Except SalFault U128 := if negOkU128 a then .ok (-a) else .error .overflow
def addOkU128 (a b : U128) : Bool := inRangeU128 (valU128 a + valU128 b)
def addU128 (a b : U128) : Except SalFault U128 := if addOkU128 a b then .ok (a + b) else .error .overflow
def subOkU128 (a b : U128) : Bool := inRangeU128 (valU128 a - valU128 b)
def subU128 (a b : U128) : Except SalFault U128 := if subOkU128 a b then .ok (a - b) else .error .overflow
def mulOkU128 (a b : U128) : Bool := inRangeU128 (valU128 a * valU128 b)
def mulU128 (a b : U128) : Except SalFault U128 := if mulOkU128 a b then .ok (a * b) else .error .overflow
def divU128 (a b : U128) : Except SalFault U128 :=
  if nonZeroU128 b then (if divOkU128 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remU128 (a b : U128) : Except SalFault U128 :=
  if nonZeroU128 b then (if divOkU128 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlU128 (a : U128) (n : Int) : Except SalFault U128 := if countOk 128 n then .ok (a <<< n.toNat) else .error .overflow
def shrU128 (a : U128) (n : Int) : Except SalFault U128 := if countOk 128 n then .ok (a >>> n.toNat) else .error .overflow
def rotlCheckedU128 (a : U128) (n : Int) : Except SalFault U128 := if countOk 128 n then .ok (rotlU128 a n.toNat) else .error .overflow
def rotrCheckedU128 (a : U128) (n : Int) : Except SalFault U128 := if countOk 128 n then .ok (rotrU128 a n.toNat) else .error .overflow
theorem ltU128_iff (a b : U128) : (a < b) ↔ a.toNat < b.toNat := BitVec.lt_def
attribute [irreducible] inRangeI128 inRangeU128 addOkI128 addOkU128 subOkI128 subOkU128 mulOkI128 mulOkU128 negOkI128 negOkU128 divOkI128 divOkU128
end SalRt
