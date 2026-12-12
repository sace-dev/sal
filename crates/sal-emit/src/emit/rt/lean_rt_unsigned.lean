import SAL.Extract.Rt.Core
/-!
# `SalRt` unsigned integers

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Per width: the exact value
(`val`), range test, the `Bool` check predicates of `FIR` (`addOk`, `divOk`, ...), total rotates and `popCount`,
and the checked operations (the check, then the total Lean operation; Lean's `IntN` `/` and
`%` truncate toward zero like SAL). Shifts and rotates trap unless `0 <= count < width`.
-/
set_option autoImplicit false

namespace SalRt

-- ── UInt8 ──
def valU8 (a : UInt8) : Int := (a.toNat : Int)
def inRangeU8 (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ 255)
def addOkU8 (a b : UInt8) : Bool := inRangeU8 (valU8 a + valU8 b)
def subOkU8 (a b : UInt8) : Bool := inRangeU8 (valU8 a - valU8 b)
def mulOkU8 (a b : UInt8) : Bool := inRangeU8 (valU8 a * valU8 b)
def negOkU8 (a : UInt8) : Bool := inRangeU8 (-valU8 a)
def nonZeroU8 (b : UInt8) : Bool := decide (b ≠ 0)
def divOkU8 (_a _b : UInt8) : Bool := true
def rotlU8 (a : UInt8) (count : Nat) : UInt8 := UInt8.ofBitVec (a.toBitVec.rotateLeft count)
def rotrU8 (a : UInt8) (count : Nat) : UInt8 := UInt8.ofBitVec (a.toBitVec.rotateRight count)
def popcntU8 (a : UInt8) : Int64 := Int64.ofNat (popcntNat 8 a.toBitVec.toNat)
def addU8 (a b : UInt8) : Except SalFault UInt8 := if addOkU8 a b then .ok (a + b) else .error .overflow
def subU8 (a b : UInt8) : Except SalFault UInt8 := if subOkU8 a b then .ok (a - b) else .error .overflow
def mulU8 (a b : UInt8) : Except SalFault UInt8 := if mulOkU8 a b then .ok (a * b) else .error .overflow
def negU8 (a : UInt8) : Except SalFault UInt8 := if negOkU8 a then .ok (-a) else .error .overflow
def divU8 (a b : UInt8) : Except SalFault UInt8 := if nonZeroU8 b then (if divOkU8 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remU8 (a b : UInt8) : Except SalFault UInt8 := if nonZeroU8 b then (if divOkU8 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlU8 (a : UInt8) (count : Int) : Except SalFault UInt8 := if countOk 8 count then .ok (a <<< UInt8.ofNat count.toNat) else .error .overflow
def shrU8 (a : UInt8) (count : Int) : Except SalFault UInt8 := if countOk 8 count then .ok (a >>> UInt8.ofNat count.toNat) else .error .overflow
def rotlCheckedU8 (a : UInt8) (count : Int) : Except SalFault UInt8 := if countOk 8 count then .ok (rotlU8 a count.toNat) else .error .overflow
def rotrCheckedU8 (a : UInt8) (count : Int) : Except SalFault UInt8 := if countOk 8 count then .ok (rotrU8 a count.toNat) else .error .overflow

-- ── UInt16 ──
def valU16 (a : UInt16) : Int := (a.toNat : Int)
def inRangeU16 (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ 65535)
def addOkU16 (a b : UInt16) : Bool := inRangeU16 (valU16 a + valU16 b)
def subOkU16 (a b : UInt16) : Bool := inRangeU16 (valU16 a - valU16 b)
def mulOkU16 (a b : UInt16) : Bool := inRangeU16 (valU16 a * valU16 b)
def negOkU16 (a : UInt16) : Bool := inRangeU16 (-valU16 a)
def nonZeroU16 (b : UInt16) : Bool := decide (b ≠ 0)
def divOkU16 (_a _b : UInt16) : Bool := true
def rotlU16 (a : UInt16) (count : Nat) : UInt16 := UInt16.ofBitVec (a.toBitVec.rotateLeft count)
def rotrU16 (a : UInt16) (count : Nat) : UInt16 := UInt16.ofBitVec (a.toBitVec.rotateRight count)
def popcntU16 (a : UInt16) : Int64 := Int64.ofNat (popcntNat 16 a.toBitVec.toNat)
def addU16 (a b : UInt16) : Except SalFault UInt16 := if addOkU16 a b then .ok (a + b) else .error .overflow
def subU16 (a b : UInt16) : Except SalFault UInt16 := if subOkU16 a b then .ok (a - b) else .error .overflow
def mulU16 (a b : UInt16) : Except SalFault UInt16 := if mulOkU16 a b then .ok (a * b) else .error .overflow
def negU16 (a : UInt16) : Except SalFault UInt16 := if negOkU16 a then .ok (-a) else .error .overflow
def divU16 (a b : UInt16) : Except SalFault UInt16 := if nonZeroU16 b then (if divOkU16 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remU16 (a b : UInt16) : Except SalFault UInt16 := if nonZeroU16 b then (if divOkU16 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlU16 (a : UInt16) (count : Int) : Except SalFault UInt16 := if countOk 16 count then .ok (a <<< UInt16.ofNat count.toNat) else .error .overflow
def shrU16 (a : UInt16) (count : Int) : Except SalFault UInt16 := if countOk 16 count then .ok (a >>> UInt16.ofNat count.toNat) else .error .overflow
def rotlCheckedU16 (a : UInt16) (count : Int) : Except SalFault UInt16 := if countOk 16 count then .ok (rotlU16 a count.toNat) else .error .overflow
def rotrCheckedU16 (a : UInt16) (count : Int) : Except SalFault UInt16 := if countOk 16 count then .ok (rotrU16 a count.toNat) else .error .overflow

-- ── UInt32 ──
def valU32 (a : UInt32) : Int := (a.toNat : Int)
def inRangeU32 (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ 4294967295)
def addOkU32 (a b : UInt32) : Bool := inRangeU32 (valU32 a + valU32 b)
def subOkU32 (a b : UInt32) : Bool := inRangeU32 (valU32 a - valU32 b)
def mulOkU32 (a b : UInt32) : Bool := inRangeU32 (valU32 a * valU32 b)
def negOkU32 (a : UInt32) : Bool := inRangeU32 (-valU32 a)
def nonZeroU32 (b : UInt32) : Bool := decide (b ≠ 0)
def divOkU32 (_a _b : UInt32) : Bool := true
def rotlU32 (a : UInt32) (count : Nat) : UInt32 := UInt32.ofBitVec (a.toBitVec.rotateLeft count)
def rotrU32 (a : UInt32) (count : Nat) : UInt32 := UInt32.ofBitVec (a.toBitVec.rotateRight count)
def popcntU32 (a : UInt32) : Int64 := Int64.ofNat (popcntNat 32 a.toBitVec.toNat)
def addU32 (a b : UInt32) : Except SalFault UInt32 := if addOkU32 a b then .ok (a + b) else .error .overflow
def subU32 (a b : UInt32) : Except SalFault UInt32 := if subOkU32 a b then .ok (a - b) else .error .overflow
def mulU32 (a b : UInt32) : Except SalFault UInt32 := if mulOkU32 a b then .ok (a * b) else .error .overflow
def negU32 (a : UInt32) : Except SalFault UInt32 := if negOkU32 a then .ok (-a) else .error .overflow
def divU32 (a b : UInt32) : Except SalFault UInt32 := if nonZeroU32 b then (if divOkU32 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remU32 (a b : UInt32) : Except SalFault UInt32 := if nonZeroU32 b then (if divOkU32 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlU32 (a : UInt32) (count : Int) : Except SalFault UInt32 := if countOk 32 count then .ok (a <<< UInt32.ofNat count.toNat) else .error .overflow
def shrU32 (a : UInt32) (count : Int) : Except SalFault UInt32 := if countOk 32 count then .ok (a >>> UInt32.ofNat count.toNat) else .error .overflow
def rotlCheckedU32 (a : UInt32) (count : Int) : Except SalFault UInt32 := if countOk 32 count then .ok (rotlU32 a count.toNat) else .error .overflow
def rotrCheckedU32 (a : UInt32) (count : Int) : Except SalFault UInt32 := if countOk 32 count then .ok (rotrU32 a count.toNat) else .error .overflow

-- ── UInt64 ──
def valU64 (a : UInt64) : Int := (a.toNat : Int)
def inRangeU64 (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ 18446744073709551615)
def addOkU64 (a b : UInt64) : Bool := inRangeU64 (valU64 a + valU64 b)
def subOkU64 (a b : UInt64) : Bool := inRangeU64 (valU64 a - valU64 b)
def mulOkU64 (a b : UInt64) : Bool := inRangeU64 (valU64 a * valU64 b)
def negOkU64 (a : UInt64) : Bool := inRangeU64 (-valU64 a)
def nonZeroU64 (b : UInt64) : Bool := decide (b ≠ 0)
def divOkU64 (_a _b : UInt64) : Bool := true
def rotlU64 (a : UInt64) (count : Nat) : UInt64 := UInt64.ofBitVec (a.toBitVec.rotateLeft count)
def rotrU64 (a : UInt64) (count : Nat) : UInt64 := UInt64.ofBitVec (a.toBitVec.rotateRight count)
def popcntU64 (a : UInt64) : Int64 := Int64.ofNat (popcntNat 64 a.toBitVec.toNat)
def addU64 (a b : UInt64) : Except SalFault UInt64 := if addOkU64 a b then .ok (a + b) else .error .overflow
def subU64 (a b : UInt64) : Except SalFault UInt64 := if subOkU64 a b then .ok (a - b) else .error .overflow
def mulU64 (a b : UInt64) : Except SalFault UInt64 := if mulOkU64 a b then .ok (a * b) else .error .overflow
def negU64 (a : UInt64) : Except SalFault UInt64 := if negOkU64 a then .ok (-a) else .error .overflow
def divU64 (a b : UInt64) : Except SalFault UInt64 := if nonZeroU64 b then (if divOkU64 a b then .ok (a / b) else .error .overflow) else .error .divZero
def remU64 (a b : UInt64) : Except SalFault UInt64 := if nonZeroU64 b then (if divOkU64 a b then .ok (a % b) else .error .overflow) else .error .divZero
def shlU64 (a : UInt64) (count : Int) : Except SalFault UInt64 := if countOk 64 count then .ok (a <<< UInt64.ofNat count.toNat) else .error .overflow
def shrU64 (a : UInt64) (count : Int) : Except SalFault UInt64 := if countOk 64 count then .ok (a >>> UInt64.ofNat count.toNat) else .error .overflow
def rotlCheckedU64 (a : UInt64) (count : Int) : Except SalFault UInt64 := if countOk 64 count then .ok (rotlU64 a count.toNat) else .error .overflow
def rotrCheckedU64 (a : UInt64) (count : Int) : Except SalFault UInt64 := if countOk 64 count then .ok (rotrU64 a count.toNat) else .error .overflow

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
