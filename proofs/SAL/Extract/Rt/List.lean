import SAL.Extract.Rt.Seq
/-!
# `SalRt` sequences: `List<T>`, `Bytes` and `String` (`FIR` 3.2)

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). A `List<T>` is a Lean
`List T`; `Bytes` and a `String` (its UTF-8 bytes) are `List UInt8`. Indices are `Int64`.
Reads and slices are total, exact whenever the `FIR` check before them holds; a write out of
range leaves the sequence unchanged (the runtime answers `false`). The `simp` / `grind` facts
below are what `sal_ok` needs; `SAL.Extract.RtBridge.Seq` proves the named read-after-write,
push and slice theorems, and that these agree with the `Array` accessors of `Rt.Seq`.
-/
set_option autoImplicit false

namespace SalRt

/-- `listLength` / `bytesLength` / `stringLength`: exact below `2^63 - 1`, like `sliceLen`. -/
def seqLen {α : Type} (s : List α) : Int64 := Int64.ofNat (min s.length 9223372036854775807)

/-- Total element read (exact whenever `indexOk s.length i`). -/
def seqGetD {α : Type} [Inhabited α] (s : List α) (i : Int64) : α := s.getD i.toInt.toNat default

/-- `listSet` / `bytesSet`: out of range (negative included) the sequence is unchanged. -/
def seqSet {α : Type} (s : List α) (i : Int64) (v : α) : List α :=
  if 0 ≤ i.toInt then s.set i.toInt.toNat v else s

/-- `listPush` / `bytesPush` (a string literal is its bytes pushed onto `[]`). -/
def seqPush {α : Type} (s : List α) (v : α) : List α := s ++ [v]

/-- `0 <= start <= stop <= length`, the check before `bytesSlice`. -/
def seqSliceOk {α : Type} (s : List α) (start stop : Int64) : Bool :=
  decide (0 ≤ start.toInt ∧ start.toInt ≤ stop.toInt ∧ stop.toInt ≤ s.length)

/-- Total sub-sequence `s[start, stop)` (exact whenever `seqSliceOk`). -/
def seqSlice {α : Type} (s : List α) (start stop : Int64) : List α :=
  s.extract start.toInt.toNat stop.toInt.toNat

theorem seqLen_toInt {α : Type} (s : List α) :
    (seqLen s).toInt = min (s.length : Int) 9223372036854775807 := by
  rw [seqLen, Int64.toInt_ofNat_of_lt (by omega)]
  omega
grind_pattern seqLen_toInt => seqLen s

@[simp] theorem seqLen_cons {α : Type} (x : α) (s : List α) :
    seqLen (x :: s) = Int64.ofNat (min (s.length + 1) 9223372036854775807) := rfl

@[simp] theorem seqPush_nil {α : Type} (v : α) : seqPush [] v = [v] := rfl

@[simp] theorem seqPush_cons {α : Type} (x : α) (s : List α) (v : α) :
    seqPush (x :: s) v = x :: seqPush s v := rfl

@[simp] theorem seqPush_length {α : Type} (s : List α) (v : α) :
    (seqPush s v).length = s.length + 1 := List.length_append

@[simp] theorem seqSet_length {α : Type} (s : List α) (i : Int64) (v : α) :
    (seqSet s i v).length = s.length := by unfold seqSet; split <;> simp only [List.length_set]

@[simp] theorem seqLen_set {α : Type} (s : List α) (i : Int64) (v : α) :
    seqLen (seqSet s i v) = seqLen s := by simp only [seqLen, seqSet_length]

theorem seqLen_push_toInt {α : Type} (s : List α) (v : α) :
    (seqLen (seqPush s v)).toInt = min ((seqLen s).toInt + 1) 9223372036854775807 := by
  rw [seqLen_toInt, seqLen_toInt, seqPush_length]; omega
grind_pattern seqLen_push_toInt => seqLen (seqPush s v)

theorem seqSlice_length_toInt {α : Type} (s : List α) (a b : Int64) : ((seqSlice s a b).length : Int) =
    min (max (max b.toInt 0 - max a.toInt 0) 0) (max (s.length - max a.toInt 0) 0) := by
  simp only [seqSlice, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
grind_pattern seqSlice_length_toInt => seqSlice s a b

@[simp] theorem seqGetD_nil {α : Type} [Inhabited α] (i : Int64) : seqGetD ([] : List α) i = default := by
  simp only [seqGetD, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]

@[simp] theorem seqGetD_cons {α : Type} [Inhabited α] (x : α) (s : List α) (i : Int64) :
    seqGetD (x :: s) i = if i.toInt ≤ 0 then x else s.getD (i.toInt - 1).toNat default := by
  simp only [seqGetD, List.getD_eq_getElem?_getD]
  split
  · rw [show i.toInt.toNat = 0 by omega]; rfl
  · rw [show i.toInt.toNat = (i.toInt - 1).toNat + 1 by omega]; rfl

/-- Read after push: old elements are kept, the new one is last. -/
@[simp] theorem seqGetD_push {α : Type} [Inhabited α] (s : List α) (v : α) (i : Int64) :
    seqGetD (seqPush s v) i =
      if max i.toInt 0 < s.length then seqGetD s i
      else if max i.toInt 0 = s.length then v else default := by
  simp only [seqGetD, seqPush, List.getD_eq_getElem?_getD]
  by_cases h : i.toInt.toNat < s.length
  · rw [List.getElem?_append_left h, ite_eq_left (by omega)]
  · rw [List.getElem?_append_right (by omega), ite_eq_right (by omega), List.getElem?_singleton]
    by_cases e : i.toInt.toNat = s.length
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), Option.getD_some]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- Read after write (the form of `sliceSet_get`). -/
@[simp] theorem seqGetD_set {α : Type} [Inhabited α] (s : List α) (i j : Int64) (v : α) :
    seqGetD (seqSet s i v) j =
      if 0 ≤ i.toInt ∧ i.toInt < s.length ∧ i.toInt = max j.toInt 0 then v
      else seqGetD s j := by
  simp only [seqSet, seqGetD, List.getD_eq_getElem?_getD]
  by_cases hi : 0 ≤ i.toInt
  · rw [ite_eq_left hi, List.getElem?_set]
    by_cases e : i.toInt.toNat = j.toInt.toNat
    · rw [ite_eq_left e]
      by_cases hl : i.toInt.toNat < s.length
      · rw [ite_eq_left hl, ite_eq_left (by omega), Option.getD_some]
      · rw [ite_eq_right hl, ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

end SalRt
