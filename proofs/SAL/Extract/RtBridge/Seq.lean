import SAL.Extract.Rt
/-!
# `SalRt` sequences agree with the `Array` accessors

A `FIR` 3.2 sequence (`List<T>`, `Bytes`, `String`) extracts as a Lean `List`; slices and
fixed arrays extract as `Array`s read and written by the accessors of `SAL.Extract.Rt.Seq`. For
every sequence `s`, each `SalRt.seq*` operation is the corresponding `Array` operation on
`s.toArray`: the saturating length (`sliceLen`), total read (`arrayGetD`), in-range write
(`sliceSet`), push (`Array.push`), and checked sub-slice (`subSliceOk` / `subSliceD`). The checked
forms trap `.bounds` exactly when the extracted `FIR` check (`indexOk` / `seqSliceOk`) fails, so
a property kernel-checked of extracted sequence code is one of the runtime's bounds semantics.
-/
set_option autoImplicit false

namespace SalRt.Bridge

theorem seqLen_array {α : Type} (s : List α) : seqLen s = sliceLen s.toArray := by
  simp only [seqLen, sliceLen, List.size_toArray]

theorem seqGetD_array {α : Type} [Inhabited α] (s : List α) (i : Int64) :
    seqGetD s i = arrayGetD s.toArray i := by
  simp only [seqGetD, arrayGetD, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray]

theorem seqSet_array {α : Type} (s : List α) (i : Int64) (v : α) :
    (seqSet s i v).toArray = sliceSet s.toArray i v := by
  unfold seqSet sliceSet
  split
  · apply Array.toList_inj.mp
    simp only [Array.toList_setIfInBounds]
  · rfl

theorem seqPush_array {α : Type} (s : List α) (v : α) :
    (seqPush s v).toArray = s.toArray.push v := by
  apply Array.toList_inj.mp
  simp only [seqPush, Array.toList_push]

theorem seqSliceOk_array {α : Type} (s : List α) (a b : Int64) :
    seqSliceOk s a b = subSliceOk s.toArray a b := by
  simp only [seqSliceOk, subSliceOk, List.size_toArray]

theorem seqSlice_array {α : Type} (s : List α) (a b : Int64) :
    (seqSlice s a b).toArray = subSliceD s.toArray a b := by
  apply Array.toList_inj.mp
  simp only [seqSlice, subSliceD, Array.toList_extract, List.toList_toArray]

/-- `listGet` / `bytesGet`: `.bounds` exactly when the extracted check fails, else `seqGetD`. -/
theorem seqGet_checked {α : Type} [Inhabited α] (s : List α) (i : Int64) :
    sliceGet s.toArray i = if indexOk s.length i.toInt then .ok (seqGetD s i) else .error .bounds := by
  simp only [sliceGet, arrayGet, List.size_toArray, seqGetD_array]

/-- `bytesSlice`: `.bounds` exactly when `seqSliceOk` fails, else the extracted slice. -/
theorem seqSlice_checked {α : Type} (s : List α) (a b : Int64) :
    subSlice s.toArray a b = if seqSliceOk s a b then .ok (seqSlice s a b).toArray else .error .bounds := by
  simp only [subSlice, seqSliceOk_array, seqSlice_array]

/-- `listSet` / `bytesSet` answer whether the index was in range, the `indexOk` check. -/
theorem seqSet_in_range {α : Type} (s : List α) (i : Int64) (v : α) :
    seqSet s i v ≠ s → indexOk s.length i.toInt = true := by
  intro h
  unfold seqSet at h
  split at h
  · rename_i lo
    simp only [indexOk, decide_eq_true_eq]
    refine ⟨lo, Classical.byContradiction fun hi => h ?_⟩
    exact List.set_eq_of_length_le (by omega)
  · exact absurd rfl h

theorem seqLen_nonneg {α : Type} (s : List α) : 0 ≤ (seqLen s).toInt := by rw [seqLen_toInt]; omega

theorem seqLen_le {α : Type} (s : List α) : (seqLen s).toInt ≤ (s.length : Int) := by rw [seqLen_toInt]; omega

/-- Below the saturation point the length is exact. -/
theorem seqLen_eq {α : Type} (s : List α) (h : s.length ≤ 9223372036854775807) :
    (seqLen s).toInt = s.length := by rw [seqLen_toInt]; omega

/-- Push-length on the saturating `Int64` length: exact below `2^63 - 1`. -/
theorem seqLen_push {α : Type} (s : List α) (v : α) (h : s.length < 9223372036854775807) :
    (seqLen (seqPush s v)).toInt = (seqLen s).toInt + 1 := by
  rw [seqLen_push_toInt, seqLen_eq _ (by omega)]; omega

/-- Read after write, same index. -/
theorem seqGetD_set_eq {α : Type} [Inhabited α] (s : List α) (i : Int64) (v : α)
    (lo : 0 ≤ i.toInt) (hi : i.toInt < s.length) : seqGetD (seqSet s i v) i = v := by
  rw [seqGetD_set, ite_eq_left ⟨lo, hi, by omega⟩]

/-- Read after write, another index. -/
theorem seqGetD_set_ne {α : Type} [Inhabited α] (s : List α) (i j : Int64) (v : α)
    (lo : 0 ≤ j.toInt) (ne : i.toInt ≠ j.toInt) : seqGetD (seqSet s i v) j = seqGetD s j := by
  rw [seqGetD_set, ite_eq_right (by omega)]

/-- Slice bounds: a checked slice has exactly `stop - start` elements. -/
theorem seqSlice_length {α : Type} (s : List α) (a b : Int64) (h : seqSliceOk s a b = true) :
    ((seqSlice s a b).length : Int) = b.toInt - a.toInt := by
  simp only [seqSliceOk, decide_eq_true_eq] at h
  rw [seqSlice_length_toInt]; omega

/-- Element `j` of a checked slice is element `start + j` of its source. -/
theorem seqGetD_slice {α : Type} [Inhabited α] (s : List α) (a b j : Int64)
    (h : seqSliceOk s a b = true) (lo : 0 ≤ j.toInt) (hi : j.toInt < b.toInt - a.toInt) :
    seqGetD (seqSlice s a b) j = s.getD (a.toInt + j.toInt).toNat default := by
  simp only [seqSliceOk, decide_eq_true_eq] at h
  simp only [seqGetD, seqSlice, List.extract_eq_take_drop, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left (by omega), show a.toInt.toNat + j.toInt.toNat = (a.toInt + j.toInt).toNat by omega]

/-- Equality of extracted sequences is equality of their arrays (element-wise). -/
theorem seqEq_array {α : Type} [DecidableEq α] (s t : List α) :
    decide (s = t) = decide (s.toArray = t.toArray) := by
  simp

end SalRt.Bridge
