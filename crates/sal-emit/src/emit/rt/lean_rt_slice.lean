import SAL.Extract.Rt.Seq
set_option autoImplicit false

namespace SalRt

theorem sliceLen_nonneg {α : Type} (s : Array α) : 0 ≤ (sliceLen s).toInt := by
  rw [sliceLen, Int64.toInt_ofNat_of_lt (by omega)]
  omega
grind_pattern sliceLen_nonneg => sliceLen s

/-- The FIR bounds check precedes this total store. -/
def sliceSet {α : Type} (s : Array α) (i : Int64) (v : α) : Array α :=
  if 0 ≤ i.toInt then s.setIfInBounds i.toInt.toNat v else s

@[simp] theorem sliceSet_size {α : Type} (s : Array α) (i : Int64) (v : α) :
    (sliceSet s i v).size = s.size := by
  unfold sliceSet
  split <;> simp

@[simp] theorem sliceSet_len {α : Type} (s : Array α) (i : Int64) (v : α) :
    sliceLen (sliceSet s i v) = sliceLen s := by simp [sliceLen]

@[simp] theorem sliceSet_get {α : Type} [Inhabited α] (s : Array α) (i j : Int64) (v : α) :
    arrayGetD (sliceSet s i v) j =
      if 0 ≤ i.toInt ∧ i.toInt < s.size ∧ i.toInt = max j.toInt 0 then v
      else arrayGetD s j := by
  simp only [sliceSet, arrayGetD, Array.getD_eq_getD_getElem?]
  split
  · rw [Array.getElem?_setIfInBounds]
    split
    · split
      · rw [ite_eq_left (by omega)]; rfl
      · rw [Array.getElem?_eq_none (by omega)]
        simp [show ¬ i.toInt < s.size by omega]
    · simp [show i.toInt ≠ max j.toInt 0 by omega]
  · rename_i h
    simp [h]

theorem sliceSet_get_eq {α : Type} [Inhabited α] (s : Array α) (i : Int64) (v : α)
    (lo : 0 ≤ i.toInt) (hi : i.toInt < s.size) :
    arrayGetD (sliceSet s i v) i = v := by rw [sliceSet_get, ite_eq_left (by omega)]

theorem sliceSet_get_ne {α : Type} [Inhabited α] (s : Array α) (i j : Int64) (v : α)
    (lo : 0 ≤ j.toInt) (ne : i.toInt ≠ j.toInt) :
    arrayGetD (sliceSet s i v) j = arrayGetD s j := by
  rw [sliceSet_get, ite_eq_right (by omega)]

-- Expose checked and short-circuit predicates before instantiating a range.

theorem checked_true (c : Prop) [Decidable c]
    (x : Except SalFault Bool) (e : SalFault) :
    (if c then x else .error e) = .ok true ↔ c ∧ x = .ok true := by
  split <;> simp_all

theorem and_true (c : Prop) [Decidable c]
    (x : Except SalFault Bool) :
    (if c then x else .ok false) = .ok true ↔ c ∧ x = .ok true := by
  split <;> simp_all

theorem guard_wp {β : Type} (c : Prop) [Decidable c]
    (x : Except SalFault β) (e : SalFault) (post : β → Prop) :
    exitWP (if c then x else .error e) post ↔ c ∧ exitWP x post := by
  split <;> simp_all

theorem check_wp (x : Except SalFault Bool) (P : Prop) :
    exitWP x (fun b => b = true ∧ P) ↔ x = .ok true ∧ P := by
  cases x <;> simp

theorem true_wp (x : Except SalFault Bool) :
    exitWP x (fun b => b = true) ↔ x = .ok true := by
  cases x <;> simp

end SalRt
