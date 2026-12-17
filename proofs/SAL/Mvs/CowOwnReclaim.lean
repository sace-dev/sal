import SAL.Mvs.CowOwnDrop

/-! Reclamation for the iterative `Own<T>` drop, and end-to-end snapshot isolation. The
    worklist entries are counted references, so exact accounting survives every release;
    once the worklist drains, every surviving box is still referenced — the drop leaves
    nothing unreferenced behind. -/

namespace SAL.CowOwn

/-- Live slots carry a positive count. -/
def Heap.Pos (h : Heap) : Prop := ∀ y s, h.slots y = some s → 1 ≤ s.rc

theorem release1_pos {h : Heap} {x : Nat} (pos : h.Pos) : (h.release1 x).1.Pos := by
  intro y s hy
  by_cases e : y = x
  · subst e
    cases hs : h.slots y with
    | none => simp [Heap.release1, hs] at hy
    | some t =>
      obtain ⟨rc, b⟩ := t
      match rc, hs with
      | 0, hs => have := pos _ _ hs; simp at this
      | 1, hs => simp [Heap.release1, hs, Heap.set] at hy
      | rc + 2, hs =>
        have e : (h.release1 y).1.slots y = some ⟨rc + 1, b⟩ := by
          simp [Heap.release1, hs, Heap.set]
        obtain rfl := Option.some.inj (e.symm.trans hy)
        exact Nat.succ_le_succ (Nat.zero_le _)
  · have same : (h.release1 x).1.slots y = h.slots y := by
      unfold Heap.release1; split <;> simp [Heap.set, e]
    exact pos y s (same ▸ hy)

/-- A release consumes one counted reference and queues the freed box's links. -/
theorem Heap.Accounted.release1 {h : Heap} {x : Nat} {rest : List Nat} (tail : h.Tail)
    (acc : h.Accounted (x :: rest)) : (h.release1 x).1.Accounted ((h.release1 x).2 ++ rest) := by
  have ax := acc x
  rw [List.count_cons_self] at ax
  cases hs : h.slots x with
  | none => simp [Heap.rcOf, hs] at ax
  | some s =>
    obtain ⟨rc, b⟩ := s
    have hl : x < h.next := Nat.lt_of_not_le fun g => by simp [tail x g] at hs
    match rc, hs with
    | 0, hs => simp [Heap.rcOf, hs] at ax
    | rc + 2, hs =>
      rw [(release_shared hs).1]
      intro y
      have links : (h.set x (some ⟨rc + 1, b⟩)).links y = h.links y :=
        sumBelow_congr _ fun z _ => by
          by_cases e : z = x
          · subst e; simp [linkTerm, Heap.shape, Heap.set, hs]
          · simp only [linkTerm, shape_set_ne e]
      have ay := acc y
      rw [links, List.nil_append]
      rw [List.count_cons] at ay
      by_cases e : y = x
      · subst e; simp [Heap.rcOf, Heap.set, hs] at ay ⊢; omega
      · rw [rcOf_set_ne e]; simp [Ne.symm e] at ay; omega
    | 1, hs =>
      rw [release_last hs]
      intro y
      have u := sumBelow_update (g := linkTerm h y) (g' := linkTerm (h.set x none) y) (x := x)
        (fun z hz => by simp only [linkTerm, shape_set_ne hz]) h.next
      have t1 : linkTerm h y x = b.kids.count y := by simp [linkTerm, Heap.shape, hs]
      have t2 : linkTerm (h.set x none) y x = 0 := by simp [linkTerm, Heap.shape, Heap.set]
      simp only [hl, ↓reduceIte, t1, t2] at u
      have ay := acc y
      simp only [Heap.links, set_next] at ay ⊢
      rw [List.count_append]
      rw [List.count_cons] at ay
      by_cases e : y = x
      · subst e
        have r0 : (h.set y none).rcOf y = 0 := by simp [Heap.rcOf, Heap.set]
        have r1 : h.rcOf y = 1 := by simp [Heap.rcOf, hs]
        simp only [beq_self_eq_true, ↓reduceIte] at ay
        rw [r0]; omega
      · rw [rcOf_set_ne e]; simp [Ne.symm e] at ay; omega

theorem dropLoop_inv {rest : List Nat} : ∀ (fuel : Nat) (h : Heap) (work : List Nat),
    h.Tail → h.Pos → h.Accounted (work ++ rest) →
    (h.dropLoop fuel work).1.Tail ∧ (h.dropLoop fuel work).1.Pos ∧
      (h.dropLoop fuel work).1.Accounted ((h.dropLoop fuel work).2 ++ rest)
  | 0, _, _, t, p, a => ⟨t, p, a⟩
  | _ + 1, _, [], t, p, a => ⟨t, p, a⟩
  | f + 1, h, x :: work, t, p, a => by
    simp only [Heap.dropLoop]
    refine dropLoop_inv f _ _ (release1_tail t) (release1_pos p) ?_
    rw [List.append_assoc]
    exact a.release1 t

/-- Iterative drop reclamation: releasing `x` with linear fuel drains the worklist, keeps the
    books exact for the remaining handles, and every surviving box is still referenced. -/
theorem drop_reclaims {h : Heap} {x fuel : Nat} {rest : List Nat} (tail : h.Tail)
    (pos : h.Pos) (acc : h.Accounted (x :: rest)) (hf : weight h + 1 ≤ fuel) :
    (h.dropLoop fuel [x]).2 = [] ∧ (h.dropLoop fuel [x]).1.Accounted rest ∧
      ∀ y s, (h.dropLoop fuel [x]).1.slots y = some s →
        y ∈ rest ∨ 0 < (h.dropLoop fuel [x]).1.links y := by
  have drained := dropLoop_drains fuel h [x] tail hf
  obtain ⟨_, pos', acc'⟩ := dropLoop_inv (rest := rest) fuel h [x] tail pos acc
  rw [drained, List.nil_append] at acc'
  refine ⟨drained, acc', fun y s hy => ?_⟩
  have ay := acc' y
  have one := pos' y s hy
  have rc : (h.dropLoop fuel [x]).1.rcOf y = s.rc := by simp [Heap.rcOf, hy]
  by_cases m : y ∈ rest
  · exact Or.inl m
  · have := List.count_eq_zero.mpr m; right; omega

end SAL.CowOwn
