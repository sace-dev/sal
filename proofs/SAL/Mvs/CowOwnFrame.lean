import SAL.Mvs.CowOwnModel

/-! Frame lemmas for the copy-on-write `Own<T>` model: count-only changes preserve every
    value, and a write at an unlinked node is invisible from every other root. -/

namespace SAL.CowOwn

theorem mapM_congr {f g : Nat → Option Tree} : ∀ {l : List Nat}, (∀ k ∈ l, f k = g k) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | k :: ks, h => by
    have tail : ks.mapM f = ks.mapM g := mapM_congr fun j hj => h j (List.mem_cons_of_mem k hj)
    simp [List.mapM_cons, h k (by simp), tail]

/-- Frame: two heaps agreeing on the shape of every node other than `x`, where no box of
    the first links `x`, give every root `r ≠ x` the same value. -/
theorem denote_frame {h₁ h₂ : Heap} {x : Nat} (same : ∀ y, y ≠ x → h₁.shape y = h₂.shape y)
    (unlinked : ∀ y b, h₁.shape y = some b → x ∉ b.kids) :
    ∀ f r, r ≠ x → denote h₁ f r = denote h₂ f r := by
  intro f
  induction f with
  | zero => intro r _; rfl
  | succ f ih =>
    intro r hr
    simp only [denote, ← same r hr]
    cases hs : h₁.shape r with
    | none => rfl
    | some b =>
      have : b.kids.mapM (denote h₁ f) = b.kids.mapM (denote h₂ f) :=
        mapM_congr fun k hk => ih k fun e => unlinked r b hs (e ▸ hk)
      simp [this]

/-- Value semantics of count-only changes: equal shapes everywhere give equal values. -/
theorem denote_congr {h₁ h₂ : Heap} (same : ∀ y, h₁.shape y = h₂.shape y) :
    ∀ f r, denote h₁ f r = denote h₂ f r := by
  intro f
  induction f with
  | zero => intro r; rfl
  | succ f ih =>
    intro r
    simp only [denote, same r]
    cases h₂.shape r with
    | none => rfl
    | some b => simp [mapM_congr fun k _ => ih k]


theorem shape_set_ne {h : Heap} {x y : Nat} {s : Option Slot} (hy : y ≠ x) :
    (h.set x s).shape y = h.shape y := by
  simp [Heap.shape, Heap.set, hy]

theorem rcOf_set_ne {h : Heap} {x y : Nat} {s : Option Slot} (hy : y ≠ x) :
    (h.set x s).rcOf y = h.rcOf y := by
  simp [Heap.rcOf, Heap.set, hy]

/-- `retain` is `O(1)`: one count goes up, no box and no other slot changes. -/
theorem retain_spec {h h' : Heap} {x : Nat} (hr : h.retain x = some h') :
    h'.next = h.next ∧ (∀ y, h'.shape y = h.shape y) ∧
      ∀ y, h'.rcOf y = h.rcOf y + if y = x then 1 else 0 := by
  unfold Heap.retain at hr
  cases hs : h.slots x with
  | none => simp [hs] at hr
  | some s =>
    simp only [hs, Option.map] at hr
    cases hr
    refine ⟨rfl, fun y => ?_, fun y => ?_⟩
    · by_cases e : y = x
      · subst e; simp [Heap.shape, Heap.set, hs]
      · exact shape_set_ne e
    · by_cases e : y = x
      · subst e; simp [Heap.rcOf, Heap.set, hs]
      · simp [rcOf_set_ne e, e]

theorem retainAll_spec : ∀ {h h' : Heap} {ks : List Nat}, h.retainAll ks = some h' →
    h'.next = h.next ∧ (∀ y, h'.shape y = h.shape y) ∧
      ∀ y, h'.rcOf y = h.rcOf y + ks.count y
  | h, h', [], hr => by
    simp only [Heap.retainAll, Option.some.injEq] at hr
    subst hr; simp
  | h, h', k :: ks, hr => by
    simp only [Heap.retainAll] at hr
    cases hk : h.retain k with
    | none => simp [hk] at hr
    | some m =>
      simp only [hk, Option.bind] at hr
      obtain ⟨n1, s1, r1⟩ := retain_spec hk
      obtain ⟨n2, s2, r2⟩ := retainAll_spec hr
      refine ⟨n2.trans n1, fun y => (s2 y).trans (s1 y), fun y => ?_⟩
      rw [r2, r1, List.count_cons]
      by_cases e : y = k
      · subst e; simp; omega
      · simp [e, Ne.symm e]

end SAL.CowOwn
