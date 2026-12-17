import SAL.Mvs.CowOwnEdit

/-! The iterative `Own<T>` drop: `release1` frees a box only at its last reference, a shared
    release changes no value, and the explicit-worklist loop drains within a fuel bound
    linear in the heap (counts plus links), with no recursion. -/

namespace SAL.CowOwn

@[simp] theorem set_next {h : Heap} {x : Nat} {s : Option Slot} : (h.set x s).next = h.next :=
  rfl

theorem release1_next {h : Heap} {x : Nat} : (h.release1 x).1.next = h.next := by
  unfold Heap.release1; split <;> rfl

/-- A release while shared frees nothing and changes no value. -/
theorem release_shared {h : Heap} {x rc : Nat} {b : Box} (hx : h.slots x = some ⟨rc + 2, b⟩) :
    h.release1 x = (h.set x (some ⟨rc + 1, b⟩), []) ∧
      ∀ f r, denote (h.release1 x).1 f r = denote h f r := by
  have e : h.release1 x = (h.set x (some ⟨rc + 1, b⟩), []) := by simp [Heap.release1, hx]
  refine ⟨e, ?_⟩
  rw [e]
  exact denote_congr fun y => by
    by_cases ey : y = x
    · subst ey; simp [Heap.shape, Heap.set, hx]
    · exact shape_set_ne ey

/-- The last release frees the slot — words, secret payloads included, are gone — and hands
    each child link (one counted reference apiece) to the worklist. -/
theorem release_last {h : Heap} {x : Nat} {b : Box} (hx : h.slots x = some ⟨1, b⟩) :
    h.release1 x = (h.set x none, b.kids) := by simp [Heap.release1, hx]

def Heap.Tail (h : Heap) : Prop := ∀ y, h.next ≤ y → h.slots y = none

theorem release1_tail {h : Heap} {x : Nat} (tail : h.Tail) : (h.release1 x).1.Tail := by
  intro y hy
  rw [release1_next] at hy
  have hn := tail y hy
  by_cases e : y = x
  · subst e; simp [Heap.release1, hn]
  · unfold Heap.release1; split <;> simp [Heap.set, e, hn]

/-- Drop potential of one slot: its count plus its child links. -/
def term (h : Heap) (z : Nat) : Nat := ((h.slots z).map fun s => s.rc + s.box.kids.length).getD 0

def weight (h : Heap) : Nat := sumBelow (term h) h.next

/-- Every release step pays for the work it queues. -/
theorem release1_weight {h : Heap} {x : Nat} (tail : h.Tail) :
    weight (h.release1 x).1 + (h.release1 x).2.length ≤ weight h := by
  cases hs : h.slots x with
  | none => simp [Heap.release1, hs]
  | some s =>
    obtain ⟨rc, b⟩ := s
    have hl : x < h.next := Nat.lt_of_not_le fun g => by simp [tail x g] at hs
    have upd : ∀ s', sumBelow (term (h.set x s')) h.next + term h x =
        sumBelow (term h) h.next + term (h.set x s') x := fun s' => by
      have u := sumBelow_update (g := term h) (g' := term (h.set x s')) (x := x)
        (fun z hz => by simp [term, Heap.set, hz]) h.next
      simpa [hl] using u
    have tx : term h x = rc + b.kids.length := by simp [term, hs]
    match rc, hs with
    | 0, hs => simp [Heap.release1, hs]
    | 1, hs =>
      have u := upd none
      have t0 : term (h.set x none) x = 0 := by simp [term, Heap.set]
      rw [release_last hs]; simp only [weight, set_next]; omega
    | rc + 2, hs =>
      have u := upd (some ⟨rc + 1, b⟩)
      have t1 : term (h.set x (some ⟨rc + 1, b⟩)) x = rc + 1 + b.kids.length := by
        simp [term, Heap.set]
      rw [(release_shared hs).1]; simp only [weight, set_next, List.length_nil]; omega

/-- The worklist drop terminates: fuel `weight h + |work|` (linear in the heap) empties the
    worklist. `dropLoop` makes only tail calls, so the stack stays `O(1)`. -/
theorem dropLoop_drains : ∀ (fuel : Nat) (h : Heap) (work : List Nat), h.Tail →
    weight h + work.length ≤ fuel → (h.dropLoop fuel work).2 = []
  | 0, _, [], _, _ => rfl
  | 0, _, _ :: _, _, hf => by simp only [List.length_cons] at hf; omega
  | _ + 1, _, [], _, _ => rfl
  | f + 1, h, x :: work, tail, hf => by
    have w := release1_weight (x := x) tail
    simp only [Heap.dropLoop]
    refine dropLoop_drains f _ _ (release1_tail tail) ?_
    simp only [List.length_cons, List.length_append] at hf ⊢
    omega

end SAL.CowOwn
