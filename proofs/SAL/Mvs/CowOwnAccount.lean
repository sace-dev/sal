import SAL.Mvs.CowOwnClone

/-! Exact reference accounting for the copy-on-write `Own<T>` heap: every count equals the
    box links into the slot plus the external handles (stack values, roots, the drop
    worklist). `clone` and path copying preserve it, and under it an `rc = 1` box is linked
    by no box — the fact that makes an in-place write unobservable. -/

namespace SAL.CowOwn

/-- `∑_{z < n} g z`. -/
def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow g n + g n

theorem le_sumBelow {g : Nat → Nat} {z : Nat} : ∀ n, z < n → g z ≤ sumBelow g n
  | 0, hl => absurd hl (Nat.not_lt_zero _)
  | n + 1, hl => by
    simp only [sumBelow]
    by_cases e : z = n
    · subst e; omega
    · have := le_sumBelow (g := g) (z := z) n (by omega); omega

theorem sumBelow_congr {g g' : Nat → Nat} : ∀ n, (∀ z, z < n → g z = g' z) →
    sumBelow g n = sumBelow g' n
  | 0, _ => rfl
  | n + 1, same => by
    simp only [sumBelow, same n (by omega), sumBelow_congr n fun z hz => same z (by omega)]

/-- Changing the term at `x < n` changes the sum by exactly that term. -/
theorem sumBelow_update {g g' : Nat → Nat} {x : Nat} (same : ∀ z, z ≠ x → g' z = g z) :
    ∀ n, sumBelow g' n + (if x < n then g x else 0) = sumBelow g n + (if x < n then g' x else 0)
  | 0 => by simp [sumBelow]
  | n + 1 => by
    have ih := sumBelow_update same n
    simp only [sumBelow]
    by_cases e : n = x
    · subst e; split <;> split at ih <;> omega
    · have := same n e; split <;> split at ih <;> omega

/-- Box links from slot `z` into `y`. -/
def linkTerm (h : Heap) (y z : Nat) : Nat := ((h.shape z).map fun b => b.kids.count y).getD 0

def Heap.links (h : Heap) (y : Nat) : Nat := sumBelow (linkTerm h y) h.next

def Heap.Accounted (h : Heap) (ext : List Nat) : Prop :=
  ∀ y, h.rcOf y = h.links y + ext.count y

/-- `rc = 1` while the caller holds `x`: no box links `x`. -/
theorem Heap.Accounted.unshared {h : Heap} {x : Nat} {rest : List Nat} (wf : h.WF)
    (acc : h.Accounted (x :: rest)) (one : h.rcOf x = 1) :
    ∀ y b, h.shape y = some b → x ∉ b.kids := by
  intro y b hb hx
  have hy : y < h.next := Nat.lt_of_not_le fun g => by simp [Heap.shape, wf.fresh y g] at hb
  have h1 := le_sumBelow (g := linkTerm h x) h.next hy
  have h2 := List.count_pos_iff.mpr hx
  have h3 := acc x
  simp only [linkTerm, hb, Option.map, Option.getD] at h1
  simp only [Heap.links, List.count_cons_self] at h3
  omega

/-- `clone` hands out one more external handle and keeps the books exact. -/
theorem Heap.Accounted.retain {h h' : Heap} {x : Nat} {ext : List Nat} (acc : h.Accounted ext)
    (hr : h.retain x = some h') : h'.Accounted (x :: ext) := by
  obtain ⟨nx, sh, rcs⟩ := retain_spec hr
  intro y
  have links : h'.links y = h.links y := by
    unfold Heap.links; rw [nx]; exact sumBelow_congr _ fun z _ => by simp only [linkTerm, sh]
  rw [rcs, links, acc y, List.count_cons]
  by_cases e : y = x
  · subst e; simp; omega
  · simp [e, Ne.symm e]

/-- Path copy moves the caller's handle from `x` to the private copy `t`: the books stay
    exact (one count off `x`, one per child link, `rc = 1` on `t`). -/
theorem Heap.Accounted.makeUnique {h h' : Heap} {x t rc : Nat} {b : Box} {rest : List Nat}
    (wf : h.WF) (acc : h.Accounted (x :: rest)) (hx : h.slots x = some ⟨rc + 2, b⟩)
    (hm : h.makeUnique x = some (h', t)) : h'.Accounted (t :: rest) := by
  have pc := makeUnique_copy hx hm
  have hxs : h.shape x = some b := by simp [Heap.shape, hx]
  have links : ∀ y, h'.links y = h.links y + b.kids.count y := fun y => by
    have below : sumBelow (linkTerm h' y) h.next = sumBelow (linkTerm h y) h.next :=
      sumBelow_congr _ fun z hz => by simp only [linkTerm, pc.others z (by have := pc.fresh; omega)]
    have top : linkTerm h' y h.next = b.kids.count y := by
      rw [← pc.fresh]; simp [linkTerm, Heap.shape, pc.copy]
    simp only [Heap.links, pc.grows, sumBelow, below, top]
  intro y
  have ay := acc y
  rw [links, List.count_cons]
  by_cases e : y = t
  · subst e
    have dead : h.rcOf y = 0 := by
      simp [Heap.rcOf, wf.fresh y (by rw [pc.fresh]; exact Nat.le_refl _)]
    have kt : b.kids.count y = 0 := List.count_eq_zero.mpr fun k => by
      have := wf.links x b hxs y k; rw [pc.fresh] at this; exact Nat.lt_irrefl _ this
    have one : h'.rcOf y = 1 := by simp [Heap.rcOf, pc.copy]
    have xy : x ≠ y := fun e => by subst e; simp [Heap.rcOf, hx] at dead
    rw [List.count_cons] at ay
    simp [xy, dead] at ay; simp [one, kt]; omega
  · rw [pc.counts y e]
    rw [List.count_cons] at ay
    by_cases ex : y = x
    · subst ex; simp [Heap.rcOf, hx] at ay; simp [Ne.symm e]; omega
    · simp [ex, Ne.symm e, Ne.symm ex] at ay ⊢; omega

end SAL.CowOwn
