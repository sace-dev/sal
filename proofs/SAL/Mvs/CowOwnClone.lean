import SAL.Mvs.CowOwnFrame

/-! `clone` and `makeUnique`: `O(1)` aliasing preserves every value, an unshared box is
    reused in place, and a shared one is path-copied (one node, child links retained) while
    every pre-existing root keeps its value. -/

namespace SAL.CowOwn

/-- Ids at or past `next` are free and every box links only ids below `next`. -/
structure Heap.WF (h : Heap) : Prop where
  fresh : ∀ y, h.next ≤ y → h.slots y = none
  links : ∀ y b, h.shape y = some b → ∀ k ∈ b.kids, k < h.next

theorem alloc_shape_ne {h : Heap} {s : Slot} {y : Nat} (hy : y ≠ h.next) :
    (h.alloc s).shape y = h.shape y := by simp [Heap.alloc, Heap.shape, hy]

theorem alloc_rcOf_ne {h : Heap} {s : Slot} {y : Nat} (hy : y ≠ h.next) :
    (h.alloc s).rcOf y = h.rcOf y := by simp [Heap.alloc, Heap.rcOf, hy]

/-- `sal_rt_own_clone`: only the count of `x` moves (`O(1)`), and no value changes. -/
theorem clone_value_semantics {h h' : Heap} {x : Nat} (hr : h.retain x = some h') :
    (∀ y, y ≠ x → h'.slots y = h.slots y) ∧ h'.rcOf x = h.rcOf x + 1 ∧
      ∀ f r, denote h' f r = denote h f r := by
  obtain ⟨_, shapes, rcs⟩ := retain_spec hr
  refine ⟨fun y hy => ?_, by simp [rcs], denote_congr shapes⟩
  unfold Heap.retain at hr
  cases hs : h.slots x with
  | none => simp [hs] at hr
  | some s => simp only [hs, Option.map] at hr; cases hr; simp [Heap.set, hy]

/-- `rc = 1`: `makeUnique` is the identity (no allocation, no count change). -/
theorem makeUnique_inplace {h : Heap} {x : Nat} {b : Box} (hx : h.slots x = some ⟨1, b⟩) :
    h.makeUnique x = some (h, x) := by simp [Heap.makeUnique, hx]

structure PathCopy (h h' : Heap) (x t rc : Nat) (b : Box) : Prop where
  fresh : t = h.next
  grows : h'.next = h.next + 1
  copy : h'.slots t = some ⟨1, b⟩
  others : ∀ y, y ≠ t → h'.shape y = h.shape y
  counts : ∀ y, y ≠ t → h'.rcOf y = (if y = x then rc + 1 else h.rcOf y) + b.kids.count y

/-- `rc ≥ 2`: one fresh node copies the box (secret mark included), the original loses one
    count, each direct child link gains one, and no other box is touched. -/
theorem makeUnique_copy {h h' : Heap} {x t rc : Nat} {b : Box}
    (hx : h.slots x = some ⟨rc + 2, b⟩) (hm : h.makeUnique x = some (h', t)) :
    PathCopy h h' x t rc b := by
  simp only [Heap.makeUnique, hx] at hm
  cases hk : (h.set x (some ⟨rc + 1, b⟩)).retainAll b.kids with
  | none => simp [hk] at hm
  | some m =>
    simp only [hk, Option.map, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨nx, sh, rcs⟩ := retainAll_spec hk
    refine ⟨nx, by simp [Heap.alloc, nx]; rfl, by simp [Heap.alloc], fun y hy => ?_,
      fun y hy => ?_⟩
    · rw [alloc_shape_ne hy, sh]
      by_cases e : y = x
      · subst e; simp [Heap.shape, Heap.set, hx]
      · exact shape_set_ne e
    · rw [alloc_rcOf_ne hy, rcs]
      by_cases e : y = x
      · subst e; simp [Heap.rcOf, Heap.set]
      · simp [rcOf_set_ne e, e]

/-- Path copy is observationally pure: every pre-existing root (the shared snapshot `x`
    included) keeps its value, and the private copy `t` denotes the same tree as `x`. -/
theorem makeUnique_values {h h' : Heap} {x t rc : Nat} {b : Box} (wf : h.WF)
    (hx : h.slots x = some ⟨rc + 2, b⟩) (hm : h.makeUnique x = some (h', t)) :
    (∀ f r, r ≠ t → denote h' f r = denote h f r) ∧ ∀ f, denote h' f t = denote h f x := by
  have pc := makeUnique_copy hx hm
  have hxs : h.shape x = some b := by simp [Heap.shape, hx]
  have below : ∀ y c, h.shape y = some c → ∀ k ∈ c.kids, k ≠ t := fun y c hc k hk e => by
    have := wf.links y c hc k hk
    rw [e, pc.fresh] at this
    exact Nat.lt_irrefl _ this
  have keep : ∀ f r, r ≠ t → denote h' f r = denote h f r := fun f r hr =>
    (denote_frame (fun y hy => (pc.others y hy).symm) (fun y c hc ht => below y c hc t ht rfl)
      f r hr).symm
  refine ⟨keep, fun f => ?_⟩
  cases f with
  | zero => rfl
  | succ f =>
    have hts : h'.shape t = some b := by simp [Heap.shape, pc.copy]
    have kids : b.kids.mapM (denote h' f) = b.kids.mapM (denote h f) :=
      mapM_congr fun k hk => keep f k (below x b hxs k hk)
    simp only [denote, hxs, hts, kids]

/-- Path copy keeps the heap well formed (so edits chain). -/
theorem makeUnique_wf {h h' : Heap} {x t rc : Nat} {b : Box} (wf : h.WF)
    (hx : h.slots x = some ⟨rc + 2, b⟩) (hm : h.makeUnique x = some (h', t)) : h'.WF := by
  have pc := makeUnique_copy hx hm
  have hxs : h.shape x = some b := by simp [Heap.shape, hx]
  refine ⟨fun y hy => ?_, fun y c hc k hk => ?_⟩
  · have := pc.fresh; have := pc.grows
    have hn : h.slots y = none := wf.fresh y (by omega)
    have sh := pc.others y (by omega)
    cases e : h'.slots y with
    | none => rfl
    | some _ => simp [Heap.shape, e, hn] at sh
  · rw [pc.grows]
    by_cases e : y = t
    · subst e
      simp [Heap.shape, pc.copy] at hc
      subst hc
      exact Nat.lt_succ_of_lt (wf.links x _ hxs k hk)
    · rw [pc.others y e] at hc
      exact Nat.lt_succ_of_lt (wf.links y c hc k hk)

end SAL.CowOwn
