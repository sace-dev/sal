import SAL.Mvs.CowOwnAccount

/-! Isolation for `Own<T>` edits: `edit` = `makeUnique` + an `rc = 1` write. Unshared, the
    write lands in place and — by exact accounting — no box can observe it; shared, it lands
    on a fresh path copy. Either way every other root, the shared snapshot included, keeps
    its value. -/

namespace SAL.CowOwn

/-- A write at a node `t` that no box links changes only `t`'s value. -/
theorem isolated_write {h h' : Heap} {t : Nat} {b : Box}
    (others : ∀ y, y ≠ t → h.shape y = h'.shape y) (unl : ∀ y c, h.shape y = some c → t ∉ c.kids)
    (ht : h'.shape t = some b) (self : t ∉ b.kids) :
    (∀ f r, r ≠ t → denote h' f r = denote h f r) ∧
      ∀ f, denote h' (f + 1) t = (b.kids.mapM (denote h f)).map (Tree.node b.words) := by
  have keep : ∀ f r, r ≠ t → denote h' f r = denote h f r := fun f r hr =>
    (denote_frame others unl f r hr).symm
  refine ⟨keep, fun f => ?_⟩
  have kids : b.kids.mapM (denote h' f) = b.kids.mapM (denote h f) :=
    mapM_congr fun k hk => keep f k fun e => self (e ▸ hk)
  simp only [denote, ht, kids]

/-- `rc = 1` in place: one write, no allocation, no count change. -/
theorem edit_inplace {h : Heap} {x : Nat} {b : Box} {w : List Int}
    (hx : h.slots x = some ⟨1, b⟩) :
    h.edit x w = some (h.set x (some ⟨1, { b with words := w }⟩), x) := by
  simp [Heap.edit, Heap.makeUnique, Heap.write, hx]

/-- Writing words never moves a count or a link. -/
theorem Heap.Accounted.write {h : Heap} {t : Nat} {b : Box} {w : List Int} {ext : List Nat}
    (acc : h.Accounted ext) (ht : h.slots t = some ⟨1, b⟩) :
    (h.set t (some ⟨1, { b with words := w }⟩)).Accounted ext := by
  intro y
  have links : (h.set t (some ⟨1, { b with words := w }⟩)).links y = h.links y :=
    sumBelow_congr _ fun z _ => by
      by_cases e : z = t
      · subst e; simp [linkTerm, Heap.shape, Heap.set, ht]
      · simp only [linkTerm, shape_set_ne e]
  have rcs : (h.set t (some ⟨1, { b with words := w }⟩)).rcOf y = h.rcOf y := by
    by_cases e : y = t
    · subst e; simp [Heap.rcOf, Heap.set, ht]
    · exact rcOf_set_ne e
  rw [links, rcs, acc y]

/-- Isolation and `rc = 1` soundness: an edit through the caller's handle `x` changes only
    its target `t` (`x` itself when unshared, a fresh copy when shared); every other root is
    observationally identical, `t` shows the new words over the same child values, and the
    books stay exact. -/
theorem edit_isolation {h h' : Heap} {x t : Nat} {w : List Int} {rest : List Nat} (wf : h.WF)
    (acc : h.Accounted (x :: rest)) (he : h.edit x w = some (h', t)) :
    ∃ b, h.shape x = some b ∧ (t = x ∧ h.rcOf x = 1 ∨ t = h.next ∧ 2 ≤ h.rcOf x) ∧
      (∀ f r, r ≠ t → denote h' f r = denote h f r) ∧
      (∀ f, denote h' (f + 1) t = (b.kids.mapM (denote h f)).map (Tree.node w)) ∧
      h'.Accounted (t :: rest) := by
  cases hs : h.slots x with
  | none => simp [Heap.edit, Heap.makeUnique, hs] at he
  | some s =>
    obtain ⟨rc, b⟩ := s
    have hxs : h.shape x = some b := by simp [Heap.shape, hs]
    refine ⟨b, hxs, ?_⟩
    match rc, hs with
    | 0, hs => simp [Heap.edit, Heap.makeUnique, hs] at he
    | 1, hs =>
      rw [edit_inplace hs] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have unl := acc.unshared wf (by simp [Heap.rcOf, hs])
      have iso := isolated_write (h' := h.set x (some ⟨1, { b with words := w }⟩))
        (b := { b with words := w })
        (fun y hy => (shape_set_ne hy).symm) unl (by simp [Heap.shape, Heap.set]) (unl x b hxs)
      exact ⟨Or.inl ⟨rfl, by simp [Heap.rcOf, hs]⟩, iso.1, iso.2, acc.write hs⟩
    | rc + 2, hs =>
      cases hm : h.makeUnique x with
      | none => simp [Heap.edit, hm] at he
      | some p =>
        obtain ⟨h1, t1⟩ := p
        have pc := makeUnique_copy hs hm
        simp [Heap.edit, hm, Heap.write, pc.copy] at he
        obtain ⟨rfl, rfl⟩ := he
        have below : ∀ y c, h.shape y = some c → ∀ k ∈ c.kids, k ≠ t1 :=
          fun y c hc k hk e => by
            have := wf.links y c hc k hk; rw [e, pc.fresh] at this; exact Nat.lt_irrefl _ this
        have iso := isolated_write (h' := h1.set t1 (some ⟨1, { b with words := w }⟩))
          (b := { b with words := w })
          (fun y hy => by rw [shape_set_ne hy, pc.others y hy])
          (fun y c hc ht => below y c hc t1 ht rfl) (by simp [Heap.shape, Heap.set])
          (fun ht => below x b hxs t1 ht rfl)
        exact ⟨Or.inr ⟨pc.fresh, by simp [Heap.rcOf, hs]⟩, iso.1, iso.2,
          (acc.makeUnique wf hs hm).write pc.copy⟩

end SAL.CowOwn
