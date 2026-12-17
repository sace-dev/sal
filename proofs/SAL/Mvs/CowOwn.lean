import SAL.Mvs.CowOwnReclaim

/-!
# Copy-on-write `Own<T>` (Wave 3A)

Proof index for the reference-counted `Own<T>` model shared by `runtime/own.rs` and
`wasm/heap_own.rs` (`SAL.Mvs.CowOwnModel`):

* value semantics — `clone_value_semantics` (`O(1)`: one count, no value moves),
  `makeUnique_values` (a path copy preserves every pre-existing root, the copy denotes the
  same tree), `makeUnique_copy` (one node, `rc - 1` on the original, `+1` per child link);
* isolation — `edit_isolation`, `clone_edit_snapshot` (editing a shared clone leaves the
  snapshot observationally identical);
* `rc = 1` in-place soundness — `edit_inplace`, `Heap.Accounted.unshared` (under exact
  accounting no box links an `rc = 1` node, so the in-place write is unobservable);
* iterative drop reclamation — `release_shared`, `release_last`, `dropLoop_drains` (linear
  fuel), `drop_reclaims` (exact books, nothing unreferenced survives).
-/

namespace SAL.CowOwn

theorem retain_wf {h h' : Heap} {x : Nat} (wf : h.WF) (hr : h.retain x = some h') : h'.WF := by
  obtain ⟨nx, sh, _⟩ := retain_spec hr
  obtain ⟨same, _, _⟩ := clone_value_semantics hr
  refine ⟨fun y hy => ?_, fun y b hb => ?_⟩
  · rw [nx] at hy
    by_cases e : y = x
    · subst e; simp [Heap.retain, wf.fresh y hy] at hr
    · rw [same y e]; exact wf.fresh y hy
  · rw [nx]; rw [sh] at hb; exact wf.links y b hb

/-- Snapshot isolation end to end: clone the caller's handle `x`, then edit through it. The
    edit lands on a fresh copy `t ≠ x`, the snapshot `x` is observationally identical to the
    value before the clone, and both handles stay exactly accounted. -/
theorem clone_edit_snapshot {h h1 h2 : Heap} {x t : Nat} {w : List Int} {rest : List Nat}
    (wf : h.WF) (acc : h.Accounted (x :: rest)) (hr : h.retain x = some h1)
    (he : h1.edit x w = some (h2, t)) :
    t ≠ x ∧ (∀ f, denote h2 f x = denote h f x) ∧ h2.Accounted (t :: x :: rest) := by
  have wf1 := retain_wf wf hr
  have acc1 := acc.retain hr
  obtain ⟨_, _, tgt, keep, _, acc2⟩ := edit_isolation wf1 acc1 he
  have two : 2 ≤ h1.rcOf x := by
    have := acc1 x; simp only [List.count_cons_self] at this; omega
  have live : x < h1.next := Nat.lt_of_not_le fun g => by
    simp [Heap.rcOf, wf1.fresh x g] at two
  have tx : t ≠ x := by
    rcases tgt with ⟨_, one⟩ | ⟨e, _⟩
    · omega
    · omega
  exact ⟨tx, fun f => (keep f x (Ne.symm tx)).trans ((clone_value_semantics hr).2.2 f x), acc2⟩

end SAL.CowOwn
