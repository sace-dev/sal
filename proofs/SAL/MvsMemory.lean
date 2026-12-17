import SAL.Mvs.Ownership
import SAL.Mvs.Examples
import SAL.Mvs.CowOwn

namespace SAL.Mvs

/-- Every typed call has disjoint exclusive roots. Immediately before a
    physical edit, its target has one owner and no other root points there:
    unique ownership (`rc = 1`) mutates in place with zero allocation, while
    shared ownership (`rc > 1`) CoW-clones and leaves the shared block intact. -/
theorem mvs_no_aliasing (typed : WellTyped context program post) :
    ExclusiveCalls program ∧
      ∀ (heap : Heap) (before after : List Cell) (id : Nat) (payload : Payload),
        Accounts heap (before ++ .buffer id payload :: after) →
        ∃ isolated target, heap.isolate id = .ok (isolated, target) ∧
          isolated.blocks[target]? = some (.buffer 0 payload) ∧
          liveReferences ((before ++ after).map Cell.ref) target = 0 ∧
          Accounts isolated (before ++ .buffer target payload :: after) ∧
          IsolateSpec heap isolated id target payload
            (liveReferences ((before ++ after).map Cell.ref) id) := by
  exact ⟨typed.exclusive, fun _ _ _ _ _ account => isolate_frame account⟩

/-- Explicit two-branch CoW isolation theorem distinguishing `rc = 1` in-place
    mutation (`target = id ∧ isolated = heap`) from `rc > 1` CoW clone
    (`target = heap.next ≠ id`, allocating one fresh block and decrementing `id`). -/
theorem mvs_cow_inplace_or_clone {id : Nat}
    (h : Accounts heap (before ++ .buffer id payload :: after)) :
    ∃ isolated target, heap.isolate id = .ok (isolated, target) ∧
      (liveReferences ((before ++ after).map Cell.ref) id = 0 →
        target = id ∧ isolated = heap ∧ isolated.next = heap.next) ∧
      (∀ k, liveReferences ((before ++ after).map Cell.ref) id = k + 1 →
        target = heap.next ∧ target ≠ id ∧ isolated.next = heap.next + 1 ∧
        isolated.blocks[id]? = some (.buffer k payload)) := by
  obtain ⟨isolated, target, iso, _, _, _, inPlace, clone⟩ := isolate_frame h
  exact ⟨isolated, target, iso, inPlace, clone⟩

/-- Both evaluators return along the same path. The returned value, when
    present, is the first slot of the identical observed final store. -/
theorem mvs_cow_value_semantics (h : Accounts heap slots)
    (typed : WellTyped (slots.map Cell.type) program post) :
    ∃ heapResult valueResult,
      evalHeap program (heap, slots.map Cell.ref) = .ok heapResult ∧
      evalValue program (slots.map Cell.value) = .ok valueResult ∧
      heapResult.returned = valueResult.returned ∧
      observeStore heapResult.state.1 heapResult.state.2 = .ok valueResult.state.2 := by
  obtain ⟨run⟩ := simulate h typed
  exact ⟨_, _, run.heapEval, run.valueEval, rfl, run.accounts.observe_store⟩

/-- A typed evaluation finishes without fault and has exact reference counts.
    A closed result owns no heap blocks, including after early-return unwinding. -/
theorem mvs_zero_gc_memory_safety (h : Accounts heap slots)
    (typed : WellTyped (slots.map Cell.type) program post) :
    ∃ (outcome : Outcome Heap Ref) (finalSlots : List Cell),
      evalHeap program (heap, slots.map Cell.ref) = .ok outcome ∧
      outcome.state.2 = finalSlots.map Cell.ref ∧
      post outcome.returned (finalSlots.map Cell.type) ∧
      (∀ key, liveReferences outcome.state.2 key =
        (outcome.state.1.blocks[key]?.map Block.rc).getD 0) ∧
      (ClosedPost outcome.returned (finalSlots.map Cell.type) → outcome.state.1.blocks = ∅) := by
  obtain ⟨run⟩ := simulate h typed
  exact ⟨_, _, run.heapEval, rfl, run.postHolds, run.accounts.refcount,
    fun closed => run.accounts.noBlocks (claims_closed closed)⟩

/-- The dynamic closed-scope leak check succeeds for typed closed programs. -/
theorem closed_scope_frees_all (typed : WellTyped [] program ClosedPost) :
    ∃ outcome, evalClosedHeap program = .ok outcome ∧ outcome.state.1.blocks = ∅ := by
  obtain ⟨outcome, _, executed, _, closed, _, empty⟩ :=
    mvs_zero_gc_memory_safety Accounts.empty typed
  have freed := empty closed
  refine ⟨outcome, ?_, freed⟩
  change evalHeap program (Heap.empty, []) = .ok outcome at executed
  simp [evalClosedHeap, executed, Heap.finish, freed]

/-- Taking and returning a must move its original block and obligation.
    Consuming it erases that very block and a second release faults. -/
theorem mvs_must_payload_conservation {id : Nat}
    (h : Accounts heap (before ++ .must id payload :: after)) :
    MustTransfer heap before after id payload :=
  must_transfer h

/-- Whole-program `must` return transfer with monotonic heap evolution. -/
theorem mvs_returned_must {id : Nat} (h : Accounts heap slots)
    (typed : WellTyped (slots.map Cell.type) program post)
    (returned : evalHeap program (heap, slots.map Cell.ref) =
      .ok ⟨true, finalHeap, some (.must id) :: rest⟩) :
    HeapEvolves heap finalHeap ∧
      ∃ payload frame, rest = frame.map Cell.ref ∧ MustTransfer finalHeap [] frame id payload :=
  returned_must h typed returned

/-- Whole-program `must` payload identity: if an input slot holds `.must id origPayload`
    and `evalHeap` finishes with `id` still allocated, its block is unchanged. -/
theorem mvs_must_payload_preserved {id : Nat} (h : Accounts heap slots)
    (member : .must id origPayload ∈ slots)
    (executed : evalHeap program (heap, slots.map Cell.ref) = .ok outcome)
    (stillLive : outcome.state.1.blocks[id]? = some b) :
    b = .must origPayload :=
  must_payload_preserved h member executed stillLive

/-- Negative linearity: dropping an unconsumed `must` faults. -/
theorem mvs_must_cannot_drop (h : Heap) (id : Nat) :
    heapDrop h (some (.must id)) = .error .unconsumedMust := rfl

/-- Negative linearity: copying a `must` faults. -/
theorem mvs_must_cannot_copy (h : Heap) (id : Nat) :
    heapSlot .copy h (some (.must id)) = .error .wrongType := rfl

/-- Negative linearity: every live `must` block has exactly one live reference. -/
theorem mvs_must_unique_ref (h : Accounts heap slots)
    (live : heap.blocks[key]? = some (.must payload)) :
    liveReferences (slots.map Cell.ref) key = 1 := by
  simpa [live, Block.rc] using h.refcount key

end SAL.Mvs
