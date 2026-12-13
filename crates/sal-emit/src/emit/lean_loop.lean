section
variable {S T : Type}

def «$SalProof».«$vc».wp (x : Except SalRt.SalFault S) (post : S → Prop) : Prop :=
  match x with
  | .error _ => False
  | .ok s => post s

open «$SalProof».«$vc»

theorem «$SalProof».«$vc».wp_ok (s : S) (post : S → Prop) : wp (.ok s) post = post s := rfl

theorem «$SalProof».«$vc».wp_error (e : SalRt.SalFault) (post : S → Prop) : wp (.error e) post = False := rfl

theorem «$SalProof».«$vc».wp_exit (x : Except SalRt.SalFault S) (post : S → Prop) :
    wp x post = SalRt.exitWP x post := by
  cases x <;> rfl

theorem «$SalProof».«$vc».wp_bind (x : Except SalRt.SalFault S) (k : S → Except SalRt.SalFault T) (post : T → Prop) :
    wp (SalRt.bind x k) post = wp x (fun s => wp (k s) post) := by
  cases x <;> rfl

variable (inv : S → Prop) (guard : S → Except SalRt.SalFault Bool)
  (rank : S → Except SalRt.SalFault Int) (step : S → Except SalRt.SalFault S)

def «$SalProof».«$vc».both (x : Except SalRt.SalFault Bool) (y : Unit → Except SalRt.SalFault Bool) :=
  SalRt.bind x fun b => if b then y () else .ok false

theorem «$SalProof».«$vc».both_iff (x : Except SalRt.SalFault Bool) (y : Unit → Except SalRt.SalFault Bool) :
    both x y = .ok true ↔ x = .ok true ∧ y () = .ok true := by
  cases x with
  | error => simp [both]
  | ok b => cases b <;> simp [both]

variable (tests : S → Except SalRt.SalFault Bool)

-- The previous rank is also a bound on remaining iterations. Check the guard
-- before the measure: an exit never evaluates a SAL decreases expression.
def «$SalProof».«$vc».iterate : Nat → Int → S → Except SalRt.SalFault S
  | 0, _, _ => .error .contract
  | n+1, prev, x => SalRt.bind (tests x) fun ok =>
    if ok then SalRt.bind (guard x) fun b =>
      if b then SalRt.bind (rank x) fun r =>
        if 0 ≤ r ∧ r < prev then SalRt.bind (step x) (iterate n r)
        else .error .contract
      else .ok x
    else .error .contract

def «$SalProof».«$vc».loop (_ : S → Prop) (s : S) :=
  iterate guard rank step tests (2^64+1) (2^64) s

theorem «$SalProof».«$vc».rule (s : S) (post : S → Prop)
    (base : inv s ∧ tests s = .ok true)
    (progress : ∀ x, inv x → tests x = .ok true → wp (guard x) (fun b => if b then
      wp (rank x) (fun r => 0 ≤ r ∧ r < 2^64 ∧ wp (step x) (fun y =>
        (inv y ∧ tests y = .ok true) ∧ wp (rank y) (fun t => t < r))) else post x)) :
    wp (loop guard rank step tests inv s) post := by
  have aux (n : Nat) (prev : Int) (x : S) (hx : inv x ∧ tests x = .ok true)
      (hn : prev < n) (pos : 0 ≤ prev)
      (dec : prev = 2^64 ∨ wp (rank x) (fun t => t < prev)) :
      wp (iterate guard rank step tests n prev x) post := by
    induction n generalizing x prev with
    | zero => omega
    | succ n ih =>
      have h := progress x hx.1 hx.2
      rw [iterate, hx.2, SalRt.bind_ok, ite_eq_left rfl]
      cases hg : guard x with
      | error e => rw [hg] at h; exact False.elim h
      | ok b =>
        rw [hg] at h
        cases b with
        | false => exact h
        | true =>
          simp only [wp, ↓reduceIte, SalRt.bind_ok] at h ⊢
          cases hr : rank x with
          | error e => rw [hr] at h; exact False.elim h
          | ok r =>
            rw [hr] at h dec
            simp only [wp] at h dec
            have lt : r < prev := by omega
            rw [SalRt.bind_ok, ite_eq_left ⟨h.1, lt⟩]
            cases hs : step x with
            | error e => rw [hs] at h; exact False.elim h.2.2
            | ok y =>
              rw [hs] at h
              simp only [wp] at h
              exact ih r y h.2.2.1 (by omega) h.1 (.inr h.2.2.2)
  exact aux _ _ s base (by decide) (by decide) (.inl rfl)

end
attribute [local simp] «$SalProof».«$vc».both_iff «$SalProof».«$vc».wp_ok «$SalProof».«$vc».wp_error «$SalProof».«$vc».wp_bind
