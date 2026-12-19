import SAL.Prove.Interval

/-!
# Tier 0 call-site `requires`

At a call `f(args)` Tier 0 walks the callee's `requires` clause over the abstract values of the
arguments: each argument is evaluated in the caller's interval environment `ρ`, and the clause
body is then evaluated in the environment `ρ'` binding the callee parameters to those
intervals. When every argument and the clause body succeed, the arguments do not trap and the
clause body, run on the concrete argument values, lands in the computed interval: a certified
call-site `requires` holds at run time. A failed abstract step (`none`) proves nothing.
-/

namespace SAL.Prove

/-- The concrete argument values of a call (`0` for an argument that traps). -/
def argVals (w : Width) (env : Nat → Int) (args : Nat → Ex) (p : Nat) : Int :=
  (eval w env (args p)).getD 0

/-- A Tier 0 call-site `requires` success is a proof over the concrete arguments. -/
theorem tier0_requires_sound (w : Width) (ρ ρ' : Nat → Iv) (env : Nat → Int)
    (hρ : ∀ x, (ρ x).mem (env x)) (args : Nat → Ex)
    (hargs : ∀ p, absEval w ρ (args p) = some (ρ' p)) (body : Ex) (i : Iv)
    (h : absEval w ρ' body = some i) :
    (∀ p, eval w env (args p) = some (argVals w env args p)) ∧
      ∃ v, eval w (argVals w env args) body = some v ∧ i.mem v := by
  have hm : ∀ p, eval w env (args p) = some (argVals w env args p) ∧
      (ρ' p).mem (argVals w env args p) := by
    intro p
    obtain ⟨v, ev, mv⟩ := tier0_sound w ρ env hρ (args p) (ρ' p) (hargs p)
    have hv : argVals w env args p = v := by simp only [argVals, ev, Option.getD_some]
    rw [hv]
    exact ⟨ev, mv⟩
  exact ⟨fun p => (hm p).1, tier0_sound w ρ' (argVals w env args) (fun p => (hm p).2) body i h⟩

end SAL.Prove
