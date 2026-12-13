section
-- The neutral value determines the quantifier. Stop on the first fault or decisive result.
def «$SalProof».«$vc».bounded (neutral : Bool) (p : Int → Except SalRt.SalFault Bool) :
    Nat → Int → Except SalRt.SalFault Bool
  | 0, _ => .ok neutral
  | n+1, i => SalRt.bind (p i) fun b =>
    if b = neutral then bounded neutral p n (i+1) else .ok b

open «$SalProof».«$vc»

theorem «$SalProof».«$vc».all_iff (p : Int → Except SalRt.SalFault Bool) (n : Nat) (l : Int) :
    bounded true p n l = .ok true ↔ ∀ i : Int, l ≤ i → i < l + n → p i = .ok true := by
  induction n generalizing l with
  | zero => simp [bounded]; grind
  | succ n ih =>
    rw [bounded]
    cases h : p l with
    | error e => simp; grind
    | ok b => cases b <;> simp [ih] <;> grind

-- A witness is valid only when every earlier predicate returned false without fault.

theorem «$SalProof».«$vc».any_iff (p : Int → Except SalRt.SalFault Bool) (n : Nat) (l : Int) :
    bounded false p n l = .ok true ↔
      ∃ i : Int, l ≤ i ∧ i < l + n ∧ p i = .ok true ∧
        ∀ j : Int, l ≤ j → j < i → p j = .ok false := by
  induction n generalizing l with
  | zero => simp [bounded]; grind
  | succ n ih =>
    rw [bounded]
    cases h : p l with
    | error e => simp; grind
    | ok b =>
      cases b with
      | true =>
        simp only [SalRt.bind_ok, reduceCtorEq, ↓reduceIte, true_iff]
        exact ⟨l, by omega, by omega, h, by intros; omega⟩
      | false =>
        simp only [SalRt.bind_ok, ↓reduceIte, ih]
        constructor <;> rintro ⟨i, a, b, c, d⟩
        · exact ⟨i, by omega, by omega, c, by grind⟩
        · exact ⟨i, by grind, by omega, c, by grind⟩

variable {α : Type} (val : α → Int) (cast : Int → α) (l h : α)
  (inv : ∀ a, cast (val a) = a)
  (fit : ∀ i, val l ≤ i → i < val h → val (cast i) = i)
  (p : α → Except SalRt.SalFault Bool)

def «$SalProof».«$vc».quant (neutral : Bool) (_ : ∀ a, cast (val a) = a)
    (_ : ∀ i, val l ≤ i → i < val h → val (cast i) = i) :=
  bounded neutral (fun i => p (cast i)) (val h - val l).toNat (val l)

theorem «$SalProof».«$vc».forallRange :
    quant val cast l h p true inv fit = .ok true ↔
      ∀ a, val l ≤ val a → val a < val h → p a = .ok true := by
  rw [quant, all_iff]
  constructor
  · intro f a ha hb
    simpa only [inv] using f (val a) ha (by omega)
  · intro f i hi hj
    apply f
    all_goals rw [fit i hi (by omega)]; omega

theorem «$SalProof».«$vc».existsRange :
    quant val cast l h p false inv fit = .ok true ↔
      ∃ a, val l ≤ val a ∧ val a < val h ∧ p a = .ok true ∧
        ∀ b, val l ≤ val b → val b < val a → p b = .ok false := by
  rw [quant, any_iff]
  constructor
  · rintro ⟨i, hi, hj, hp, prev⟩
    have eq := fit i hi (by omega)
    refine ⟨cast i, by omega, by omega, hp, ?_⟩
    intro b hb hc
    simpa only [inv] using prev (val b) hb (by omega)
  · rintro ⟨a, ha, hb, hp, prev⟩
    refine ⟨val a, ha, by omega, by rwa [inv], ?_⟩
    intro i hi hj
    apply prev
    all_goals rw [fit i hi (by omega)]; omega

theorem «$SalProof».«$vc».quant_safe (neutral : Bool) (e : SalRt.SalFault)
    (safe : ∀ x, val l ≤ val x → val x < val h → p x ≠ .error e) :
    quant val cast l h p neutral inv fit ≠ .error e := by
  have aux (n : Nat) (i : Int) (lo : val l ≤ i)
      (hi : n = (val h - i).toNat) :
      bounded neutral (fun j => p (cast j)) n i ≠ .error e := by
    induction n generalizing i with
    | zero => simp [bounded]
    | succ n ih =>
      rw [bounded]
      have eq := fit i lo (by omega)
      have good := safe (cast i) (by omega) (by omega)
      cases he : p (cast i) with
      | error => rw [he] at good; exact good
      | ok b =>
        rw [SalRt.bind_ok]
        split
        · exact ih _ (by omega) (by omega)
        · simp
  exact aux _ _ (by omega) rfl

theorem «$SalProof».«$vc».quant_empty (fits : ∀ i, val l ≤ i → i < val l → val (cast i) = i) :
    quant val cast l l p true inv fits = .ok true := by
  rw [forallRange]; intros; omega

end
attribute [local simp] SalRt.guard_wp SalRt.check_wp SalRt.true_wp SalRt.checked_true SalRt.and_true
attribute [local simp] «$SalProof».«$vc».quant_empty «$SalProof».«$vc».forallRange «$SalProof».«$vc».existsRange
