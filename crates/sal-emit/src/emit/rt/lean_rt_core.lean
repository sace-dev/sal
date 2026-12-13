/-!
# `SalRt` core: faults, results, sequencing, and obligation shapes

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`).
-/
set_option autoImplicit false

namespace SalRt

/-- A SAL runtime fault (the native backends' `TRAP_*` codes). -/
inductive SalFault where
  | overflow
  | divZero
  | cast
  | bounds
  | contract
  | assert
  deriving Repr, DecidableEq, Inhabited

/-- SAL `Result<T, E>`. -/
inductive SalResult (α β : Type) where
  | ok (v : α)
  | err (e : β)
  deriving Repr, DecidableEq, Inhabited

/-- `x`, then `k` on its value; the first fault wins. An explicit `match` (never `do`), named
so `simp` normalizes nested sequencing with the lemmas below. -/
def bind {α β : Type} (x : Except SalFault α) (k : α → Except SalFault β) : Except SalFault β :=
  match x with
  | .error e => .error e
  | .ok v => k v

@[simp] theorem bind_ok {α β : Type} (v : α) (k : α → Except SalFault β) : bind (.ok v) k = k v := rfl

@[simp] theorem bind_error {α β : Type} (e : SalFault) (k : α → Except SalFault β) :
    bind (.error e) k = .error e := rfl

@[simp] theorem bind_ret {α : Type} (x : Except SalFault α) : bind x (fun v => .ok v) = x := by
  cases x <;> rfl

@[simp] theorem bind_assoc {α β γ : Type} (x : Except SalFault α) (f : α → Except SalFault β)
    (g : β → Except SalFault γ) : bind (bind x f) g = bind x (fun v => bind (f v) g) := by
  cases x <;> rfl

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : Except SalFault α)
    (k : α → Except SalFault β) : bind (if c then a else b) k = if c then bind a k else bind b k := by
  split <;> rfl

/-- `post` holds of the value of `x` (vacuous when `x` faults): the shape of `ensures`
obligations, proved goal-directed by `sal_ok`. -/
def holds {α : Type} (x : Except SalFault α) (post : α → Except SalFault Bool) : Prop :=
  match x with
  | .error _ => True
  | .ok v => post v = .ok true

@[simp] theorem holds_ok {α : Type} (v : α) (post : α → Except SalFault Bool) :
    holds (.ok v) post = (post v = .ok true) := rfl

@[simp] theorem holds_error {α : Type} (e : SalFault) (post : α → Except SalFault Bool) :
    holds (.error e) post = True := rfl

/-- `0 <= count < bits`: a shift or rotate count is in range. -/
def countOk (bits : Nat) (count : Int) : Bool := decide (0 ≤ count ∧ count < bits)

/-- `0 <= index < len`. -/
def indexOk (len : Nat) (index : Int) : Bool := decide (0 ≤ index ∧ index < len)

/-- Set bits among the low `bits` bits of `n` (`popCount`; `bits` is the structural fuel). -/
def popcntNat : Nat → Nat → Nat
  | 0, _ => 0
  | bits + 1, n => n % 2 + popcntNat bits (n / 2)

/-- Scan at most the operand width, including when every bit is zero. -/
def countZeros (leading : Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | bits + 1, n =>
    if n.testBit (if leading then bits else 0) then 0
    else 1 + countZeros leading bits (if leading then n else n / 2)

/-- Only next advances the index. Stop passes the *updated* state to the
continuation; done bypasses that continuation altogether. -/
inductive LoopStep (P R : Type) where
  | next (state : P)
  | stop (state : P)
  | done (result : R)
section
variable {S P R : Type}
def exitWP (x : Except SalFault S) (post : S → Prop) : Prop :=
  match x with
  | .error _ => False
  | .ok s => post s
@[simp] theorem exitWP_ok (s : S) (post : S → Prop) : exitWP (.ok s) post = post s := rfl
@[simp] theorem exitWP_error (e : SalFault) (post : S → Prop) : exitWP (.error e) post = False := rfl
@[simp] theorem exitWP_bind (x : Except SalFault S) (k : S → Except SalFault R) (post : R → Prop) :
    exitWP (bind x k) post = exitWP x (fun s => exitWP (k s) post) := by
  cases x <;> rfl
theorem exitWP_ite {c : Prop} [Decidable c] (a b : Except SalFault S) (post : S → Prop) : exitWP (if c then a else b) post = if c then exitWP a post else exitWP b post := by split <;> rfl
theorem ite_err_eq_ok {c : Prop} [Decidable c] (a : Except SalFault S) (e : SalFault) (v : S) : ((if c then a else .error e) = .ok v) ↔ (c ∧ a = .ok v) := by split <;> simp [*]
theorem ite_false_eq_ok {c : Prop} [Decidable c] (a : Except SalFault Bool) : ((if c then a else .ok false) = .ok true) ↔ (c ∧ a = .ok true) := by split <;> simp [*]
theorem ite_bool_false {c : Prop} [Decidable c] (b : Bool) : ((if c then b else false) = true) ↔ (c ∧ b = true) := by split <;> simp [*]
variable (guard : S → Except SalFault Bool) (rank : S → Except SalFault Int)
  (step : S → Except SalFault (LoopStep P R)) (tests : S → Except SalFault Bool)
  (advance : S → P → S) (project : S → P) (after : P → Except SalFault R)
def exitIter : Nat → Int → S → Except SalFault R
  | 0, _, _ => .error .contract
  | n+1, prev, x => bind (tests x) fun ok =>
    if ok then bind (guard x) fun b =>
      if b then bind (rank x) fun r =>
        if 0 ≤ r ∧ r < prev then bind (step x) fun
          | .next p => exitIter n r (advance x p)
          | .stop p => after p
          | .done v => .ok v
        else .error .contract
      else after (project x)
    else .error .contract
end

end SalRt
