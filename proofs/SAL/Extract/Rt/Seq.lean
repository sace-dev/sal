import SAL.Extract.Rt.Core
/-!
# `SalRt` arrays, slices and loops

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Arrays and slices are
`Array T` with `Int64` indices; every checked access traps `.bounds` out of range.
-/
set_option autoImplicit false

namespace SalRt

/-- Total element read (exact whenever `indexOk`). -/
def arrayGetD {α : Type} [Inhabited α] (a : Array α) (i : Int64) : α := a.getD i.toInt.toNat default

/-- Total element write (exact whenever `indexOk`). -/
def arraySetD {α : Type} (a : Array α) (i : Int64) (v : α) : Array α := a.setIfInBounds i.toInt.toNat v

/-- `a[i]`, `.bounds` unless `0 <= i < a.size`. -/
def arrayGet {α : Type} [Inhabited α] (a : Array α) (i : Int64) : Except SalFault α :=
  if indexOk a.size i.toInt then .ok (arrayGetD a i) else .error .bounds

/-- `a[i] := v`, `.bounds` unless `0 <= i < a.size`. -/
def arraySet {α : Type} (a : Array α) (i : Int64) (v : α) : Except SalFault (Array α) :=
  if indexOk a.size i.toInt then .ok (arraySetD a i v) else .error .bounds

/-- Exact on every SAL view; saturate only beyond the signed ABI length range. -/
def sliceLen {α : Type} (s : Array α) : Int64 := Int64.ofNat (min s.size 9223372036854775807)

theorem sliceLen_le {α : Type} (s : Array α) : (sliceLen s).toInt ≤ (s.size : Int) := by
  rw [sliceLen, Int64.toInt_ofNat_of_lt (by omega)]
  omega
grind_pattern sliceLen_le => sliceLen s
/-- `sliceGet(s, i)`, `.bounds` unless `0 <= i < sliceLength(s)`. -/
def sliceGet {α : Type} [Inhabited α] (s : Array α) (i : Int64) : Except SalFault α := arrayGet s i

/-- `0 <= start <= stop <= sliceLength(s)`. -/
def subSliceOk {α : Type} (s : Array α) (start stop : Int64) : Bool :=
  decide (0 ≤ start.toInt ∧ start.toInt ≤ stop.toInt ∧ stop.toInt ≤ s.size)

/-- Total sub-slice (exact whenever `subSliceOk`). -/
def subSliceD {α : Type} (s : Array α) (start stop : Int64) : Array α :=
  s.extract start.toInt.toNat stop.toInt.toNat

/-- `subSlice(s, start, stop)`, `.bounds` unless `0 <= start <= stop <= sliceLength(s)`. -/
def subSlice {α : Type} (s : Array α) (start stop : Int64) : Except SalFault (Array α) :=
  if subSliceOk s start stop then .ok (subSliceD s start stop) else .error .bounds

/-- Number of iterations of `for i in lo..hi` (`0` when `hi <= lo`). -/
def tripCount (lo hi : Int) : Nat := (hi - lo).toNat

/-- Structural fold of `body` over `i = lo, lo + 1, ..` for `n` iterations, stopping at the
first fault. Recurses on the trip count `n`, so it is total (never `partial`). -/
def forRange {σ : Type} : Nat → Int → σ → (Int → σ → Except SalFault σ) → Except SalFault σ
  | 0, _, s, _ => .ok s
  | n + 1, i, s, body =>
    match body i s with
    | .error e => .error e
    | .ok s' => forRange n (i + 1) s' body

section
variable {S P R : Type}
variable (guard : S → Except SalFault Bool) (rank : S → Except SalFault Int)
  (step : S → Except SalFault (LoopStep P R)) (tests : S → Except SalFault Bool)
  (inv : S → Prop) (advance : S → P → S) (project : S → P) (after : P → Except SalFault R)

def exitLoop (check : S → Except SalFault Bool) (measure : S → Except SalFault Int)
    (body : S → Except SalFault (LoopStep P R)) (assertion : S → Except SalFault Bool)
    (_ : S → Prop) (inc : S → P → S) (out : S → P) (s : S) (k : P → Except SalFault R) :=
  exitIter check measure body assertion inc out k (2^128+1) (2^128) s

theorem exitRule (s : S) (post : R → Prop)
    (base : inv s ∧ tests s = .ok true)
    (progress : ∀ x, inv x → tests x = .ok true → exitWP (guard x) (fun b => if b then
      exitWP (rank x) (fun r => 0 ≤ r ∧ r < 2^128 ∧ exitWP (step x) (fun
        | .next p => let y := advance x p
                     (inv y ∧ tests y = .ok true) ∧ exitWP (rank y) (fun t => 0 ≤ t ∧ t < r)
        | .stop p => exitWP (after p) post
        | .done v => post v)) else exitWP (after (project x)) post)) :
    exitWP (exitLoop guard rank step tests inv advance project s after) post := by
  have aux (n : Nat) (prev : Int) (x : S) (hx : inv x ∧ tests x = .ok true)
      (hn : prev < n) (pos : 0 ≤ prev)
      (dec : prev = 2^128 ∨ exitWP (rank x) (fun t => 0 ≤ t ∧ t < prev)) :
      exitWP (exitIter guard rank step tests advance project after n prev x) post := by
    induction n generalizing x prev with
    | zero => omega
    | succ n ih =>
      have h := progress x hx.1 hx.2
      rw [exitIter, hx.2, bind_ok, ite_eq_left rfl]
      cases hg : guard x with
      | error e => rw [hg] at h; exact False.elim h
      | ok b =>
        rw [hg] at h
        cases b with
        | false => exact h
        | true =>
          simp only [exitWP_ok, ↓reduceIte, bind_ok] at h ⊢
          cases hr : rank x with
          | error e => rw [hr] at h; exact False.elim h
          | ok r =>
            rw [hr] at h dec
            simp only [exitWP_ok] at h dec
            have lt : r < prev := by omega
            rw [bind_ok, ite_eq_left ⟨h.1, lt⟩]
            cases hs : step x with
            | error e => rw [hs] at h; exact False.elim h.2.2
            | ok y =>
              rw [hs] at h
              have hy := h.2.2
              cases y with
              | done => exact hy
              | stop => exact hy
              | next p =>
                simp only [exitWP_ok] at hy
                exact ih r (advance x p) hy.1 (by omega) h.1 (.inr hy.2)
  exact aux _ _ s base (by decide) (by decide) (.inl rfl)

end
attribute [irreducible] exitLoop
end SalRt
