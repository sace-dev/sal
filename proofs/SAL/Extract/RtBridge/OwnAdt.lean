import SAL.Mvs.CowOwn
/-!
# Extracted recursive ADTs agree with the copy-on-write `Own<T>` heap

A `FIR` 3.3 recursive `choice` extracts as a Lean `inductive`; at runtime it is an `Own<T>` box
graph (`SAL.CowOwn`) read back by `denote`. An acyclic heap decodes each live root to exactly
one tree (`decode_acyclic`), `clone` keeps every decoded tree (`cowClone_decode`), `makeUnique`
+ write decodes to the functional update (`cowEdit_decode`), and for an extracted search tree
(`PTree`) decoding is injective and a value edit is the inductive's own update.
-/
set_option autoImplicit false

namespace SAL.CowOwn.Adt
open SAL.CowOwn

/-- Acyclic and closed: every link points at a live box of strictly smaller `rank`. -/
def Ranked (h : Heap) (rank : Nat → Nat) : Prop :=
  ∀ y b, h.shape y = some b → ∀ k ∈ b.kids, rank k < rank y ∧ ∃ c, h.shape k = some c

/-- The functional payload update of a node: new words over the same child trees. -/
def setWords (w : List Int) : Tree → Tree | .node _ ks => .node w ks

theorem mapM_mono {f g : Nat → Option Tree} (hfg : ∀ k t, f k = some t → g k = some t) :
    ∀ {l : List Nat} {ts : List Tree}, l.mapM f = some ts → l.mapM g = some ts
  | [], _, e => by simpa using e
  | k :: ks, ts, e => by
    simp only [List.mapM_cons, bind_pure_comp, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Functor.map, Option.map_eq_some_iff] at e ⊢
    obtain ⟨t, ht, us, hs, rfl⟩ := e
    exact ⟨t, hfg k t ht, us, mapM_mono hfg hs, rfl⟩

theorem mapM_total {g : Nat → Option Tree} :
    ∀ {l : List Nat}, (∀ k ∈ l, ∃ t, g k = some t) → ∃ ts, l.mapM g = some ts
  | [], _ => ⟨[], rfl⟩
  | k :: ks, all => by
    obtain ⟨t, ht⟩ := all k (by simp)
    obtain ⟨ts, hts⟩ := mapM_total fun j hj => all j (List.mem_cons_of_mem k hj)
    exact ⟨t :: ts, by simp [List.mapM_cons, ht, hts]⟩

/-- More fuel never changes a decoded tree. -/
theorem denote_succ {h : Heap} : ∀ {f x t}, denote h f x = some t → denote h (f + 1) x = some t
  | 0, _, _, e => by simp [denote] at e
  | f + 1, x, t, e => by
    rw [denote] at e ⊢
    cases hs : h.shape x <;> simp only [hs, Option.map_eq_some_iff, reduceCtorEq] at e ⊢
    obtain ⟨ts, hm, rfl⟩ := e
    exact ⟨ts, mapM_mono (fun _ _ hk => denote_succ hk) hm, rfl⟩

/-- Decoding is deterministic: two decodings of one root, at any fuels, are one tree. -/
theorem decode_unique {h : Heap} {f g x : Nat} {t u : Tree} (ht : denote h f x = some t)
    (hu : denote h g x = some u) : t = u := by
  have mono : ∀ {n m t}, n ≤ m → denote h n x = some t → denote h m x = some t :=
    fun le e => by induction le with | refl => exact e | step _ ih => exact denote_succ ih
  exact (Option.some.inj ((mono (Nat.le_max_right f g) hu).symm.trans (mono (Nat.le_max_left f g) ht))).symm

theorem decode_exists {h : Heap} {rank : Nat → Nat} (acyc : Ranked h rank) :
    ∀ n x b, rank x < n → h.shape x = some b → ∃ t, denote h n x = some t
  | 0, _, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, x, b, lt, hb => by
    obtain ⟨ts, hts⟩ := mapM_total (g := denote h n) fun k hk => by
      obtain ⟨_, c, hc⟩ := acyc x b hb k hk; exact decode_exists acyc n k c (by omega) hc
    exact ⟨.node b.words ts, by rw [denote]; simp [hb, hts]⟩

/-- An acyclic heap decodes each live root to exactly one tree. -/
theorem decode_acyclic {h : Heap} {rank : Nat → Nat} {x : Nat} {b : Box} (acyc : Ranked h rank)
    (hb : h.shape x = some b) :
    ∃ t, (∃ f, denote h f x = some t) ∧ ∀ u, (∃ g, denote h g x = some u) → u = t := by
  obtain ⟨t, ht⟩ := decode_exists acyc _ x b (Nat.lt_succ_self _) hb
  exact ⟨t, ⟨_, ht⟩, fun u ⟨_, hu⟩ => decode_unique hu ht⟩

/-- `sal_rt_own_clone` keeps the heap acyclic and every root's decoded tree. -/
theorem cowClone_decode {h h' : Heap} {x : Nat} {rank : Nat → Nat} (hr : h.retain x = some h')
    (acyc : Ranked h rank) : Ranked h' rank ∧ ∀ f r, denote h' f r = denote h f r := by
  obtain ⟨_, sh, _⟩ := retain_spec hr
  exact ⟨fun y b hb k hk => by simp only [sh] at hb ⊢; exact acyc y b hb k hk,
    (clone_value_semantics hr).2.2⟩

/-- `makeUnique` + write is the functional update: the edited handle `t` decodes to the old
    tree with the new words, and every other root keeps its tree. -/
theorem cowEdit_decode {h h' : Heap} {x t f : Nat} {w : List Int} {rest : List Nat} {v : Tree}
    (wf : h.WF) (acc : h.Accounted (x :: rest)) (he : h.edit x w = some (h', t))
    (hv : denote h (f + 1) x = some v) :
    denote h' (f + 1) t = some (setWords w v) ∧ ∀ g r, r ≠ t → denote h' g r = denote h g r := by
  obtain ⟨b, hb, _, keep, upd, _⟩ := edit_isolation wf acc he
  rw [denote, hb, Option.map_eq_some_iff] at hv
  obtain ⟨ts, hm, rfl⟩ := hv
  exact ⟨by simp [upd f, hm, setWords], keep⟩

/-- A `FIR` 3.3 search tree as `sal emit lean` extracts it. Its runtime layout (`enc`) holds
    the tag and scalar fields as words and the recursive fields as child links. -/
inductive PTree where
  | leaf
  | node (l : PTree) (key val : Int) (r : PTree)

def PTree.enc : PTree → Tree
  | .leaf => .node [0] []
  | .node l k v r => .node [1, k, v] [l.enc, r.enc]

theorem PTree.enc_inj : ∀ {a b : PTree}, a.enc = b.enc → a = b
  | .leaf, .leaf, _ => rfl
  | .leaf, .node .., e | .node .., .leaf, e => by simp [enc] at e
  | .node .., .node .., e => by
    simp only [enc, Tree.node.injEq, List.cons.injEq, true_and, and_true] at e
    obtain ⟨⟨rfl, rfl⟩, hl, hr⟩ := e; rw [enc_inj hl, enc_inj hr]

/-- Two decodings of one root as extracted `PTree`s are the same value. -/
theorem ptree_decode_unique {h : Heap} {f g x : Nat} {a b : PTree}
    (ha : denote h f x = some a.enc) (hb : denote h g x = some b.enc) : a = b :=
  PTree.enc_inj (decode_unique ha hb)

/-- Editing a node's value, in place or on a private copy, decodes to `node l k v' r`. -/
theorem ptree_edit_val {h h' : Heap} {x t f : Nat} {rest : List Nat} {l r : PTree} {k v v' : Int}
    (wf : h.WF) (acc : h.Accounted (x :: rest)) (he : h.edit x [1, k, v'] = some (h', t))
    (hv : denote h (f + 1) x = some (PTree.node l k v r).enc) :
    denote h' (f + 1) t = some (PTree.node l k v' r).enc := by
  simpa [setWords, PTree.enc] using (cowEdit_decode wf acc he hv).1

end SAL.CowOwn.Adt
