/-!
# Copy-on-write `Own<T>` heap model (Wave 3A)

A slot holds a reference count and a box (payload words, child links, `Secret` mark), matching
`runtime/own.rs` and `wasm/heap_own.rs`. `clone` is an `O(1)` retain, `makeUnique` copies one
node (retaining its child links) when shared, `write` mutates only at `rc = 1`, and `release1`
is one step of the explicit-worklist drop. `denote` is the observable value of a box tree.
-/

namespace SAL.CowOwn

structure Box where
  words : List Int
  kids : List Nat
  secret : Bool
  deriving DecidableEq, Repr

structure Slot where
  rc : Nat
  box : Box
  deriving DecidableEq, Repr

structure Heap where
  next : Nat
  slots : Nat → Option Slot

def Heap.set (h : Heap) (x : Nat) (s : Option Slot) : Heap :=
  ⟨h.next, fun y => if y = x then s else h.slots y⟩

/-- Observable value: payload words and child values (pointer-free). -/
inductive Tree where
  | node (words : List Int) (kids : List Tree)

/-- The box of `x` without its count: the only thing observation reads. -/
def Heap.shape (h : Heap) (x : Nat) : Option Box := (h.slots x).map Slot.box

def denote (h : Heap) : Nat → Nat → Option Tree
  | 0, _ => none
  | f + 1, x => match h.shape x with
    | none => none
    | some b => (b.kids.mapM (denote h f)).map (Tree.node b.words)

def Heap.rcOf (h : Heap) (x : Nat) : Nat := ((h.slots x).map Slot.rc).getD 0

/-- `sal_rt_own_clone`: `rc += 1` on one slot, nothing else. -/
def Heap.retain (h : Heap) (x : Nat) : Option Heap :=
  (h.slots x).map fun s => h.set x (some { s with rc := s.rc + 1 })

def Heap.retainAll (h : Heap) : List Nat → Option Heap
  | [] => some h
  | k :: ks => (h.retain k).bind (·.retainAll ks)

/-- Allocate `s` at the fresh id `next`. -/
def Heap.alloc (h : Heap) (s : Slot) : Heap :=
  ⟨h.next + 1, fun y => if y = h.next then some s else h.slots y⟩

/-- `sal_rt_own_make_unique`: in place at `rc = 1`; otherwise `rc - 1` on `x`, retain each
    child link, and one fresh `rc = 1` slot copying the box (secret mark included). -/
def Heap.makeUnique (h : Heap) (x : Nat) : Option (Heap × Nat) :=
  match h.slots x with
  | some ⟨1, _⟩ => some (h, x)
  | some ⟨rc + 2, b⟩ =>
    ((h.set x (some ⟨rc + 1, b⟩)).retainAll b.kids).map fun h' => (h'.alloc ⟨1, b⟩, h'.next)
  | _ => none

/-- In-place payload write: only an unshared (`rc = 1`) box is ever written. -/
def Heap.write (h : Heap) (x : Nat) (w : List Int) : Option Heap :=
  match h.slots x with
  | some ⟨1, b⟩ => some (h.set x (some ⟨1, { b with words := w }⟩))
  | _ => none

def Heap.edit (h : Heap) (x : Nat) (w : List Int) : Option (Heap × Nat) :=
  (h.makeUnique x).bind fun (h', t) => (h'.write t w).map (·, t)

/-- One worklist step of `sal_rt_own_drop`: release one reference; the last one frees the
    slot and hands its child links (each one counted reference) to the worklist. -/
def Heap.release1 (h : Heap) (x : Nat) : Heap × List Nat :=
  match h.slots x with
  | some ⟨rc + 2, b⟩ => (h.set x (some ⟨rc + 1, b⟩), [])
  | some ⟨1, b⟩ => (h.set x none, b.kids)
  | _ => (h, [])

/-- The drop loop over an explicit worklist (tail calls only: an `O(1)` call stack). -/
def Heap.dropLoop : Nat → Heap → List Nat → Heap × List Nat
  | 0, h, work => (h, work)
  | _ + 1, h, [] => (h, [])
  | f + 1, h, x :: work => let r := h.release1 x; r.1.dropLoop f (r.2 ++ work)

end SAL.CowOwn
