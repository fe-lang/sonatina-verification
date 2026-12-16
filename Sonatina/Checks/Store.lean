import Sonatina.Core.Contextual
import Sonatina.Analysis.Paired
import Sonatina.Resources.HeapMachine

/-!
# A terminating two-exit fragment

A presentation either writes the distinguished cell or skips the write before
running a box. The remaining state and the cell form a product. All values of
the cell are admissible for a given admitted rest. The continuation observes
the exit and its state. There are no other observations or costs.
-/

set_option autoImplicit false
set_option genInjectivity false

universe a r o k v f

namespace Sonatina.Checks.Store

open Prelude Prelude.Container Sonatina.Contextual

inductive Plan (A : Type a) where
  | write (value : A)
  | skip

abbrev Exit (X : Type a) := X ⊕ X
abbrev Box (R : Type r) (A : Type a) := R × A → Exit (R × A)

variable {R : Type r} {A : Type a} {O : Type o}

def enter : Plan A → R × A → R × A
  | .write v, s => (s.1, v)
  | .skip, s => s

/-- The left exit overwrites the cell. The right exit halts with the whole state. -/
def finish (v : A) : Exit (R × A) → Exit (R × A)
  | .inl s => .inl (s.1, v)
  | .inr s => .inr s

/-- A test supplies an admitted rest and an arbitrary initial cell. -/
def tests (P : R → Type f) (k : Box R A) (T : Exit (R × A) → O) : Tests (Plan A) O where
  Test := (s : R × A) × P s.1
  observe t plan := T (k (enter plan t.1))

/-- Pull the observation back along the continuation on both exits. -/
def contract (P : R → Type f) (T : Exit (R × A) → O) : Spec (R × A) (Exit (R × A)) where
  Pre xy := PLift (xy.1.1 = xy.2.1) × P xy.1.1
  Post _ _ out := PLift (Kernel T out.1 out.2)

variable {P : R → Type f} {k : Box R A} {T : Exit (R × A) → O}

theorem erase (u : A) (h : Evidence (contract P T) (pair k k)) :
    Equivalent (tests P k T) (.write u) .skip :=
  fun t => (h ((t.1.1, u), t.1) (⟨rfl⟩, t.2)).down

/-- Every admitted pair can be compared through their common state after the write. -/
def necessary {u : A} (h : Equivalent (tests P k T) (.write u) .skip) :
    Evidence (contract P T) (pair k k) :=
  fun xy pre =>
    let right := Eq.rec (motive := fun x _ => P x) pre.2 pre.1.down
    ⟨(h ⟨xy.1, pre.2⟩).symm.trans
      ((congrArg (fun r => T (k (r, u))) pre.1.down).trans (h ⟨xy.2, right⟩))⟩

/-! ### A local update in the rest of the state -/

section HeapUpdate

variable {K : Type k} {V : Type v} [DecidableEq K] {j : K} {old : V} {F : Heap K V → Type f}

def resume (s : Heap K V × A) : Unit ⊕ (PUnit.{v + 1} × Heap K V) → Exit (Heap K V × A)
  | .inl _ => .inr s
  | .inr (_, p) => .inl (p, s.2)

/-- This box uses the heap machine. An unowned store takes the right exit.
The ownership premise of the contract rules out this case. -/
def update (j : K) (v : V) : Box (Heap K V) A :=
  fun s => resume s (Heap.machine (.store j v, s.1))

abbrev Own (j : K) (old : V) (F : Heap K V → Type f) :=
  PRSA.Star (Heap.PointsTo j old) F

theorem updateOwned (v : V) (s : Heap K V × A) (h : Own j old F s.1) :
    update j v s = .inl (s.1.set j v, s.2) :=
  congrArg (resume s) (Heap.machine_store_of_star v h)

/-- Both outputs share a heap whose decomposition retains the exact input frame. -/
structure FramedResult (frame : Heap K V) (x y : A)
    (out : Exit (Heap K V × A) × Exit (Heap K V × A)) where
  whole : Heap K V
  owned : Heap K V
  split : PRSA.Sep owned frame whole
  left : out.1 = .inl (whole, x)
  right : out.2 = .inl (whole, y)

def framed (j : K) (old : V) (F : Heap K V → Type f) (A : Type a) :
    Spec (Heap K V × A) (Exit (Heap K V × A)) where
  Pre xy := PLift (xy.1.1 = xy.2.1) × Own j old F xy.1.1
  Post xy pre out := FramedResult pre.2.right xy.1.2 xy.2.2 out

def updateEvidence (v : V) :
    Evidence (framed j old F A) (pair (update j v) (update j v)) :=
  fun xy pre =>
    let h := pre.2
    let free := PMap.frameFree (h.sep j) (fun e => nomatch e.symm.trans h.px.cell)
    let right := Eq.rec (motive := fun x _ => Own j old F x) h pre.1.down
    ⟨xy.1.1.set j v, h.left.set j v, PMap.setSep h.sep j v free,
      updateOwned v xy.1 h,
      (updateOwned v xy.2 right).trans
        (congrArg (fun p : Heap K V => Sum.inl (p.set j v, xy.2.2)) pre.1.down.symm)⟩

def framedContract {box : Box (Heap K V) A} (w : A)
    (h : Evidence (framed j old F A) (pair box box)) :
    Evidence (contract (Own j old F) (finish w)) (pair box box) :=
  fun xy pre =>
    let post := h xy pre
    ⟨(congrArg (finish w) post.left).trans (congrArg (finish w) post.right).symm⟩

end HeapUpdate

end Sonatina.Checks.Store
