import Sonatina.Core.Choice
import Sonatina.Resources.HeapMachine

/-!
# When can four lanes eliminate an intermediate buffer?

The first two binary layers of a 16-point transform have two independent
obligations here. A lane needs a compatible physical footprint and must
supply the same ordered values to its consumer. The observer specifies
whether the intermediate value at index zero must also be published.

See docs/notes/fe-scheduling.md for the address map and limits of the model.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.FeFusion

open Prelude
open scoped Prelude

inductive D where
  | zero | one | two | three
  deriving DecidableEq
open D

/-- (backing, row, column) represents element 4 * row + column.
The input has backing false. The output uses the supplied backing. -/
abbrev Key := Bool × D × D
abbrev Image := Key → Nat
abbrev Slice := Heap Key Nat

def part (dst : Bool) (i : D) (v : Image) : Slice
  | (b, row, col) =>
    if (b = false ∧ col = i) ∨ (b = dst ∧ row = i)
    then some (v (b, row, col)) else none

/-- Only the input backing is present when the output aliases it. -/
def whole (dst : Bool) (v : Image) : Slice :=
  fun k => if k.1 && !dst then none else some (v k)

/-- A binary split into four specified pieces. The same witnesses
recompose the pieces into the supplied whole. -/
def Cover (dst : Bool) (v : Image) :=
  (left : Slice) × (right : Slice) ×
  PRSA.Sep (part dst zero v) (part dst one v) left ×
  PRSA.Sep (part dst two v) (part dst three v) right ×
  PRSA.Sep left right (whole dst v)

def firstHalf : D → Bool
  | zero | one => true
  | two | three => false

def half (side : Bool) (v : Image) : Slice
  | (b, row, col) =>
    if firstHalf (if b then row else col) = side then some (v (b, row, col)) else none

def separate (v : Image) : Cover true v :=
  ⟨half true v, half false v,
    by rintro ⟨b, r, c⟩; cases b <;> cases r <;> cases c <;> exact .refl,
    by rintro ⟨b, r, c⟩; cases b <;> cases r <;> cases c <;> exact .refl,
    by rintro ⟨b, r, c⟩; cases b <;> cases r <;> cases c <;> exact .refl⟩

/-- With equal bases, lane zero writes the cell lane one reads at offset 1. -/
def collision (v : Image) {p : Slice}
    (h : PRSA.Sep (part false zero v) (part false one v) p) : Empty :=
  PRSA.Join.exclusive (h (false, zero, one))

def inPlaceRefused (v : Image) (h : Cover false v) : Empty :=
  collision v h.2.2.1

/-- A change in the word read at offset 1 distinguishes two schedules
in the actual heap interpreter. No butterfly arithmetic is involved. -/
def readResult (storeFirst : Bool) : Option Nat :=
  let addr : Key := (false, zero, one)
  let prog : Container.Free (Heap.container Key Nat) Nat :=
    if storeFirst then
      .request (.store addr 1) fun _ => .request (.load addr) fun n => .pure n
    else
      .request (.load addr) fun n => .request (.store addr 1) fun _ => .pure n
  match Heap.machine.run prog (fun _ => some 0) with
  | .inl _ => none
  | .inr (n, _) => some n

def differentReads : (readResult false, readResult true) ≡ (some 0, some 1) := .refl

universe u
variable {V : Type u}

abbrev Grid (V : Type u) := D → D → V
abbrev Butterfly (V : Type u) := D → Bool → V → V → Bool → V

/-- B[h,i,p] is element 8*h + 2*i + p. The first butterfly is
numbered i + 4*h. Each butterfly returns two ordered components. -/
def layer1 (f : Butterfly V) (a : Grid V) (h : Bool) (i : D) (p : Bool) : V :=
  f i h (a (if h then one else zero) i) (a (if h then three else two) i) p

/-- The second butterfly numbered 2*i + p consumes two B cells.
Component q lands at C[4*i + 2*q + p]. -/
def layer2 (g : Butterfly V) (b : Bool → D → Bool → V) (i k : D) : V :=
  let p := match k with | zero | two => false | one | three => true
  g i p (b false i p) (b true i p) (!firstHalf k)

def fused (f g : Butterfly V) (a : Grid V) (i k : D) : V :=
  let x := f i false (a zero i) (a two i)
  let y := f i true (a one i) (a three i)
  let even := g i false (x false) (y false)
  let odd := g i true (x true) (y true)
  match k with
  | zero => even false
  | one => odd false
  | two => even true
  | three => odd true

def same (f g : Butterfly V) (a : Grid V) (i k : D) :
    layer2 g (layer1 f a) i k ≡ fused f g a i k := by
  cases k <;> exact .refl

/-- A pure two-pass reference evaluates on a snapshot of A. A fused
plan additionally needs a four-way split for any cell contents. -/
inductive Plan (dst : Bool) where
  | passes
  | localValues (split : (v : Image) → Cover dst v)

def privatePlan := Plan.localValues (dst := true) separate

/-- The trace actor, when present, is promised the intermediate at B[0].
There is no publication of B in the private implementation. -/
def observer (dst trace : Bool) : Contextual.Tests (Plan dst) (Nat × Option Nat) where
  Test := Butterfly Nat × Butterfly Nat × Grid Nat × D × D
  observe
    | (f, g, a, i, k), .passes =>
        let b := layer1 f a
        (layer2 g b i k, if trace then some (b false zero false) else none)
    | (f, g, a, i, k), .localValues _ => (fused f g a i k, none)

def approved : Candidate (observer true false) .passes :=
  ⟨privatePlan, fun (f, g, a, i, k) =>
    Identity.cong (fun x => (x, none)) (same f g a i k)⟩

def readerRefuses (h : Contextual.Equivalent (observer true true) .passes privatePlan) :
    Empty :=
  let left : Butterfly Nat := fun _ _ x _ _ => x
  let eq := h (left, left, (fun _ _ => 7), zero, zero)
  Identity.someNotNone (Identity.cong Prod.snd eq)

/-- Operand order is visible even to total pure operations. -/
def reversedPair :
    let first : Butterfly Nat := fun _ _ x _ _ => x
    let a : Grid Nat := fun r _ => if r = zero then 7 else 8
    let b := layer1 first a
    (layer2 first b zero zero, first zero false (b true zero false) (b false zero false) false)
      ≡ (7, 8) := .refl

/-- Synthetic work units for a single complete plan. -/
def cost (boundary : Nat) : Plan true → Nat
  | .passes => 6 + boundary
  | .localValues _ => 9

def pick (boundary : Nat) :=
  (Candidate.choose (cost boundary) [approved]).winner.term

def below : pick 2 ≡ .passes := .refl
def tie : pick 3 ≡ .passes := .refl
def above : pick 4 ≡ privatePlan := .refl

end Sonatina.Checks.FeFusion
