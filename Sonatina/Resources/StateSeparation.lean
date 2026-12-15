import Prelude

/-!
# Separation of partial maps

A split of partial maps gives a split of their cells at each index, using
`Prelude.PRSA.pi` and `Prelude.PRSA.cell`. A successful read on a part agrees
with the read on the whole. Writing owned cells preserves the same frame.
-/

set_option autoImplicit false

universe u v w

namespace Sonatina

open Prelude
open scoped Prelude

/-- A partial map: a part of type `A i` at each index `i` that the map owns. -/
abbrev PMap {ι : Type u} (A : ι → Type v) : Type (max u v) := (i : ι) → Option (A i)

/-- A heap has the same value type at every key. -/
abbrev Heap (Key : Type u) (Val : Type v) : Type (max u v) := PMap fun _ : Key => Val

namespace PMap

variable {ι : Type u} {A : ι → Type v}

/-- The frame of an owned cell has no cell. -/
def frameFree {α : Type w} : {a b c : Option α} → PRSA.Join a b c → a ≠ none → b ≡ none
  | none, _, _, _, h => (h rfl).elim
  | some _, none, _, _, _ => .refl
  | some _, some _, _, j, _ => j.elim

/-- A cell after a write at an index, from the decision of the equality of the two indices. -/
abbrev setCell {i j : ι} (d : Decidable (j = i)) (v : A i) (c : Option (A j)) : Option (A j) :=
  @dite _ (j = i) d (fun h => some (h ▸ v)) (fun _ => c)

def setCellSame {i : ι} (v : A i) (c : Option (A i)) :
    (d : Decidable (i = i)) → setCell d v c ≡ some v
  | isTrue _ => .refl
  | isFalse h => (h rfl).elim

def setCellOther {i j : ι} (h : Refute (j ≡ i)) (v : A i) (c : Option (A j)) :
    (d : Decidable (j = i)) → setCell d v c ≡ c
  | isTrue same => (h (same ▸ Identity.refl)).elim
  | isFalse _ => .refl

/-- Updating a cell outside the frame preserves the split. -/
def setJoinAt {i j : ι} (v : A i) {a b c : Option (A j)}
    (d : Decidable (j = i)) (σj : Unit → PRSA.Join a b c) (free : j = i → b ≡ none) :
    PRSA.Join (setCell d v a) b (setCell d v c) :=
  match d with
  | isTrue h =>
      Identity.transport
        (fun x => PRSA.Join (setCell (isTrue h) v a) x (setCell (isTrue h) v c))
        (free h).symm (PRSA.Join.owned _)
  | isFalse _ => σj ()

variable [DecidableEq ι]

/-- A partial map owning exactly one cell. -/
def single (i : ι) (v : A i) : PMap A := fun j => setCell (A := A) (decEq j i) v none

def set (p : PMap A) (i : ι) (v : A i) : PMap A := fun j => setCell (A := A) (decEq j i) v (p j)

def set_same (p : PMap A) (i : ι) (v : A i) : p.set i v i ≡ some v :=
  setCellSame v (p i) _

def set_other (p : PMap A) {i j : ι} (h : Refute (j ≡ i)) (v : A i) :
    p.set i v j ≡ p j :=
  setCellOther h v (p j) _

def single_same (i : ι) (v : A i) : PMap.single i v i ≡ some v :=
  setCellSame v none _

def single_other {i j : ι} (h : Refute (j ≡ i)) (v : A i) :
    PMap.single i v j ≡ none :=
  setCellOther h v none _

/-- A write at an index that the frame does not own keeps the composition with the frame, without
forcing `σ j` on the overwritten key `j = i`. -/
def setSep {p f pf : PMap A} (σ : PRSA.Sep p f pf) (i : ι) (v : A i) (free : f i ≡ none) :
    PRSA.Sep (p.set i v) f (pf.set i v) :=
  fun j => setJoinAt v _ (fun _ => σ j) (fun h => h ▸ free)

/-- A map that does not own an index composes with the map that owns that index only. -/
def singleSep (i : ι) (v : A i) (p : PMap A) (free : p i ≡ none) :
    PRSA.Sep (single i v) p (p.set i v) :=
  setSep (PRSA.idLeft p) i v free

end PMap

end Sonatina
