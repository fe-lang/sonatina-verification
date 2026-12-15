import Sonatina.Binding.Embedding

/-!
# Selecting occurrences and reconstructing a bag split

Selection computes an ordered split and both directions of membership for
each leg. The resulting permutations are computed from the selected images.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B C D : List S} {x : S} {k : Bool}

abbrev Test (D : List S) := {x : S} → Elem x D → Type u

inductive Origin (P Q : Type u) : Bool → Type u where
  | left {k} : P → Refute Q → Origin P Q k
  | right {k} : Refute P → Q → Origin P Q k
  | both : P → Q → Origin P Q true

structure Selection (k : Bool) {D : List S} (P Q : Test D) where
  {xs : List S}
  {ys : List S}
  parts : Split k xs ys D
  left : {x : S} → (i : Elem x xs) → P (parts.fromLeft i)
  right : {x : S} → (i : Elem x ys) → Q (parts.fromRight i)
  hitL : {x : S} → (i : Elem x D) → P i → Fiber parts.fromLeft i
  hitR : {x : S} → (i : Elem x D) → Q i → Fiber parts.fromRight i

namespace Selection

variable {s : S} {P Q : Test (s :: D)}

def consLeft (p : P .here) (q : Refute (Q .here))
    (w : Selection k (fun i => P (.there i)) (fun i => Q (.there i))) : Selection k P Q where
  parts := .left w.parts
  left i := i.consCases (motive := fun _ i => P ((Split.left w.parts).fromLeft i))
    p (fun _ j => w.left j)
  right i := w.right i
  hitL i := i.consCases (motive := fun _ i => P i → Fiber (Split.left w.parts).fromLeft i)
    (fun _ => ⟨.here, .refl⟩) (fun _ j h =>
      let y := w.hitL j h
      ⟨.there y.1, Identity.cong Elem.there y.2⟩)
  hitR i := i.consCases (motive := fun _ i => Q i → Fiber (Split.left w.parts).fromRight i)
    (fun h => (q h).elim) (fun _ j h =>
      let y := w.hitR j h
      ⟨y.1, Identity.cong Elem.there y.2⟩)

def consRight (p : Refute (P .here)) (q : Q .here)
    (w : Selection k (fun i => P (.there i)) (fun i => Q (.there i))) : Selection k P Q where
  parts := .right w.parts
  left i := w.left i
  right i := i.consCases (motive := fun _ i => Q ((Split.right w.parts).fromRight i))
    q (fun _ j => w.right j)
  hitL i := i.consCases (motive := fun _ i => P i → Fiber (Split.right w.parts).fromLeft i)
    (fun h => (p h).elim) (fun _ j h =>
      let y := w.hitL j h
      ⟨y.1, Identity.cong Elem.there y.2⟩)
  hitR i := i.consCases (motive := fun _ i => Q i → Fiber (Split.right w.parts).fromRight i)
    (fun _ => ⟨.here, .refl⟩) (fun _ j h =>
      let y := w.hitR j h
      ⟨.there y.1, Identity.cong Elem.there y.2⟩)

def consBoth (p : P .here) (q : Q .here)
    (w : Selection true (fun i => P (.there i)) (fun i => Q (.there i))) :
    Selection true P Q where
  parts := .both w.parts
  left i := i.consCases (motive := fun _ i => P ((Split.both w.parts).fromLeft i))
    p (fun _ j => w.left j)
  right i := i.consCases (motive := fun _ i => Q ((Split.both w.parts).fromRight i))
    q (fun _ j => w.right j)
  hitL i := i.consCases (motive := fun _ i => P i → Fiber (Split.both w.parts).fromLeft i)
    (fun _ => ⟨.here, .refl⟩) (fun _ j h =>
      let y := w.hitL j h
      ⟨.there y.1, Identity.cong Elem.there y.2⟩)
  hitR i := i.consCases (motive := fun _ i => Q i → Fiber (Split.both w.parts).fromRight i)
    (fun _ => ⟨.here, .refl⟩) (fun _ j h =>
      let y := w.hitR j h
      ⟨.there y.1, Identity.cong Elem.there y.2⟩)

def cons : {k : Bool} → Origin (P .here) (Q .here) k →
    Selection k (fun i => P (.there i)) (fun i => Q (.there i)) → Selection k P Q
  | _, .left p q, w => consLeft p q w
  | _, .right p q, w => consRight p q w
  | _, .both p q, w => consBoth p q w

def build (k : Bool) : (D : List S) → (P Q : Test D) →
    ({x : S} → (i : Elem x D) → Origin (P i) (Q i) k) → Selection k P Q
  | [], _, _, _ => ⟨.nil, fun i => i.ofNil, fun i => i.ofNil,
      fun i => i.ofNil, fun i => i.ofNil⟩
  | _ :: ds, P, Q, f => cons (f .here)
      (build k ds (fun i => P (.there i)) (fun i => Q (.there i)) (fun i => f (.there i)))

end Selection

end Sonatina.Binding
