import Prelude

/-!
# Contextual equivalence for a specified family of tests

A test names a closing experiment, including the input. The family determines
which experiments are admissible. A substitution carries a map of outer tests
to inner tests and justification that the observations agree under that map.
-/

set_option autoImplicit false
set_option genInjectivity false

universe p q o t x y k

namespace Sonatina.Contextual

open Prelude

structure Tests (P : Type p) (O : Type o) where
  Test : Type t
  observe : Test → P → O

variable {P : Type p} {Q : Type q} {O : Type o} {Γ : Tests P O} {Δ : Tests Q O} {d e f : P}

def Equivalent (Γ : Tests P O) (d e : P) : Prop :=
  ∀ t : Γ.Test, Γ.observe t d = Γ.observe t e

theorem Equivalent.refl (Γ : Tests P O) (d : P) : Equivalent Γ d d := fun _ => rfl

theorem Equivalent.symm (h : Equivalent Γ d e) : Equivalent Γ e d := fun t => (h t).symm

theorem Equivalent.trans (h : Equivalent Γ d e) (k : Equivalent Γ e f) : Equivalent Γ d f :=
  fun t => (h t).trans (k t)

/-- The same inner experiment must work for every occupant of the hole. -/
structure Admissible (Γ : Tests P O) (Δ : Tests Q O) (plug : P → Q) where
  inside : Δ.Test → Γ.Test
  agrees : ∀ (t : Δ.Test) (x : P), Δ.observe t (plug x) = Γ.observe (inside t) x

theorem Equivalent.plug {B : P → Q} (h : Equivalent Γ d e) (w : Admissible Γ Δ B) :
    Equivalent Δ (B d) (B e) :=
  fun t => (w.agrees t d).trans ((h (w.inside t)).trans (w.agrees t e).symm)

theorem Equivalent.restrictTests {Γ' : Tests P O} (h : Equivalent Γ d e)
    (w : Admissible Γ Γ' id) : Equivalent Γ' d e :=
  h.plug w

/-- Observe a filler by plugging it into the context and running the outer test. -/
def Tests.pull (Δ : Tests Q O) (K : P → Q) : Tests P O where
  Test := Δ.Test
  observe t x := Δ.observe t (K x)

def Tests.pullAdmissible (Δ : Tests Q O) (K : P → Q) : Admissible (Δ.pull K) Δ K :=
  ⟨id, fun _ _ => rfl⟩

/-- If assembly commutes with interpretation, the same outer test observes either path. -/
def Tests.pullSquare {X : Type x} {Y : Type y} (Δ : Tests Q O) (insert : X → Y)
    (part : X → P) (whole : Y → Q) (evaluate : P → Q)
    (commutes : ∀ x : X, whole (insert x) = evaluate (part x)) :
    Admissible ((Δ.pull evaluate).pull part) (Δ.pull whole) insert :=
  ⟨id, fun t x => congrArg (Δ.observe t) (commutes x)⟩

/-- Each generator is checked in the same ambient family. -/
theorem soundPath {step : P → P → Type k}
    (sound : ∀ {x y : P}, step x y → Equivalent Γ x y) :
    {x y : P} → Steps step x y → Equivalent Γ x y
  | _, _, .refl => .refl _ _
  | _, _, .cons first rest => (sound first).trans (soundPath sound rest)

end Sonatina.Contextual
