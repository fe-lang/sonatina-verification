import Prelude

/-!
# Contextual equivalence for a specified family of tests

A test names a closing experiment, including the input. The family determines
which experiments are admissible. A substitution carries a map of outer tests
to inner tests and justification that the observations agree under that map.
-/

set_option autoImplicit false
set_option genInjectivity false

universe p q o t

namespace Sonatina.Contextual

open Prelude

structure Tests (P : Type p) (O : Type o) where
  Test : Type t
  observe : Test → P → O

variable {P : Type p} {Q : Type q} {O : Type o} {Γ : Tests P O} {Δ : Tests Q O} {d e : P}

def Equivalent (Γ : Tests P O) (d e : P) : Prop :=
  ∀ t : Γ.Test, Γ.observe t d = Γ.observe t e

theorem Equivalent.refl (Γ : Tests P O) (d : P) : Equivalent Γ d d := fun _ => rfl

/-- The same inner experiment must work for every occupant of the hole. -/
structure Admissible (Γ : Tests P O) (Δ : Tests Q O) (plug : P → Q) where
  inside : Δ.Test → Γ.Test
  agrees : ∀ (t : Δ.Test) (x : P), Δ.observe t (plug x) = Γ.observe (inside t) x

theorem Equivalent.plug {B : P → Q} (h : Equivalent Γ d e) (w : Admissible Γ Δ B) :
    Equivalent Δ (B d) (B e) :=
  fun t => (w.agrees t d).trans ((h (w.inside t)).trans (w.agrees t e).symm)

/-- Observe a filler by plugging it into the context and running the outer test. -/
def Tests.pull (Δ : Tests Q O) (K : P → Q) : Tests P O where
  Test := Δ.Test
  observe t x := Δ.observe t (K x)

def Tests.pullAdmissible (Δ : Tests Q O) (K : P → Q) : Admissible (Δ.pull K) Δ K :=
  ⟨id, fun _ _ => rfl⟩

end Sonatina.Contextual
