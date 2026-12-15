import Sonatina.Core.Contextual

/-!
# Factoring and refilling an interpreted context

A factor of an interpreted program records the original filler and reconstruction.
The caller supplies the context and its observations.
-/

set_option autoImplicit false
set_option genInjectivity false

universe x x' y o

namespace Sonatina.Hole

open Prelude Sonatina.Contextual
open scoped Prelude

variable {X : Type x} {X' : Type x'} {Y : Type y} {O : Type o} {K : X → Y} {d : Y} {Δ : Tests Y O}

/-- A particular decomposition. The equality is in the chosen carrier of wholes. -/
structure Factor (K : X → Y) (d : Y) where
  original : X
  rebuild : K original ≡ d

/-- Exact obligation on a candidate, including when the context itself has changed. -/
def Exact (K : X → Y) (Δ : Tests Y O) (d : Y) (x : X) := Equivalent Δ d (K x)

/-- A new boundary can have a different filler type. Compare after both assemblies. -/
def Factor.refactor (f : Factor K d) {K' : X' → Y} {x' : X'}
    (h : Equivalent Δ (K f.original) (K' x')) : Exact K' Δ d x' :=
  fun t => (Identity.cong (Δ.observe t) f.rebuild).symm.trans (h t)

/-- At a fixed boundary the induced tests suffice. -/
def Factor.refill (f : Factor K d) {x : X}
    (h : Equivalent (Δ.pull K) f.original x) : Exact K Δ d x :=
  f.refactor (h.plug (Δ.pullAdmissible K))

/-- Every correct refill meets the induced tests. -/
def Factor.necessary (f : Factor K d) {x : X} (h : Exact K Δ d x) :
    Equivalent (Δ.pull K) f.original x :=
  fun t => (Identity.cong (Δ.observe t) f.rebuild).trans (h t)

end Sonatina.Hole
