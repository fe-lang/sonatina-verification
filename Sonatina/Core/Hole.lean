import Sonatina.Core.Contextual

/-!
# Factoring and refilling an interpreted context

A factor of an interpreted program records the original filler and reconstruction.
An assembly builds syntax for one join. The context, split, filler and admission
are retained together. The caller supplies an interpretation and its observations.
-/

set_option autoImplicit false
set_option genInjectivity false

universe x x' y o r k f a g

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

/-- Rules for one join. Its context fixes the filler type. Admission may depend on
the particular binding, including the resources on either side. -/
structure Assembly (R : Type r) [PRSA R] where
  Context : R → Type k
  Filler : {r : R} → Context r → R → Type f
  Fits : (t : R) → PRSA.Conj Context Filler t → Type a

namespace Assembly

variable {R : Type r} [PRSA R] (A : Assembly R) {r s t : R}

/-- A node of the syntax. Its external resource is fixed even when the internal
boundary changes. Both the binding path and the admission are part of the term. -/
structure Term (t : R) where
  parts : PRSA.Conj A.Context A.Filler t
  fits : A.Fits t parts

def Choices (k : A.Context r) (w : PRSA.Sep r s t) :=
  (x : A.Filler k s) × A.Fits t { px := k, sep := w, qx := x }

def insert (k : A.Context r) (w : PRSA.Sep r s t) (x : A.Choices k w) : A.Term t :=
  ⟨{ px := k, sep := w, qx := x.1 }, x.2⟩

/-- Reassembly uses the stored witness. No reassociation or choice of split occurs. -/
def focus (d : A.Term t) : Factor (A.insert d.parts.px d.parts.sep) d :=
  ⟨⟨d.parts.qx, d.fits⟩, .refl⟩

/-- A uniform proof for all admitted fillings. The conclusion may depend on the
resulting resource and on the actual syntax supplied to the interpreter. -/
def Certifies (k : A.Context r) (goal : {u : R} → A.Term u → Type g) :=
  PRSA.DWand (fun u z => (a : A.Fits u z) → goal (u := u) ⟨z, a⟩) k

def certify {k : A.Context r} {goal : {u : R} → A.Term u → Type g}
    (h : A.Certifies k goal) (w : PRSA.Sep r s t) (x : A.Choices k w) :
    goal (A.insert k w x) :=
  h w x.1 x.2

end Assembly

end Sonatina.Hole
