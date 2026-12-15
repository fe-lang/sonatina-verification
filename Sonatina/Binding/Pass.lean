import Sonatina.Binding.Context

/-!
# Binding passes and their dependent verification

A pass computes a certified result for its actual input. Strategies
decide where an edit is attempted. The root contract is transported only
when the client chooses a result.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u b r y v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {Body : Interface S → Type b}
  {F T : Frontier S} {A Z : Interface S}

namespace Tree

structure Pass (Body : Interface S → Type b) where
  run : {F : Frontier S} → {K : Interface S} → (d : Tree Body F K) → Rewrite d

namespace Pass

/-- Apply one right rotation where the left child is a join. -/
def rotate : Pass Body where
  run
    | .join r t (.join l w a b) c => .rotate l r (w.reassociate t) a b c
    | .join r t (.leaf a) c => .keep (.join r t (.leaf a) c)
    | .leaf a => .keep (.leaf a)

def sequence (p q : Pass Body) : Pass Body where
  run d :=
    let e := p.run d
    e.thenDo (q.run e.term)

/-- The path belongs to this input. A subsequent pass must select a
position in the new tree. -/
def within (p : Pass Body) {d : Tree Body T Z} (i : d.Position F A) : Rewrite d :=
  i.replace (p.run i.focus.2.original)

private def visit (p : Pass Body) : {F : Frontier S} → {K : Interface S} →
    (d : Tree Body F K) → Rewrite d
  | _, _, .leaf a => p.run (.leaf a)
  | _, _, .join s w l r =>
    let children := Rewrite.under s l w r (visit p l) (visit p r)
    children.thenDo (p.run children.term)

/-- One visit per node of the input. Newly constructed nodes are left
for a subsequent traversal. -/
def bottomUp (p : Pass Body) : Pass Body := ⟨visit p⟩

end Pass

open PRSA PRSA.Poly

namespace Rewrite

variable {d : Tree Body F A} (p : Rewrite d) {R : Type r} [PRSA R] (P : Protocol R S)

def square : Lens.Square (P.wire d.route) (P.wire p.term.route) (.id _) (.id _) :=
  P.agrees _ _ p.same.route

variable {U : (P.ports (Source F A)).Spec} {V : (P.ports (Target F A)).Spec}

/-- Only the existing derivation for the enclosing program is needed.
The admission and decoder move along the same polynomial comparison. -/
def transport (h : (P.wire d.route).Lift U V) :
    (k : (P.wire p.term.route).Lift U V) × Lens.Lift.Above (p.square P) h k :=
  ⟨Lens.Lift.move (p.square P) h, Lens.Lift.aboveMove (p.square P) h⟩

/-- Reuse the original caller's dependent separating implication. -/
def verify (h : (P.wire d.route).Lift U V) {X : R → Type y} {H : (u : R) → X u → Type v}
    {i : R} {m : (P.ports (Source F A)).Step X i} (ok : Verify U H m) :
    Verify V H ((P.wire p.term.route).apply m) :=
  (verifyIso V H _).inv ((p.transport P h).1.check ((verifyIso U H m).to ok))

end Rewrite
end Tree

end Sonatina.Binding
