import Sonatina.Core.Hole

/-!
# Choosing among certified realizations

All candidates answer to one source and one observer. The caller owns the
alternatives and can compare them again under a different cost function.
-/

set_option autoImplicit false
set_option genInjectivity false

universe y o x

namespace Sonatina

open Prelude Contextual
open scoped Prelude

variable {Y : Type y} {O : Type o}

structure Candidate (Δ : Tests Y O) (source : Y) where
  term : Y
  correct : Equivalent Δ source term

namespace Candidate

variable {Δ : Tests Y O} {source : Y}

def original (Δ : Tests Y O) (source : Y) : Candidate Δ source :=
  ⟨source, .refl _ _⟩

def refill {X : Type x} {K : X → Y} (f : Hole.Factor K source) (x : X)
    (h : Equivalent (Δ.pull K) f.original x) : Candidate Δ source :=
  ⟨K x, f.refill h⟩

/-- A position in the supplied list and a bound against every other position. -/
structure Minimum (cost : Y → Nat) (pool : List (Candidate Δ source)) where
  winner : Candidate Δ source
  position : Elem winner pool
  least : (c : Candidate Δ source) → Elem c pool → PLift (cost winner.term ≤ cost c.term)

private def rank (cost : Y → Nat) (a : Candidate Δ source) :
    (rest : List (Candidate Δ source)) → Minimum cost (a :: rest)
  | [] => ⟨a, .here, fun _ i => match i.uncons with
      | .inl h => h.toEq.symm ▸ ⟨Nat.le_refl _⟩
      | .inr j => nomatch j⟩
  | b :: bs =>
    let m := rank cost b bs
    if h : cost a.term ≤ cost m.winner.term then
      ⟨a, .here, fun c i => match i.uncons with
        | .inl e => e.toEq.symm ▸ ⟨Nat.le_refl _⟩
        | .inr j => ⟨Nat.le_trans h (m.least c j).down⟩⟩
    else
      ⟨m.winner, .there m.position, fun c i => match i.uncons with
        | .inl e => e.toEq.symm ▸ ⟨Nat.le_of_not_le h⟩
        | .inr j => m.least c j⟩

/-- Minimize whole-program cost, retaining the source on a tie or an empty list. -/
def choose (cost : Y → Nat) (others : List (Candidate Δ source)) :
    Minimum cost (original Δ source :: others) :=
  rank cost (original Δ source) others

end Candidate

end Sonatina
