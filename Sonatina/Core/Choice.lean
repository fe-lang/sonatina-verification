import Sonatina.Core.Hole

/-!
# Choosing a minimum-cost candidate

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

/-- Consume a reversed prefix. The current minimum covers the suffix in its
original order. Prepending an earlier candidate wins ties and shifts the
old position by one. Cache the winning cost across comparisons. -/
private def rank (cost : Y → Nat) :
    (rev : List (Candidate Δ source)) → {suffix : List (Candidate Δ source)} →
    (m : Minimum cost suffix) → (price : Nat) → cost m.winner.term = price →
    Minimum cost (rev.reverseAux suffix)
  | [], _, m, _, _ => m
  | a :: rev, suffix, m, price, priced =>
    let next := cost a.term
    if h : next ≤ price then
      let best : Minimum cost (a :: suffix) :=
        ⟨a, .here, fun c i => match i.uncons with
          | .inl e => e.toEq.symm ▸ ⟨Nat.le_refl _⟩
          | .inr j => ⟨Nat.le_trans (priced ▸ h : next ≤ cost m.winner.term) (m.least c j).down⟩⟩
      rank cost rev best next rfl
    else
      let best : Minimum cost (a :: suffix) :=
        ⟨m.winner, .there m.position, fun c i => match i.uncons with
          | .inl e => e.toEq.symm ▸ ⟨priced ▸ Nat.le_of_not_le h⟩
          | .inr j => m.least c j⟩
      rank cost rev best price priced

/-- Reverse all but the last candidate, which seeds the minimum. Both
tail calls preserve the original pool index by reduction. -/
private def collect (cost : Y → Nat) (rev : List (Candidate Δ source))
    (a : Candidate Δ source) : (rest : List (Candidate Δ source)) →
    Minimum cost (rev.reverseAux (a :: rest))
  | b :: bs => collect cost (a :: rev) b bs
  | [] =>
    let seed : Minimum cost [a] := ⟨a, .here, fun _ i => match i.uncons with
      | .inl h => h.toEq.symm ▸ ⟨Nat.le_refl _⟩
      | .inr j => nomatch j⟩
    match rev with
    | [] => seed
    | b :: bs => rank cost (b :: bs) seed (cost a.term) rfl

/-- Minimize whole-program cost, keeping the first minimum in source-first order. -/
def choose (cost : Y → Nat) (others : List (Candidate Δ source)) :
    Minimum cost (original Δ source :: others) :=
  collect cost [] (original Δ source) others

end Candidate

end Sonatina
