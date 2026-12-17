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

variable {Y : Type y} {O : Type o}

structure Candidate (Δ : Tests Y O) (source : Y) where
  term : Y
  correct : Equivalent Δ source term

namespace Candidate

variable {Δ : Tests Y O} {source : Y}

def original (Δ : Tests Y O) (source : Y) : Candidate Δ source :=
  ⟨source, .refl _ _⟩

/-- Chain local certificates at their actual intermediate term. -/
def compose (x : Candidate Δ source) (y : Candidate Δ x.term) : Candidate Δ source :=
  ⟨y.term, fun t => Δ.trans (x.correct t) (y.correct t)⟩

def refill {X : Type x} {K : X → Y} (f : Hole.Factor K source) (x : X)
    (h : Equivalent (Δ.pull K) f.original x) : Candidate Δ source :=
  ⟨K x, f.refill h⟩

/-- A strictly more expensive prefix characterizes stable tie breaking, even
when two occurrences carry the very same term. -/
inductive First (cost : Y → Nat) (x : Candidate Δ source) :
    {xs : List (Candidate Δ source)} → Elem x xs → Prop where
  | here {xs} : First cost x (.here (xs := xs))
  | there {xs} {a : Candidate Δ source} {i : Elem x xs} :
      cost x.term < cost a.term → First cost x i → First cost x (.there i)

/-- A position in the supplied list and a bound against every other position. -/
structure Minimum (cost : Y → Nat) (pool : List (Candidate Δ source)) where
  winner : Candidate Δ source
  position : Elem winner pool
  first : First cost winner position
  least : ∀ c : Candidate Δ source, Elem c pool → cost winner.term ≤ cost c.term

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
        ⟨a, .here, .here, fun c i => match i.uncons with
          | .inl e => e.down.symm ▸ Nat.le_refl _
          | .inr j => Nat.le_trans (priced ▸ h : next ≤ cost m.winner.term) (m.least c j)⟩
      rank cost rev best next rfl
    else
      let best : Minimum cost (a :: suffix) :=
        ⟨m.winner, .there m.position, .there (priced ▸ Nat.lt_of_not_le h) m.first, fun c i => match i.uncons with
          | .inl e => e.down.symm ▸ (priced ▸ Nat.le_of_not_le h)
          | .inr j => m.least c j⟩
      rank cost rev best price priced

/-- Reverse all but the last candidate, which seeds the minimum. Both
tail calls preserve the original pool index by reduction. -/
private def collect (cost : Y → Nat) (rev : List (Candidate Δ source))
    (a : Candidate Δ source) : (rest : List (Candidate Δ source)) →
    Minimum cost (rev.reverseAux (a :: rest))
  | b :: bs => collect cost (a :: rev) b bs
  | [] =>
    let seed : Minimum cost [a] := ⟨a, .here, .here, fun _ i => match i.uncons with
      | .inl h => h.down.symm ▸ Nat.le_refl _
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
