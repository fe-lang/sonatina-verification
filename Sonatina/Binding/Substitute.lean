import Sonatina.Binding.Algebra

/-!
# Substitution of destinations in a rotation

An enclosing join supplies the destination of each outstanding import.
Subtrees supply the destinations of their exported entries. Both factorizations
dispatch directly through these assignments, which may identify destinations.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B C M N Z : Interface S} {x : S} {Y : Type v}

def feedBefore (w : Comp A B M) (t : Comp M C Z)
    (a : Elem x A.exports → Y) (b : Elem x B.exports → Y)
    (c : Elem x C.exports → Y) (z : Elem x Z.imports → Y) : Sources A B C Z x → Y
  | .inl i => Sum.elim b (fun j => Sum.elim c z (t.left j)) (w.left i)
  | .inr (.inl i) => Sum.elim a (fun j => Sum.elim c z (t.left j)) (w.right i)
  | .inr (.inr (.inl i)) => Sum.elim (fun j => Sum.elim a b (w.expose j)) z (t.right i)
  | .inr (.inr (.inr i)) => Sum.elim (fun j => Sum.elim a b (w.expose j)) c (t.expose i)

def feedAfter (p : Comp A N Z) (q : Comp B C N)
    (a : Elem x A.exports → Y) (b : Elem x B.exports → Y)
    (c : Elem x C.exports → Y) (z : Elem x Z.imports → Y) : Sources A B C Z x → Y
  | .inl i => Sum.elim (fun j => Sum.elim b c (q.expose j)) z (p.left i)
  | .inr (.inl i) => Sum.elim c (fun j => Sum.elim a z (p.right j)) (q.left i)
  | .inr (.inr (.inl i)) => Sum.elim b (fun j => Sum.elim a z (p.right j)) (q.right i)
  | .inr (.inr (.inr i)) => Sum.elim a (fun j => Sum.elim b c (q.expose j)) (p.expose i)

private def distribute {L R T : Type u} (f : T → Y)
    {l : L → T} {r : R → T} {a : L → Y} {b : R → Y}
    (p : (i : L) → f (l i) ≡ a i) (q : (i : R) → f (r i) ≡ b i) :
    (i : L ⊕ R) → f (Sum.elim l r i) ≡ Sum.elim a b i
  | .inl i => p i
  | .inr i => q i

section
variable {D : List S} (d : Boundary A B C Z D) (f : Elem x D → Y)
  {a : Elem x A.exports → Y} {b : Elem x B.exports → Y}
  {c : Elem x C.exports → Y} {z : Elem x Z.imports → Y}
  (ha : (j : Elem x A.exports) → f (d.a.put j) ≡ a j)
  (hb : (j : Elem x B.exports) → f (d.b.put j) ≡ b j)
  (hc : (j : Elem x C.exports) → f (d.c.put j) ≡ c j)
  (hz : (j : Elem x Z.imports) → f (d.z.put j) ≡ z j)

include ha hb hc hz

private def evalBefore (w : Comp A B M) (t : Comp M C Z) (i : Sources A B C Z x) :
    f (d.before w t x i) ≡ feedBefore w t a b c z i :=
  let imp := fun j => distribute f hc hz (t.left j)
  let exp := fun j => distribute f ha hb (w.expose j)
  match i with
  | .inl j => distribute f hb imp (w.left j)
  | .inr (.inl j) => distribute f ha imp (w.right j)
  | .inr (.inr (.inl j)) => distribute f exp hz (t.right j)
  | .inr (.inr (.inr j)) => distribute f exp hc (t.expose j)

private def evalAfter (p : Comp A N Z) (q : Comp B C N) (i : Sources A B C Z x) :
    f (d.after p q x i) ≡ feedAfter p q a b c z i :=
  let imp := fun j => distribute f ha hz (p.right j)
  let exp := fun j => distribute f hb hc (q.expose j)
  match i with
  | .inl j => distribute f exp hz (p.left j)
  | .inr (.inl j) => distribute f hc imp (q.left j)
  | .inr (.inr (.inl j)) => distribute f hb imp (q.right j)
  | .inr (.inr (.inr j)) => distribute f ha exp (p.expose j)

end

private def untag {L R : List S} (l : Elem x L → Y) (r : Elem x R → Y)
    (i : Elem x (L ++ R)) : Y :=
  Sum.elim l r ((BagSplit.append L R).classify i)

private def untagL {L R : List S} (l : Elem x L → Y) (r : Elem x R → Y) (i : Elem x L) :
    untag l r ((BagSplit.append L R).fromLeft i) ≡ l i :=
  Identity.cong (Sum.elim l r) ((BagSplit.append L R).classL i)

private def untagR {L R : List S} (l : Elem x L → Y) (r : Elem x R → Y) (i : Elem x R) :
    untag l r ((BagSplit.append L R).fromRight i) ≡ r i :=
  Identity.cong (Sum.elim l r) ((BagSplit.append L R).classR i)

/-- Pointwise route comparison for arbitrary external and leaf assignments
at the selected signature, including assignments that share a destination. -/
def Reassociated.substitute {w : Comp A B M} {t : Comp M C Z}
    (r : Reassociated w t) (x : S) {Y : Type v}
    (a : Elem x A.exports → Y) (b : Elem x B.exports → Y)
    (c : Elem x C.exports → Y) (z : Elem x Z.imports → Y)
    (i : Sources A B C Z x) :
    feedBefore w t a b c z i ≡ feedAfter r.outer r.inner a b c z i :=
  let d := Boundary.tag A B C Z
  let f := untag (untag a b) (untag c z)
  let l := untagL (untag a b) (untag c z)
  let h := untagR (untag a b) (untag c z)
  let ha := fun j => (l ((BagSplit.append _ _).fromLeft j)).trans (untagL a b j)
  let hb := fun j => (l ((BagSplit.append _ _).fromRight j)).trans (untagR a b j)
  let hc := fun j => (h ((BagSplit.append _ _).fromLeft j)).trans (untagL c z j)
  let hz := fun j => (h ((BagSplit.append _ _).fromRight j)).trans (untagR c z j)
  (evalBefore d f ha hb hc hz w t i).symm.trans
    ((Identity.cong f (r.same x i)).trans (evalAfter d f ha hb hc hz r.outer r.inner i))

end Sonatina.Binding
