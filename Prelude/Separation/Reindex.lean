import Prelude.Separation.Lens

/-!
# Commuting squares of resource-sensitive lenses

Work at fixed initial and resumption indices. Each square is a family of
polynomial comparisons at the initial index. The comparison remembers the
chosen path of issues and, over it, a path for each backward reply.

See docs/notes/reindexing.md for the positive part of the Int interpretation.
-/

set_option autoImplicit false
set_option genInjectivity false

universe r a b c d e f g h i j k n v x

namespace Prelude.PRSA.Poly.Lens

open Container

variable {R : Type r} [PRSA R] {P : Poly.{r,a,b} R} {Q : Poly.{r,c,d} R}
  {P' : Poly.{r,e,f} R} {Q' : Poly.{r,g,h} R}
  {T : Poly.{r,i,j} R} {T' : Poly.{r,k,n} R}

/-- Pointwise equality of the polynomial maps, including all return routes. -/
def Agrees (l m : Lens P Q) : Prop := ∀ t : R, Hom.Agreement (l.hom t) (m.hom t)

namespace Agrees

theorem refl (l : Lens P Q) : l.Agrees l := fun _ => Hom.Agreement.refl _

theorem symm {l m : Lens P Q} (w : l.Agrees m) : m.Agrees l :=
  fun t => (w t).symm

theorem trans {l m n : Lens P Q} (w : l.Agrees m) (v : m.Agrees n) : l.Agrees n :=
  fun t => (w t).trans (v t)

theorem whisker {l m : Lens P Q} {u v : Lens Q T} (w : l.Agrees m) (z : u.Agrees v) :
    (l.trans u).Agrees (m.trans v) :=
  fun t => Hom.transCongr (w t) (z t)

/-- Precomposition maps both return routes through the same decoder. -/
theorem before {u v : Lens Q T} (l : Lens P Q) (w : u.Agrees v) :
    (l.trans u).Agrees (l.trans v) :=
  fun t s => (w t (l.send s)).map ((l.hom t).position s)

end Agrees

/-- Two-sided change of presentation. Its inverse must preserve the indices too. -/
structure Rename (P : Poly R) (Q : Poly R) where
  to : Lens P Q
  inv : Lens Q P
  invTo : (to.trans inv).Agrees (id P)
  toInv : (inv.trans to).Agrees (id Q)

/-- A cell in the total positive fragment. The sides need not be invertible
for a directed square. Reindexing takes the forward sides of two renamings. -/
def Square (top : Lens P Q) (bottom : Lens P' Q')
    (left : Lens P P') (right : Lens Q Q') : Prop :=
  (top.trans right).Agrees (left.trans bottom)

namespace Square

variable {l : Lens P Q} {m : Lens P' Q'} {u : Lens P P'} {v : Lens Q Q'}

theorem horizontal {l' : Lens Q T} {m' : Lens Q' T'} {w : Lens T T'}
    (s : Square l m u v) (s' : Square l' m' v w) :
    Square (l.trans l') (m.trans m') u w :=
  (Agrees.before l s').trans (Agrees.whisker s (.refl m'))

theorem vertical {n : Lens T T'} {w : Lens P' T} {z : Lens Q' T'}
    (s : Square l m u v) (s' : Square m n w z) :
    Square l n (u.trans w) (v.trans z) :=
  (Agrees.whisker s (.refl z)).trans (Agrees.before u s')

/-- Read a square with an invertible source side as conjugation. -/
theorem conjugate {a : Rename P P'} (s : Square l m a.to v) :
    ((a.inv.trans l).trans v).Agrees m :=
  (Agrees.before a.inv s).trans (a.toInv.whisker (.refl m))

/-- Both paths give the same result at the changed target boundary. -/
theorem run {X : R → Type x} {t : R} (s : Square l m u v) (z : P.Step X t)
    (provider : Section (Q'.signature t)) :
    Poly.run (l.apply z) ((v.hom t).run provider) =
      Poly.run (m.apply (u.apply z)) provider :=
  runAgreement (l := l.trans v) (m := u.trans m) z (s t _) provider

end Square

namespace Lift

variable {l m : Lens P Q} {A : P.Spec} {B : Q.Spec}

/-- Generate the second derivation from the first and a polynomial comparison. -/
def move (e : l.Agrees m) (f : l.Lift A B) : m.Lift A B :=
  fun t s w => Action.move (e t s) (f t s w)

/-- Agreement of lifts over this particular base comparison. -/
def Above (e : l.Agrees m) (f : l.Lift A B) (g : m.Lift A B) : Prop :=
  ∀ (t : R) (s : P.Issue t) (w : (A t).Pre s),
    Action.Same (Action.move (e t s) (f t s w)) (g t s w)

theorem aboveMove (e : l.Agrees m) (f : l.Lift A B) : Above e f (f.move e) :=
  fun _ _ _ => .refl _

private theorem sigmaEq {α : Type i} {F : α → Type j} {x₁ x₂ : α} {y₁ : F x₁} {y₂ : F x₂}
    (p : x₁ = x₂) (q : Eq.rec (motive := fun z _ => F z) y₁ p = y₂) :
    (⟨x₁, y₁⟩ : Sigma F) = ⟨x₂, y₂⟩ := by
  cases p; cases q; rfl

/-- A source reply and its postcondition witness travel together. -/
theorem Above.answer {e : l.Agrees m} {f : l.Lift A B} {g : m.Lift A B}
    (h : Above e f g) {t : R} {p : Section (Q.signature t)} (ok : Evidence (B t) p)
    (s : P.Issue t) (w : (A t).Pre s) :
    (⟨(l.hom t).run p s, f.provider ok s w⟩ : (d : (P.signature t).Pos s) × (A t).Post s w d)
      = ⟨(m.hom t).run p s, g.provider ok s w⟩ :=
  sigmaEq ((e t s).run (f := p) (g := p) (fun _ => rfl))
    ((Action.evalMove (e t s) (f t s w) ok).trans ((h t s w).eval ok))

/-- Execute both derivations. The returned index, result and proof agree
as a dependent triple, even when the result predicate inspects the index. -/
theorem Above.run {e : l.Agrees m} {f : l.Lift A B} {g : m.Lift A B}
    (h : Above e f g) {t : R} {p : Section (Q.signature t)} (ok : Evidence (B t) p)
    {X : R → Type x} {F : (u : R) → X u → Type v} {z : P.Step X t} (c : Check A F z) :
    (⟨(Poly.run (l.apply z) p).1, (Poly.run (l.apply z) p).2, (f.check c).run ok⟩ :
      (u : R) × (r : X u) × F u r) =
    ⟨(Poly.run (m.apply z) p).1, (Poly.run (m.apply z) p).2, (g.check c).run ok⟩ :=
  let a := (P.expose X t).to z
  congrArg (fun y : (d : (P.signature t).Pos a.1) × (A t).Post a.1 c.1 d =>
    (⟨y.1.1, a.2 y.1.1 y.1.2, c.2 y.1 y.2⟩ : (u : R) × (r : X u) × F u r))
    (h.answer ok a.1 c.1)

end Lift

namespace Rename

variable {u : Rename P P'} {v : Rename Q Q'} {l : Lens P Q} {m : Lens P' Q'}
  {A : P.Spec} {A' : P'.Spec} {B : Q.Spec} {B' : Q'.Spec}

/-- Renaming evidence is reversible over the chosen two base round trips. -/
structure Verified (u : Rename P P') (A : P.Spec) (A' : P'.Spec) where
  to : u.to.Lift A A'
  inv : u.inv.Lift A' A
  invTo : Lift.Above u.invTo (to.trans inv) (.id A)
  toInv : Lift.Above u.toInv (inv.trans to) (.id A')

def refl (P : Poly R) : Rename P P :=
  ⟨id P, id P, .refl _, .refl _⟩

def Verified.refl (A : P.Spec) : (Rename.refl P).Verified A A :=
  ⟨.id A, .id A, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩

/-- Change both presentations of a lens by conjugation. -/
def reindex (u : Rename P P') (v : Rename Q Q') (l : Lens P Q) : Lens P' Q' :=
  (u.inv.trans l).trans v.to

theorem square (u : Rename P P') (v : Rename Q Q') (l : Lens P Q) :
    Square l (u.reindex v l) u.to v.to :=
  u.invTo.symm.whisker (.refl (l.trans v.to))

/-- Reuse an existing verification for an independently implemented bottom
edge. The square supplies its comparison with the conjugated top edge. -/
def Verified.reindex (a : u.Verified A A') (b : v.Verified B B')
    (s : Square l m u.to v.to) (f : l.Lift A B) : m.Lift A' B' :=
  ((a.inv.trans f).trans b.to).move (s.conjugate (a := u))

theorem Verified.above (a : u.Verified A A') (b : v.Verified B B')
    (s : Square l m u.to v.to) (f : l.Lift A B) :
    Lift.Above (s.conjugate (a := u)) ((a.inv.trans f).trans b.to) (a.reindex b s f) :=
  Lift.aboveMove _ _

end Rename

end Prelude.PRSA.Poly.Lens
