import Prelude.Separation.Reindex

/-!
# Pasting verification over commuting squares

The paths used for transporting admissions and postconditions are exactly
those of the pasted base square. All comparisons are pointwise.
-/

set_option autoImplicit false
set_option genInjectivity false

universe a b c d e f i j k n r x y

namespace Prelude.PRSA.Poly.Lens

open Container

variable {R : Type r} [PRSA R] {P : Poly.{r,a,b} R} {Q : Poly.{r,c,d} R}
  {P' : Poly.{r,e,f} R} {Q' : Poly.{r,x,y} R}
  {T : Poly.{r,i,j} R} {T' : Poly.{r,k,n} R}

namespace Lift.Above

variable {l m n : Lens P Q} {A : P.Spec} {B : Q.Spec} {C : T.Spec}
  {e : l.Agrees m} {f : m.Agrees n} {a : l.Lift A B} {b : m.Lift A B} {c : n.Lift A B}

theorem trans (h : Above e a b) (k : Above f b c) : Above (e.trans f) a c :=
  fun t s w => (Action.moveTrans (e t s) (f t s) (a t s w)).trans
    ((Action.Same.moveAlong (f t s) (h t s w)).trans (k t s w))

theorem symm (h : Above e a b) : Above e.symm b a :=
  fun t s w => (Action.Same.moveAlong (e t s).symm (h t s w).symm).trans
    (Action.moveBack (e t s) (a t s w))

theorem before {u v : Lens Q T} {d : u.Agrees v} {j : u.Lift B C} {k : v.Lift B C}
    (a : l.Lift A B) (h : Above d j k) :
    Above (Agrees.before l d) (a.trans j) (a.trans k) :=
  fun t s w => Action.before (a t s w) (d t (l.send s))
    (h t (l.send s) (a t s w).admit)

theorem after {u : Lens Q T} (h : Above e a b) (j : u.Lift B C) :
    Above (e.whisker (.refl u)) (a.trans j) (b.trans j) :=
  fun t s w => Action.after (l := u.hom t) (j t) (e t s) (h t s w)

end Lift.Above

namespace Square

variable {l : Lens P Q} {m : Lens P' Q'} {u : Lens P P'} {v : Lens Q Q'}
  {A : P.Spec} {B : Q.Spec} {A' : P'.Spec} {B' : Q'.Spec} {C : T.Spec} {C' : T'.Spec}

/-- The displayed square compares the two composite verifications over the
chosen paths of the base square. -/
def Verified (s : Square l m u v) (a : l.Lift A B) (b : m.Lift A' B')
    (i : u.Lift A A') (j : v.Lift B B') : Prop :=
  Lift.Above s (a.trans j) (i.trans b)

namespace Verified

variable {s : Square l m u v} {a : l.Lift A B} {b : m.Lift A' B'}
  {i : u.Lift A A'} {j : v.Lift B B'}

theorem horizontal {l' : Lens Q T} {m' : Lens Q' T'} {w : Lens T T'}
    {s' : Square l' m' v w} {a' : l'.Lift B C} {b' : m'.Lift B' C'} {k : w.Lift C C'}
    (h : Verified s a b i j) (h' : Verified s' a' b' j k) :
    Verified (Square.horizontal s s') (a.trans a') (b.trans b') i k :=
  (Lift.Above.before a h').trans (Lift.Above.after h b')

theorem vertical {n : Lens T T'} {w : Lens P' T} {z : Lens Q' T'}
    {s' : Square m n w z} {b' : n.Lift C C'} {i' : w.Lift A' C} {j' : z.Lift B' C'}
    (h : Verified s a b i j) (h' : Verified s' b b' i' j') :
    Verified (Square.vertical s s') a b' (i.trans i') (j.trans j') :=
  (Lift.Above.after h j').trans (Lift.Above.before i h')

end Verified
end Square

namespace Rename

def trans (u : Rename P Q) (v : Rename Q T) : Rename P T where
  to := u.to.trans v.to
  inv := v.inv.trans u.inv
  invTo := ((Agrees.before u.to v.invTo).whisker (.refl u.inv)).trans u.invTo
  toInv := ((Agrees.before v.inv u.toInv).whisker (.refl v.to)).trans v.toInv

def Verified.trans {u : Rename P Q} {v : Rename Q T} {A : P.Spec} {B : Q.Spec} {C : T.Spec}
    (a : u.Verified A B) (b : v.Verified B C) : (u.trans v).Verified A C where
  to := a.to.trans b.to
  inv := b.inv.trans a.inv
  invTo := ((Lift.Above.before a.to b.invTo).after a.inv).trans a.invTo
  toInv := ((Lift.Above.before b.inv a.toInv).after b.to).trans b.toInv

/-- Conjugating the implementation and its evidence gives a commuting
verified square, using the very inverse law that constructed the base cell. -/
theorem Verified.square {u : Rename P P'} {v : Rename Q Q'} {l : Lens P Q}
    {A : P.Spec} {B : Q.Spec} {A' : P'.Spec} {B' : Q'.Spec}
    (a : u.Verified A A') (b : v.Verified B B') (g : l.Lift A B) :
    Square.Verified (u.square v l) g ((a.inv.trans g).trans b.to) a.to b.to :=
  a.invTo.symm.after (g.trans b.to)

end Rename

end Prelude.PRSA.Poly.Lens
