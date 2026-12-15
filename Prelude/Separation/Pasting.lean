import Prelude.Separation.Reindex

/-!
# Pasting verification over commuting squares

The paths used for transporting admissions and postconditions are exactly
those of the pasted base square. All comparisons are pointwise.
-/

set_option autoImplicit false
set_option genInjectivity false

universe a b c d e f i j k n p q r x y

namespace Prelude.PRSA.Poly.Lens

open Container

namespace Action

variable {C : Container.{a,b}} {D : Container.{c,d}} {E : Container.{e,f}}
  {A : DepPoly.{a,b,p,q} C} {B : DepPoly.{c,d,i,j} D} {F : DepPoly.{e,f,k,n} E}
  {s : C.Shape} {w : A.Pre s} {u v : D.Ext (C.Pos s)}

def Same.trans {g h l : Action A B s w u} (a : Same g h) (b : Same h l) : Same g l where
  pre := a.pre.trans b.pre
  post d z :=
    (a.post d z).trans ((b.post d _).trans (Identity.cong (l.decode d)
      (Identity.transportTrans (fun k => B.Post u.1 k d) a.pre b.pre z).symm))

def Same.symm {g h : Action A B s w u} (a : Same g h) : Same h g where
  pre := a.pre.symm
  post d z :=
    (Identity.cong (h.decode d)
      (Identity.symmTransport (fun k => B.Post u.1 k d) a.pre z).symm).trans (a.post d _).symm

def moveBack (e : Ext.Agreement D u v) (g : Action A B s w u) :
    Same (move e.symm (move e g)) g :=
  Ext.Agreement.ind
    (fun u _ e => (g : Action A B s w u) → Same (move e.symm (move e g)) g)
    (fun _ _ _ paths g => ⟨.refl, fun d z =>
      Identity.transportSymm (A.Post s w) (paths d) (g.decode d z)⟩) e g

def Same.moveAlong (e : Ext.Agreement D u v) {g h : Action A B s w u} (k : Same g h) :
    Same (move e g) (move e h) :=
  Ext.Agreement.ind
    (fun u _ e => (g h : Action A B s w u) → Same g h → Same (move e g) (move e h))
    (fun _ _ _ paths _ _ m =>
      ⟨m.pre, fun d z => Identity.cong (Identity.transport (A.Post s w) (paths d)) (m.post d z)⟩)
    e g h k

/-- Compose two components at an admitted issue. -/
def seq (g : Action A B s w u) {o : E.Ext (D.Pos u.1)} (h : Action B F u.1 g.admit o) :
    Action A F s w (E.map u.2 o) :=
  ⟨h.admit, fun d z => g.decode _ (h.decode d z)⟩

private def decodePath (g : Action A B s w u) {d d' : D.Pos u.1}
    (p : d ≡ d') (z : B.Post u.1 g.admit d) :
    Identity.transport (A.Post s w) (Identity.cong u.2 p) (g.decode d z) ≡
      g.decode d' (Identity.transport (B.Post u.1 g.admit) p z) :=
  Identity.ind (fun d' p =>
    Identity.transport (A.Post s w) (Identity.cong u.2 p) (g.decode d z) ≡
      g.decode d' (Identity.transport (B.Post u.1 g.admit) p z)) .refl p

def before (g : Action A B s w u) {o o' : E.Ext (D.Pos u.1)}
    (e : Ext.Agreement E o o') {h : Action B F u.1 g.admit o}
    {l : Action B F u.1 g.admit o'} (k : Same (move e h) l) :
    Same (move (e.map u.2) (g.seq h)) (g.seq l) :=
  Ext.Agreement.ind
    (fun o o' e => (h : Action B F u.1 g.admit o) → (l : Action B F u.1 g.admit o') →
      Same (move e h) l → Same (move (e.map u.2) (g.seq h)) (g.seq l))
    (fun _ _ _ paths h _ k => ⟨k.pre, fun d z =>
      (g.decodePath (paths d) (h.decode d z)).trans (Identity.cong (g.decode _) (k.post d z))⟩)
    e h l k

private def admitPath {a : D.Shape} {o : E.Ext (D.Pos a)}
    (g : (w : B.Pre a) → Action B F a w o)
    {h h' : B.Pre a} (p : h ≡ h') (d : E.Pos o.1) (z : F.Post o.1 (g h).admit d) :
    Identity.transport (fun w => B.Post a w (o.2 d)) p ((g h).decode d z) ≡
      (g h').decode d (Identity.transport (fun b => F.Post o.1 b d)
        (Identity.cong (fun w => (g w).admit) p) z) :=
  Identity.ind (fun h' p =>
    Identity.transport (fun w => B.Post a w (o.2 d)) p ((g h).decode d z) ≡
      (g h').decode d (Identity.transport (fun b => F.Post o.1 b d)
        (Identity.cong (fun w => (g w).admit) p) z)) .refl p

def after {l : Hom D E} (g : (s : D.Shape) → (h : B.Pre s) → Action B F s h (l.component s))
    (e : Ext.Agreement D u v) {h : Action A B s w u} {k : Action A B s w v}
    (m : Same (move e h) k) :
    Same (move ((Hom.Agreement.refl l).apply e) (h.seq (g _ h.admit))) (k.seq (g _ k.admit)) :=
  Ext.Agreement.ind
    (fun u v e => (h : Action A B s w u) → (k : Action A B s w v) → Same (move e h) k →
      Same (move ((Hom.Agreement.refl l).apply e) (h.seq (g _ h.admit))) (k.seq (g _ k.admit)))
    (fun a _ _ _ _ k m =>
      ⟨Identity.cong (fun w => (g a w).admit) m.pre, fun d z =>
        (m.post _ _).trans (Identity.cong (k.decode _) (admitPath (g a) m.pre d z))⟩)
    e h k m

end Action

variable {R : Type r} [PRSA R] {P : Poly.{r,a,b} R} {Q : Poly.{r,c,d} R}
  {P' : Poly.{r,e,f} R} {Q' : Poly.{r,x,y} R}
  {T : Poly.{r,i,j} R} {T' : Poly.{r,k,n} R}

namespace Lift.Above

variable {l m n : Lens P Q} {A : P.Spec} {B : Q.Spec} {C : T.Spec}
  {e : l.Agrees m} {f : m.Agrees n} {a : l.Lift A B} {b : m.Lift A B} {c : n.Lift A B}

def trans (h : Above e a b) (k : Above f b c) : Above (e.trans f) a c :=
  fun t s w => (Action.moveTrans (e t s) (f t s) (a.component s w)).trans
    ((Action.Same.moveAlong (f t s) (h t s w)).trans (k t s w))

def symm (h : Above e a b) : Above e.symm b a :=
  fun t s w => (Action.Same.moveAlong (e t s).symm (h t s w).symm).trans
    (Action.moveBack (e t s) (a.component s w))

def before {u v : Lens Q T} {d : u.Agrees v} {j : u.Lift B C} {k : v.Lift B C}
    (a : l.Lift A B) (h : Above d j k) :
    Above (Agrees.before l d) (a.trans j) (a.trans k) :=
  fun t s w => Action.before (a.component s w) (d t (l.send s))
    (h t (l.send s) (a.pre s w))

def after {u : Lens Q T} (h : Above e a b) (j : u.Lift B C) :
    Above (e.whisker (.refl u)) (a.trans j) (b.trans j) :=
  fun t s w => Action.after (l := u.hom t) (fun i p => j.component i p) (e t s) (h t s w)

end Lift.Above

namespace Square

variable {l : Lens P Q} {m : Lens P' Q'} {u : Lens P P'} {v : Lens Q Q'}
  {A : P.Spec} {B : Q.Spec} {A' : P'.Spec} {B' : Q'.Spec} {C : T.Spec} {C' : T'.Spec}

/-- The displayed square compares the two composite verifications over the
chosen paths of the base square. -/
def Verified (s : Square l m u v) (a : l.Lift A B) (b : m.Lift A' B')
    (i : u.Lift A A') (j : v.Lift B B') :=
  Lift.Above s (a.trans j) (i.trans b)

namespace Verified

variable {s : Square l m u v} {a : l.Lift A B} {b : m.Lift A' B'}
  {i : u.Lift A A'} {j : v.Lift B B'}

def horizontal {l' : Lens Q T} {m' : Lens Q' T'} {w : Lens T T'}
    {s' : Square l' m' v w} {a' : l'.Lift B C} {b' : m'.Lift B' C'} {k : w.Lift C C'}
    (h : Verified s a b i j) (h' : Verified s' a' b' j k) :
    Verified (Square.horizontal s s') (a.trans a') (b.trans b') i k :=
  (Lift.Above.before a h').trans (Lift.Above.after h b')

def vertical {n : Lens T T'} {w : Lens P' T} {z : Lens Q' T'}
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
def Verified.square {u : Rename P P'} {v : Rename Q Q'} {l : Lens P Q}
    {A : P.Spec} {B : Q.Spec} {A' : P'.Spec} {B' : Q'.Spec}
    (a : u.Verified A A') (b : v.Verified B B') (g : l.Lift A B) :
    Square.Verified (u.square v l) g ((a.inv.trans g).trans b.to) a.to b.to :=
  a.invTo.symm.after (g.trans b.to)

end Rename

end Prelude.PRSA.Poly.Lens
