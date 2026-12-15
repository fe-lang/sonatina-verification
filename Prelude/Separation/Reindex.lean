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

universe r a b c d e f g h i j k n p q v x

namespace Prelude.PRSA.Poly.Lens

open Container

variable {R : Type r} [PRSA R] {P : Poly.{r,a,b} R} {Q : Poly.{r,c,d} R}
  {P' : Poly.{r,e,f} R} {Q' : Poly.{r,g,h} R}
  {T : Poly.{r,i,j} R} {T' : Poly.{r,k,n} R}

/-- Pointwise equality of the polynomial maps, including all return routes. -/
def Agrees (l m : Lens P Q) := (t : R) → Hom.Agreement (l.hom t) (m.hom t)

namespace Agrees

def refl (l : Lens P Q) : l.Agrees l := fun _ => Hom.Agreement.refl _

def symm {l m : Lens P Q} (w : l.Agrees m) : m.Agrees l :=
  fun t => (w t).symm

def trans {l m n : Lens P Q} (w : l.Agrees m) (v : m.Agrees n) : l.Agrees n :=
  fun t => (w t).trans (v t)

def whisker {l m : Lens P Q} {u v : Lens Q T} (w : l.Agrees m) (z : u.Agrees v) :
    (l.trans u).Agrees (m.trans v) :=
  fun t => Hom.transCongr (w t) (z t)

/-- Precomposition maps both return routes through the same decoder. -/
def before {u v : Lens Q T} (l : Lens P Q) (w : u.Agrees v) :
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
    (left : Lens P P') (right : Lens Q Q') :=
  (top.trans right).Agrees (left.trans bottom)

namespace Square

variable {l : Lens P Q} {m : Lens P' Q'} {u : Lens P P'} {v : Lens Q Q'}

def horizontal {l' : Lens Q T} {m' : Lens Q' T'} {w : Lens T T'}
    (s : Square l m u v) (s' : Square l' m' v w) :
    Square (l.trans l') (m.trans m') u w :=
  (Agrees.before l s').trans (Agrees.whisker s (.refl m'))

def vertical {n : Lens T T'} {w : Lens P' T} {z : Lens Q' T'}
    (s : Square l m u v) (s' : Square m n w z) :
    Square l n (u.trans w) (v.trans z) :=
  (Agrees.whisker s (.refl z)).trans (Agrees.before u s')

/-- Read a square with an invertible source side as conjugation. -/
def conjugate {a : Rename P P'} (s : Square l m a.to v) :
    ((a.inv.trans l).trans v).Agrees m :=
  (Agrees.before a.inv s).trans (a.toInv.whisker (.refl m))

/-- Both paths give the same result at the changed target boundary. -/
def run {X : R → Type x} {t : R} (s : Square l m u v) (z : P.Step X t)
    (provider : Section (Q'.signature t)) :
    Poly.run (l.apply z) ((v.hom t).run provider) ≡
      Poly.run (m.apply (u.apply z)) provider :=
  runAgreement (l := l.trans v) (m := u.trans m) z (s t _) provider

end Square

/-! A component of a lift at one admitted source issue. -/

section Action
variable {C : Container.{a,b}} {D : Container.{c,d}}
  {A : DepPoly.{a,b,p,q} C} {B : DepPoly.{c,d,i,j} D}
  {s : C.Shape} {w : A.Pre s} {y z : D.Ext (C.Pos s)}

structure Action (A : DepPoly C) (B : DepPoly D) (s : C.Shape) (w : A.Pre s)
    (y : D.Ext (C.Pos s)) where
  admit : B.Pre y.1
  decode : (d : D.Pos y.1) → B.Post y.1 admit d → A.Post s w (y.2 d)

namespace Action

/-- Eliminate the issue identity first. Each postcondition then travels
along the very reply path supplied by the polynomial comparison. -/
def move (e : Ext.Agreement D y z) : Action A B s w y → Action A B s w z :=
  Ext.Agreement.ind (fun y z _ => Action A B s w y → Action A B s w z)
    (fun _ _ _ paths action =>
      ⟨action.admit, fun d post =>
        Identity.transport (A.Post s w) (paths d) (action.decode d post)⟩) e

/-- Compare independently supplied evidence on the same component.
The postcondition of the provider depends on the chosen admission. -/
structure Same (g h : Action A B s w y) where
  pre : g.admit ≡ h.admit
  post : (d : D.Pos y.1) → (v : B.Post y.1 g.admit d) →
    g.decode d v ≡ h.decode d (Identity.transport (fun a => B.Post y.1 a d) pre v)

def Same.refl (g : Action A B s w y) : Same g g := ⟨.refl, fun _ _ => .refl⟩

def eval (g : Action A B s w y) {p : Section D} (ok : Evidence B p) :
    A.Post s w (y.run p) :=
  g.decode _ (ok _ g.admit)

def Same.eval {g h : Action A B s w y} (k : Same g h) {p : Section D} (ok : Evidence B p) :
    g.eval ok ≡ h.eval ok :=
  (k.post _ (ok _ g.admit)).trans
    (Identity.cong (h.decode _) (Identity.depCong (ok y.1) k.pre))

def evalMove (e : Ext.Agreement D y z) (g : Action A B s w y)
    {p : Section D} (ok : Evidence B p) :
    Identity.transport (A.Post s w) (e.run (f := p) (g := p) (fun _ => .refl)) (g.eval ok) ≡
      (move e g).eval ok :=
  Ext.Agreement.ind
    (fun y _ e => (act : Action A B s w y) →
      Identity.transport (A.Post s w) (e.run (f := p) (g := p) (fun _ => .refl))
        (act.eval ok) ≡ (move e act).eval ok)
    (fun _ _ _ _ _ => .refl) e g

/-- Identity and successive changes of presentation act pointwise on evidence. -/
def moveRefl (g : Action A B s w y) : Same (move (.refl y) g) g := .refl _

def moveTrans {o : D.Ext (C.Pos s)}
    (e : Ext.Agreement D y z) (f : Ext.Agreement D z o) (g : Action A B s w y) :
    Same (move (e.trans f) g) (move f (move e g)) :=
  Ext.Agreement.ind
    (fun y z e => (o : D.Ext (C.Pos s)) → (f : Ext.Agreement D z o) →
      (g : Action A B s w y) → Same (move (e.trans f) g) (move f (move e g)))
    (fun a u v paths o f g =>
      let e' : Ext.Agreement D (α := C.Pos s) ⟨a, u⟩ ⟨a, v⟩ := ⟨.refl, paths⟩
      Identity.ind (fun b p => (k : D.Pos b → C.Pos s) →
        (t : (d : D.Pos a) → v d ≡ k (Identity.transport D.Pos p d)) →
        let f' : Ext.Agreement D (α := C.Pos s) ⟨a, v⟩ ⟨b, k⟩ := ⟨p, t⟩
        Same (move (e'.trans f') g) (move f' (move e' g)))
        (fun _ t => ⟨.refl, fun d h =>
          Identity.transportTrans (A.Post s w) (paths d) (t d) (g.decode d h)⟩)
        f.shape o.2 f.values) e o f g

end Action
end Action

namespace Lift

variable {l m : Lens P Q} {A : P.Spec} {B : Q.Spec}

def component (f : l.Lift A B) {t : R} (s : P.Issue t) (w : (A t).Pre s) :
    Action (A t) (B t) s w ((l.hom t).component s) :=
  ⟨f.pre s w, f.post s w⟩

/-- Generate the second derivation from the first and a polynomial comparison. -/
def move (e : l.Agrees m) (f : l.Lift A B) : m.Lift A B where
  pre s w := (Action.move (e _ s) (f.component s w)).admit
  post s w := (Action.move (e _ s) (f.component s w)).decode

/-- Agreement of lifts over this particular base comparison. -/
def Above (e : l.Agrees m) (f : l.Lift A B) (g : m.Lift A B) :=
  (t : R) → (s : P.Issue t) → (w : (A t).Pre s) →
    Action.Same (Action.move (e t s) (f.component s w)) (g.component s w)

def aboveMove (e : l.Agrees m) (f : l.Lift A B) : Above e f (f.move e) :=
  fun _ _ _ => .refl _

/-- A source reply and its postcondition witness travel together. -/
def Above.answer {e : l.Agrees m} {f : l.Lift A B} {g : m.Lift A B}
    (h : Above e f g) {t : R} {p : Section (Q.signature t)} (ok : Evidence (B t) p)
    (s : P.Issue t) (w : (A t).Pre s) :
    (⟨(l.hom t).run p s, f.provider ok s w⟩ : (d : (P.signature t).Pos s) × (A t).Post s w d)
      ≡ ⟨(m.hom t).run p s, g.provider ok s w⟩ :=
  Identity.sigma ((e t s).run (f := p) (g := p) (fun _ => .refl))
    ((Action.evalMove (e t s) (f.component s w) ok).trans ((h t s w).eval ok))

/-- Execute both derivations. The returned index, result and proof agree
as a dependent triple, even when the result predicate inspects the index. -/
def Above.run {e : l.Agrees m} {f : l.Lift A B} {g : m.Lift A B}
    (h : Above e f g) {t : R} {p : Section (Q.signature t)} (ok : Evidence (B t) p)
    {X : R → Type x} {F : (u : R) → X u → Type v} {z : P.Step X t} (c : Check A F z) :
    (⟨(Poly.run (l.apply z) p).1, (Poly.run (l.apply z) p).2, (f.check c).run ok⟩ :
      (u : R) × (r : X u) × F u r) ≡
    ⟨(Poly.run (m.apply z) p).1, (Poly.run (m.apply z) p).2, (g.check c).run ok⟩ :=
  let a := (P.expose X t).to z
  Identity.cong (fun y : (d : (P.signature t).Pos a.1) × (A t).Post a.1 c.1 d =>
    (⟨y.1.1, a.2 y.1, c.2 y.1 y.2⟩ : (u : R) × (r : X u) × F u r))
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

def square (u : Rename P P') (v : Rename Q Q') (l : Lens P Q) :
    Square l (u.reindex v l) u.to v.to :=
  u.invTo.symm.whisker (.refl (l.trans v.to))

/-- Reuse an existing verification for an independently implemented bottom
edge. The square supplies its comparison with the conjugated top edge. -/
def Verified.reindex (a : u.Verified A A') (b : v.Verified B B')
    (s : Square l m u.to v.to) (f : l.Lift A B) : m.Lift A' B' :=
  ((a.inv.trans f).trans b.to).move (s.conjugate (a := u))

def Verified.above (a : u.Verified A A') (b : v.Verified B B')
    (s : Square l m u.to v.to) (f : l.Lift A B) :
    Lift.Above (s.conjugate (a := u)) ((a.inv.trans f).trans b.to) (a.reindex b s f) :=
  Lift.aboveMove _ _

end Rename

end Prelude.PRSA.Poly.Lens
