import Prelude.Container.Section

/-!
# Evidence for a single call

At an admitted caller input, a component of a polynomial morphism selects
a callee input and decodes its reply. An action chooses an admission for
that call and translates evidence for each reply to evidence for the
decoded result. Actions compose along the underlying morphisms.
-/

set_option autoImplicit false
set_option genInjectivity false

universe a b c d e f i j k n p q

namespace Prelude.Container

variable {C : Container.{a,b}} {D : Container.{c,d}} {E : Container.{e,f}}
  {A : DepPoly.{a,b,p,q} C} {B : DepPoly.{c,d,i,j} D} {F : DepPoly.{e,f,k,n} E}
  {s : C.Shape} {w : A.Pre s} {y z u v : D.Ext (C.Pos s)}

/-- Evidence over the component `y` at input `s` and admission `w`. -/
abbrev Action (A : DepPoly C) (B : DepPoly D) (s : C.Shape) (w : A.Pre s)
    (y : D.Ext (C.Pos s)) :=
  B.act y.1 (fun d => A.Post s w (y.2 d))

/-- Verification of a morphism is one action at each admitted input. -/
abbrev Hom.Lift (l : Hom C D) (A : DepPoly.{a,b,p,q} C) (B : DepPoly.{c,d,i,j} D) :=
  (s : C.Shape) → (h : A.Pre s) → Action A B s h (l.component s)

namespace Action

abbrev admit (g : Action A B s w y) : B.Pre y.1 := g.1

abbrev decode (g : Action A B s w y) (d : D.Pos y.1) :
    B.Post y.1 g.admit d → A.Post s w (y.2 d) := g.2 d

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
  DepPoly.act.comp g o.2 h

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

def after {l : Hom D E} (g : l.Lift B F)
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

namespace Hom

/-- A map over an unchanged interface lifts the identity morphism. -/
def Lift.id (A : DepPoly C) : (Hom.id C).Lift A A :=
  DepPoly.Map.id A

/-- The second action uses exactly the admission chosen by the first. -/
def Lift.trans {l : Hom C D} {m : Hom D E} (g : l.Lift A B) (h : m.Lift B F) :
    (l.trans m).Lift A F :=
  fun s w =>
    let step := g s w
    step.seq (h _ step.admit)

variable (l : Hom C D)

/-- The exact contract on a provider called through `l`. The original input
and its admission are evidence. Only the selected shape reaches the provider. -/
def demand (A : DepPoly.{a,b,p,q} C) : DepPoly D where
  Pre t := (s : C.Shape) × A.Pre s × (l.shape s ≡ t)
  Post _ m x := A.Post m.1 m.2.1 (l.position m.1 (Identity.transport D.Pos m.2.2.symm x))

/-- Expose the requirement on the provider inside a verified call. -/
def toDemand {g : Section D} (ok : Evidence A (l.run g)) : Evidence (l.demand A) g :=
  fun _ ⟨s, h, e⟩ => by cases e; exact ok s h

/-- Any provider meeting the requirement verifies the enclosing call. -/
def ofDemand {g : Section D} (ok : Evidence (l.demand A) g) : Evidence A (l.run g) :=
  fun s h => ok _ ⟨s, h, .refl⟩

def ofToDemand {g : Section D} (ok : Evidence A (l.run g)) :
    l.ofDemand (l.toDemand ok) ≡ ok := .refl

def toOfDemand {g : Section D} (ok : Evidence (l.demand A) g)
    (t : D.Shape) (m : (l.demand A).Pre t) :
    l.toDemand (l.ofDemand ok) t m ≡ ok t m := by
  obtain ⟨s, h, e⟩ := m
  cases e
  exact .refl

/-- One action at each admitted input suffices to use the provider contract B. -/
def demandMap (act : l.Lift A B) : (l.demand A).Map B :=
  fun _ ⟨s, h, e⟩ => by
    cases e
    exact act s h

def ofDemandMap (m : (l.demand A).Map B) : l.Lift A B :=
  fun s h => m _ ⟨s, h, .refl⟩

/-- A nested call can expose the requirement directly or one interface at a time. -/
def demandTrans (m : Hom D E) (A : DepPoly.{a,b,p,q} C) :
    ((l.trans m).demand A).Map (m.demand (l.demand A)) :=
  fun _ ⟨s, h, e⟩ => ⟨⟨l.shape s, ⟨s, h, .refl⟩, e⟩, fun _ post => post⟩

def demandTransInv (m : Hom D E) (A : DepPoly.{a,b,p,q} C) :
    (m.demand (l.demand A)).Map ((l.trans m).demand A) :=
  fun _ ⟨_, ⟨s, h, e⟩, t⟩ => by
    cases e
    exact ⟨⟨s, h, t⟩, fun _ post => post⟩

end Hom

namespace DepPoly.Map

variable {S T U : DepPoly C}

/-- A verification of the induced morphism at every input index. -/
abbrev Lift (f : S.Map T) (P : (a : C.Shape) → DepPoly (S.atIndex a))
    (Q : (a : C.Shape) → DepPoly (T.atIndex a)) :=
  (a : C.Shape) → (f.hom a).Lift (P a) (Q a)

def Lift.id (P : (a : C.Shape) → DepPoly (S.atIndex a)) : (Map.id S).Lift P P :=
  fun a => Hom.Lift.id (P a)

def Lift.trans {f : S.Map T} {g : T.Map U}
    {P : (a : C.Shape) → DepPoly (S.atIndex a)}
    {Q : (a : C.Shape) → DepPoly (T.atIndex a)}
    {R : (a : C.Shape) → DepPoly (U.atIndex a)}
    (h : f.Lift P Q) (k : g.Lift Q R) : (f.trans g).Lift P R :=
  fun a => Hom.Lift.trans (h a) (k a)

end DepPoly.Map

end Prelude.Container
