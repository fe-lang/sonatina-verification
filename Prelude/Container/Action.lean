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

/-- Eliminate the issue equality first. Each postcondition then travels
along the reply equality supplied by the polynomial comparison. -/
def move (e : Ext.Agreement D y z) : Action A B s w y → Action A B s w z :=
  Ext.Agreement.ind (fun y z _ => Action A B s w y → Action A B s w z)
    (fun _ _ _ paths action =>
      ⟨action.admit, fun d post =>
        Eq.rec (motive := fun v _ => A.Post s w v) (action.decode d post) (paths d)⟩) e

/-- Compare independently supplied evidence on the same component. -/
structure Same (g h : Action A B s w y) : Prop where
  pre : g.admit = h.admit
  post : ∀ (d : D.Pos y.1) (v : B.Post y.1 g.admit d),
    g.decode d v = h.decode d (Eq.rec (motive := fun a _ => B.Post y.1 a d) v pre)

theorem Same.refl (g : Action A B s w y) : Same g g := ⟨rfl, fun _ _ => rfl⟩

def eval (g : Action A B s w y) {p : Section D} (ok : Evidence B p) :
    A.Post s w (y.run p) :=
  g.decode _ (ok _ g.admit)

theorem Same.eval {g h : Action A B s w y} (k : Same g h) {p : Section D} (ok : Evidence B p) :
    g.eval ok = h.eval ok := by
  rcases g with ⟨g1, g2⟩
  rcases h with ⟨h1, h2⟩
  rcases k with ⟨pre, post⟩
  cases pre
  exact post (p y.1) (ok y.1 g1)

theorem evalMove (e : Ext.Agreement D y z) (g : Action A B s w y)
    {p : Section D} (ok : Evidence B p) :
    (e.run (f := p) (g := p) (fun _ => rfl) ▸ g.eval ok) = (move e g).eval ok := by
  rcases y with ⟨a, f1⟩
  rcases z with ⟨b, f2⟩
  rcases e with ⟨shape, values⟩
  cases shape
  rfl

/-- Identity and successive changes of presentation act pointwise on evidence. -/
theorem moveRefl (g : Action A B s w y) : Same (move (.refl y) g) g := .refl _

private theorem recTrans {α : Type a} (P : α → Type b) {x y z : α}
    (p : x = y) (q : y = z) (v : P x) :
    Eq.rec (motive := fun t _ => P t) v (p.trans q) =
      Eq.rec (motive := fun t _ => P t) (Eq.rec (motive := fun t _ => P t) v p) q := by
  cases p; cases q; rfl

private theorem recSymm {α : Type a} (P : α → Type b) {x y : α}
    (p : x = y) (v : P x) :
    Eq.rec (motive := fun t _ => P t) (Eq.rec (motive := fun t _ => P t) v p) p.symm = v := by
  cases p; rfl

theorem moveTrans {o : D.Ext (C.Pos s)}
    (e : Ext.Agreement D y z) (f : Ext.Agreement D z o) (g : Action A B s w y) :
    Same (move (e.trans f) g) (move f (move e g)) := by
  rcases y with ⟨a, f1⟩
  rcases z with ⟨b, f2⟩
  rcases o with ⟨c, f3⟩
  rcases e with ⟨s1, v1⟩
  rcases f with ⟨s2, v2⟩
  cases s1
  cases s2
  exact ⟨rfl, fun d h => recTrans (A.Post s w) (v1 d) (v2 d) (g.decode d h)⟩

theorem Same.trans {g h l : Action A B s w u} (a : Same g h) (b : Same h l) : Same g l := by
  rcases g with ⟨g1, g2⟩
  rcases h with ⟨h1, h2⟩
  rcases l with ⟨l1, l2⟩
  rcases a with ⟨p1, q1⟩
  rcases b with ⟨p2, q2⟩
  cases p1
  cases p2
  exact ⟨rfl, fun d z => (q1 d z).trans (q2 d z)⟩

theorem Same.symm {g h : Action A B s w u} (a : Same g h) : Same h g := by
  rcases g with ⟨g1, g2⟩
  rcases h with ⟨h1, h2⟩
  rcases a with ⟨p, q⟩
  cases p
  exact ⟨rfl, fun d z => (q d z).symm⟩

theorem moveBack (e : Ext.Agreement D u v) (g : Action A B s w u) :
    Same (move e.symm (move e g)) g := by
  rcases u with ⟨a, f1⟩
  rcases v with ⟨b, f2⟩
  rcases e with ⟨shape, values⟩
  cases shape
  exact ⟨rfl, fun d z => recSymm (A.Post s w) (values d) (g.decode d z)⟩

theorem Same.moveAlong (e : Ext.Agreement D u v) {g h : Action A B s w u} (k : Same g h) :
    Same (move e g) (move e h) := by
  rcases u with ⟨a, f1⟩
  rcases v with ⟨b, f2⟩
  rcases e with ⟨shape, values⟩
  cases shape
  rcases g with ⟨g1, g2⟩
  rcases h with ⟨h1, h2⟩
  rcases k with ⟨pre, post⟩
  cases pre
  exact ⟨rfl, fun d z => congrArg (fun x => values d ▸ x) (post d z)⟩

/-- Compose two components at an admitted issue. -/
def seq (g : Action A B s w u) {o : E.Ext (D.Pos u.1)} (h : Action B F u.1 g.admit o) :
    Action A F s w (E.map u.2 o) :=
  DepPoly.act.comp g o.2 h

private theorem decodePath (g : Action A B s w u) {d d' : D.Pos u.1}
    (p : d = d') (z : B.Post u.1 g.admit d) :
    Eq.rec (motive := fun x _ => A.Post s w x) (g.decode d z) (congrArg u.2 p) =
      g.decode d' (Eq.rec (motive := fun x _ => B.Post u.1 g.admit x) z p) := by
  cases p; rfl

theorem before (g : Action A B s w u) {o o' : E.Ext (D.Pos u.1)}
    (e : Ext.Agreement E o o') {h : Action B F u.1 g.admit o}
    {l : Action B F u.1 g.admit o'} (k : Same (move e h) l) :
    Same (move (e.map u.2) (g.seq h)) (g.seq l) := by
  rcases o with ⟨a, f1⟩
  rcases o' with ⟨b, f2⟩
  rcases e with ⟨shape, values⟩
  cases shape
  rcases h with ⟨h1, h2⟩
  rcases l with ⟨l1, l2⟩
  rcases k with ⟨pre, post⟩
  cases pre
  exact ⟨rfl, fun d z =>
    (decodePath g (values d) (h2 d z)).trans (congrArg (g.decode (f2 d)) (post d z))⟩

theorem after {l : Hom D E} (g : l.Lift B F)
    (e : Ext.Agreement D u v) {h : Action A B s w u} {k : Action A B s w v}
    (m : Same (move e h) k) :
    Same (move ((Hom.Agreement.refl l).apply e) (h.seq (g _ h.admit))) (k.seq (g _ k.admit)) := by
  rcases u with ⟨a, f1⟩
  rcases v with ⟨b, f2⟩
  rcases e with ⟨shape, values⟩
  cases shape
  rcases h with ⟨h1, h2⟩
  rcases k with ⟨k1, k2⟩
  rcases m with ⟨pre, post⟩
  cases pre
  exact ⟨rfl, fun d z => post (l.position a d) ((g a h1).decode d z)⟩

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

/-- Precondition witness for `l.demand A`, carrying an erased equality on the target shape. -/
structure DemandPre (A : DepPoly.{a,b,p,q} C) (t : D.Shape) where
  source : C.Shape
  pre : A.Pre source
  eq : l.shape source = t

/-- The exact contract on a provider called through `l`. The original input
and its admission are evidence. Only the selected shape reaches the provider. -/
def demand (A : DepPoly.{a,b,p,q} C) : DepPoly D where
  Pre t := DemandPre l A t
  Post _ m x := A.Post m.source m.pre (l.position m.source (m.eq.symm ▸ x))

/-- Expose the requirement on the provider inside a verified call. -/
def toDemand {g : Section D} (ok : Evidence A (l.run g)) : Evidence (l.demand A) g :=
  fun _ ⟨s, h, e⟩ => by cases e; exact ok s h

/-- Any provider meeting the requirement verifies the enclosing call. -/
def ofDemand {g : Section D} (ok : Evidence (l.demand A) g) : Evidence A (l.run g) :=
  fun s h => ok _ ⟨s, h, rfl⟩

theorem ofToDemand {g : Section D} (ok : Evidence A (l.run g)) :
    l.ofDemand (l.toDemand ok) = ok := rfl

theorem toOfDemand {g : Section D} (ok : Evidence (l.demand A) g)
    (t : D.Shape) (m : (l.demand A).Pre t) :
    l.toDemand (l.ofDemand ok) t m = ok t m := by
  rcases m with ⟨s, h, e⟩
  cases e
  rfl

/-- One action at each admitted input suffices to use the provider contract B. -/
def demandMap (act : l.Lift A B) : (l.demand A).Map B :=
  fun _ ⟨s, h, e⟩ => by
    cases e
    exact act s h

def ofDemandMap (m : (l.demand A).Map B) : l.Lift A B :=
  fun s h => m _ ⟨s, h, rfl⟩

/-- A nested call can expose the requirement directly or one interface at a time. -/
def demandTrans (m : Hom D E) (A : DepPoly.{a,b,p,q} C) :
    ((l.trans m).demand A).Map (m.demand (l.demand A)) :=
  fun _ ⟨s, h, e⟩ => ⟨⟨l.shape s, ⟨s, h, rfl⟩, e⟩, fun _ post => post⟩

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
