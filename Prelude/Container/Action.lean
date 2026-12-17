import Prelude.Container.Section

/-!
# Evidence for a single call

At an admitted caller input, a component of a polynomial morphism selects
a callee input and decodes its reply. An action chooses an admission for
that call and translates evidence for each reply to evidence for the
decoded result. A morphism induces an exact contract on the callee.
-/

set_option autoImplicit false
set_option genInjectivity false

universe a b c d e f i j p q

namespace Prelude.Container

variable {C : Container.{a,b}} {D : Container.{c,d}} {E : Container.{e,f}}
  {A : DepPoly.{a,b,p,q} C} {B : DepPoly.{c,d,i,j} D}
  {s : C.Shape} {w : A.Pre s} {y : D.Ext (C.Pos s)}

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

def eval (g : Action A B s w y) {p : Section D} (ok : Evidence B p) :
    A.Post s w (y.run p) :=
  g.decode _ (ok _ g.admit)

end Action

namespace Hom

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

end Prelude.Container
