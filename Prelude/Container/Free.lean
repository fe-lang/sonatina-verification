import Prelude.Container.Section

/-!
# Computations and implementations

Computations that call a container interface, and implementations of one interface by
calls to another. This is Aberlé's `Free` and `def:implementation`. Structural agreement
(`Agreement`) and congruences (`Congruence`) live in `Prop` with zero axioms.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' s''' p''' u v w z

namespace Prelude.Container

/-- A computation that returns an `α` after a well-founded sequence of calls to `C`. Each call
selects a shape and continues with the response at a position of that shape. The shapes, the
positions, and the values have independent universe levels. -/
inductive Free (C : Container.{s, p}) (α : Type u) : Type (max s p u) where
  /-- Return a value. -/
  | pure (value : α) : Free C α
  /-- Call a shape, and continue at each response. -/
  | request (shape : C.Shape) (next : C.Pos shape → Free C α) : Free C α

namespace Free

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
variable {α : Type u} {β : Type v} {γ : Type w}

/-- One call that returns its response. -/
def call (a : C.Shape) : Free C (C.Pos a) := .request a .pure

/-- Continue each returned value with a computation. -/
def bind : Free C α → (α → Free C β) → Free C β
  | .pure a, f => f a
  | .request a k, f => .request a (fun i => (k i).bind f)

/-- Relabel the returned value. -/
def map (f : α → β) (x : Free C α) : Free C β := x.bind (fun a => .pure (f a))

/-- Interpret each call by a closed provider. -/
def run (provider : Section C) : Free C α → α
  | .pure a => a
  | .request a k => run provider (k (provider a))

/-- Structural equality of computations without function extensionality, living in `Prop`. -/
inductive Agreement : Free C α → Free C α → Prop where
  | pure {a b : α} (value : a = b) : Agreement (.pure a) (.pure b)
  | request (shape : C.Shape) {k k' : C.Pos shape → Free C α}
      (next : ∀ i : C.Pos shape, Agreement (k i) (k' i)) :
      Agreement (.request shape k) (.request shape k')

namespace Agreement

theorem refl : (x : Free C α) → Agreement x x
  | .pure _ => .pure rfl
  | .request a k => .request a (fun i => refl (k i))

theorem ofEq {x y : Free C α} (same : x = y) : Agreement x y :=
  same ▸ refl x

theorem symm {x y : Free C α} (h : Agreement x y) : Agreement y x := by
  induction h with
  | pure e => exact .pure e.symm
  | request a _ ih => exact .request a ih

theorem pureEq {a b : α} (h : Agreement (C := C) (.pure a) (.pure b)) : a = b := by
  cases h with | pure e => exact e

theorem reqShape {s₁ s₂ : C.Shape} {k₁ : C.Pos s₁ → Free C α} {k₂ : C.Pos s₂ → Free C α}
    (h : Agreement (.request s₁ k₁) (.request s₂ k₂)) : s₁ = s₂ := by
  cases h
  rfl

theorem reqNext {a : C.Shape} {k₁ k₂ : C.Pos a → Free C α}
    (h : Agreement (.request a k₁) (.request a k₂)) (i : C.Pos a) :
    Agreement (k₁ i) (k₂ i) := by
  cases h with | request _ next => exact next i

theorem trans {x y z : Free C α} (h : Agreement x y) (second : Agreement y z) : Agreement x z := by
  induction h generalizing z with
  | pure e =>
      cases second with
      | pure e' => exact .pure (e.trans e')
  | request a _ ih =>
      cases second with
      | request _ next' => exact .request a (fun i => ih i (next' i))

/-- Bind respects agreement of the computation and of each continuation. -/
theorem bind {x y : Free C α} {f g : α → Free C β} (h : Agreement x y)
    (k : ∀ a : α, Agreement (f a) (g a)) : Agreement (x.bind f) (y.bind g) := by
  induction h with
  | pure e =>
      cases e
      exact k _
  | request a _ ih => exact .request a ih

/-- Agreeing computations return the same value from agreeing providers. -/
theorem run {f g : Section C} {x y : Free C α} (h : Agreement x y) (same : Homotopy f g) :
    x.run f = y.run g := by
  induction h with
  | pure e => exact e
  | @request a _ k₂ _ ih =>
      exact (ih (f a)).trans (congrArg (fun i => (k₂ i).run g) (same a))

end Agreement

/-- The left unit law of `bind`. It holds by computation. -/
theorem pureBind (a : α) (f : α → Free C β) : (Free.pure a).bind f = f a := rfl

/-- The right unit law of `bind`, as an agreement. -/
theorem bindPure : (x : Free C α) → Agreement (x.bind .pure) x
  | .pure _ => .pure rfl
  | .request a k => .request a (fun i => bindPure (k i))

/-- The associativity of `bind`, as an agreement. -/
theorem bindAssoc (f : α → Free C β) (g : β → Free C γ) :
    (x : Free C α) → Agreement ((x.bind f).bind g) (x.bind (fun a => (f a).bind g))
  | .pure a => .refl ((f a).bind g)
  | .request a k => .request a (fun i => bindAssoc f g (k i))

/-- The interpretation of a bind: the run of the continuation at the value of the first run. -/
theorem runBind (provider : Section C) (f : α → Free C β) :
    (x : Free C α) → (x.bind f).run provider = (f (x.run provider)).run provider
  | .pure _ => rfl
  | .request a k => runBind provider f (k (provider a))

end Free

/-- An implementation of `C` by calls to `D`: a computation for each shape of `C` that returns
a response of that shape. -/
def Impl (C : Container.{s, p}) (D : Container.{s', p'}) : Type (max s p s' p') :=
  (a : C.Shape) → Free D (C.Pos a)

/-- An implementation with one call at each shape. -/
def Hom.toImpl {C : Container.{s, p}} {D : Container.{s', p'}} (f : Hom C D) : Impl C D :=
  fun a => .request (f.shape a) (fun i => .pure (f.position a i))

namespace Free

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
variable {α : Type u} {β : Type v}

/-- Replace each call to `C` with its implementation. -/
def subst (g : Impl C D) : Free C α → Free D α
  | .pure a => .pure a
  | .request a k => (g a).bind (fun i => subst g (k i))

end Free

namespace Impl

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
  {G : Container.{s''', p'''}}

/-- The implementation with one call at each shape. -/
def id (C : Container.{s, p}) : Impl C C := Free.call

/-- Composition in traversal order: the calls of `f` are implemented by `g`. -/
def trans (f : Impl C D) (g : Impl D E) : Impl C E := fun a => (f a).subst g

/-- The closed provider of `C` that an implementation gives from a closed provider of `D`. -/
def run (f : Impl C D) (provider : Section D) : Section C := fun a => (f a).run provider

/-- The implementation of a family sum that has a given implementation at each index. -/
def copair {ι : Type z} {F : ι → Container.{s, p}} (f : (i : ι) → Impl (F i) D) :
    Impl (sigma F) D := fun a => f a.1 a.2

/-- The implementation that returns the response of a closed provider without a call. -/
def ofSection (f : Section C) : Impl C D := fun a => .pure (f a)

/-- The implementation without a call gives its closed provider. -/
theorem ofSectionRun (f : Section C) (provider : Section D) :
    Homotopy ((ofSection f).run provider) f := fun _ => rfl

/-- Agreement of two implementations: agreement of their computations at each shape. -/
def Agreement (f g : Impl C D) : Prop := ∀ a : C.Shape, Free.Agreement (f a) (g a)

end Impl

namespace Free

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
variable {α : Type u} {β : Type v}

/-- Substitution respects agreement of the computation and of the implementation. -/
theorem Agreement.subst {x y : Free C α} {g g' : Impl C D} (h : Agreement x y)
    (same : Impl.Agreement g g') : Agreement (x.subst g) (y.subst g') := by
  induction h with
  | pure e => exact .pure e
  | request a _ ih => exact (same a).bind ih

/-- Substitution preserves `bind`. -/
theorem substBind (g : Impl C D) (f : α → Free C β) :
    (x : Free C α) →
      Agreement ((x.bind f).subst g) ((x.subst g).bind (fun a => (f a).subst g))
  | .pure a => .refl ((f a).subst g)
  | .request a k =>
      ((Agreement.refl (g a)).bind (fun i => substBind g f (k i))).trans
        (bindAssoc _ _ (g a)).symm

/-- The substitution of the implementation with one call agrees with the computation. -/
theorem substId : (x : Free C α) → Agreement (x.subst (Impl.id C)) x
  | .pure _ => .pure rfl
  | .request a k => .request a (fun i => substId (k i))

/-- Two substitutions agree with one substitution of the composite. -/
theorem substTrans (g : Impl C D) (h : Impl D E) :
    (x : Free C α) → Agreement ((x.subst g).subst h) (x.subst (g.trans h))
  | .pure _ => .pure rfl
  | .request a k =>
      (substBind h _ (g a)).trans
        ((Agreement.refl ((g a).subst h)).bind (fun i => substTrans g h (k i)))

/-- The interpretation of a substitution: the run with the provider that the implementation
gives. -/
theorem runSubst (g : Impl C D) (provider : Section D) :
    (x : Free C α) → (x.subst g).run provider = x.run (g.run provider)
  | .pure _ => rfl
  | .request a k =>
      (runBind provider _ (g a)).trans (runSubst g provider (k ((g a).run provider)))

/-- A computation whose calls are all pure makes no call: it returns the value of its run. -/
theorem substOfSection (f : Section C) :
    (x : Free C α) → Agreement (x.subst (Impl.ofSection (D := D) f)) (.pure (x.run f))
  | .pure _ => .pure rfl
  | .request a k => substOfSection f (k (f a))

end Free

namespace Impl

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
  {G : Container.{s''', p'''}}

namespace Agreement

theorem refl (f : Impl C D) : Agreement f f := fun a => .refl (f a)

theorem symm {f g : Impl C D} (h : Agreement f g) : Agreement g f := fun a => (h a).symm

theorem trans {f g k : Impl C D} (h : Agreement f g) (j : Agreement g k) : Agreement f k :=
  fun a => (h a).trans (j a)

end Agreement

/-- The implementation with one call is a left unit of composition. -/
theorem idTrans (f : Impl C D) : Agreement ((id C).trans f) f := fun a => Free.bindPure (f a)

/-- The implementation with one call is a right unit of composition. -/
theorem transId (f : Impl C D) : Agreement (f.trans (id D)) f := fun a => Free.substId (f a)

/-- Composition of implementations is associative. -/
theorem transAssoc (f : Impl C D) (g : Impl D E) (h : Impl E G) :
    Agreement ((f.trans g).trans h) (f.trans (g.trans h)) :=
  fun a => Free.substTrans g h (f a)

/-- Composition respects agreement of the two implementations. -/
theorem transCongr {f f' : Impl C D} {g g' : Impl D E} (h : Agreement f f') (k : Agreement g g') :
    Agreement (f.trans g) (f'.trans g') := fun a => (h a).subst k

/-- The interpretation of a composite. -/
theorem runTrans (f : Impl C D) (g : Impl D E) (provider : Section E) :
    Homotopy ((f.trans g).run provider) (f.run (g.run provider)) :=
  fun a => Free.runSubst g provider (f a)

/-- The implementation with one call gives the supplied provider. -/
theorem runId (provider : Section C) : Homotopy ((id C).run provider) provider :=
  fun _ => rfl

/-- Implementations that agree give providers that agree pointwise. -/
theorem runCongr {f g : Impl C D} {provider provider' : Section D} (h : Agreement f g)
    (k : Homotopy provider provider') : Homotopy (f.run provider) (g.run provider') :=
  fun a => (h a).run k

end Impl

namespace Free

variable {C : Container.{s, p}} {D : Container.{s', p'}} {α : Type u}

/-- A congruence of the computations of an interface. -/
structure Congruence (C : Container.{s, p}) (α : Type u) where
  Rel : Free C α → Free C α → Prop
  agree : ∀ {x y : Free C α}, Agreement x y → Rel x y
  symm : ∀ {x y : Free C α}, Rel x y → Rel y x
  trans : ∀ {x y z : Free C α}, Rel x y → Rel y z → Rel x z
  request : ∀ (a : C.Shape) {k k' : C.Pos a → Free C α},
    (∀ i : C.Pos a, Rel (k i) (k' i)) → Rel (.request a k) (.request a k')

namespace Congruence

theorem refl (c : Congruence.{s, p, u} C α) (x : Free C α) : c.Rel x x := c.agree (.refl x)

/-- Agreement is a congruence, and each congruence has it. -/
def agreement (C : Container.{s, p}) (α : Type u) : Congruence.{s, p, u} C α where
  Rel := Agreement
  agree h := h
  symm h := h.symm
  trans h k := h.trans k
  request a _ _ next := .request a next

/-- A congruence relates two binds of one computation when it relates their continuations at
each value. -/
theorem bind {β : Type v} (c : Congruence.{s, p, u} C α) : (x : Free C β) →
    {f g : β → Free C α} → (∀ b : β, c.Rel (f b) (g b)) → c.Rel (x.bind f) (x.bind g)
  | .pure b, _, _, h => h b
  | .request a k, _, _, h => c.request a fun i => bind c (k i) h

/-- The congruence of the source of an implementation, from a congruence of its target. -/
def along (g : Impl C D) (c : Congruence.{s', p', u} D α) : Congruence.{s, p, u} C α where
  Rel x y := c.Rel (x.subst g) (y.subst g)
  agree h := c.agree (h.subst (Impl.Agreement.refl g))
  symm h := c.symm h
  trans h k := c.trans h k
  request a _ _ next := c.bind (g a) next

/-- Agreement after the substitution of an implementation is a congruence. -/
def subst (g : Impl C D) : Congruence.{s, p, u} C α := (agreement D α).along g

end Congruence

end Free

namespace Hom

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}

/-- `toImpl` preserves the identity. -/
theorem toImplId (C : Container.{s, p}) : (Hom.id C).toImpl = Impl.id C := rfl

/-- `toImpl` preserves composition. -/
theorem toImplTrans (f : Hom C D) (g : Hom D E) :
    (f.trans g).toImpl = f.toImpl.trans g.toImpl := rfl

/-- `toImpl` preserves interpretation. -/
theorem toImplRun (f : Hom C D) (provider : Section D) : f.toImpl.run provider = f.run provider :=
  rfl

end Hom

end Prelude.Container
