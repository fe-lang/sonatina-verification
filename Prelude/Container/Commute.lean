import Prelude.Container.Verified

/-!
# Calls that commute in a congruence of computations

Two calls commute in a congruence when the congruence relates the two orders of the calls, for
each continuation. A call is copyable when
the congruence relates two calls of it to one call whose response goes to the two places.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p u v v' w z x y

namespace Prelude.Container

/-- The specification of a class of calls. -/
def DepPoly.admit {C : Container.{s, p}} (P : C.Shape → Type w) : DepPoly.{s, p, w, 0} C where
  Pre := P
  Post _ _ _ := PUnit

namespace Free.Congruence

variable {C : Container.{s, p}} {α : Type u} {β : Type v}
  {γ : Type v'}

variable (eqv : Congruence.{s, p, u} C α)

/-- Two calls commute in a congruence: it relates the two orders of the calls, for each
continuation. -/
def Commute (a b : C.Shape) : Prop :=
  ∀ k : C.Pos a → C.Pos b → Free C α,
    eqv.Rel (.request a fun i => .request b fun j => k i j)
      (.request b fun j => .request a fun i => k i j)

/-- A call is copyable in a congruence: two calls of it are one call whose response goes to the
two places. -/
def Copyable (a : C.Shape) : Prop :=
  ∀ k : C.Pos a → C.Pos a → Free C α,
    eqv.Rel (.request a fun i => .request a fun j => k i j) (.request a fun i => k i i)

variable {eqv}

section Classes

variable {P : C.Shape → Type x} {Q : C.Shape → Type y}

/-- A call changes order with a computation, when it commutes with each call of the
computation. -/
theorem Commute.past (commute : ∀ (a b : C.Shape), P a → Q b → eqv.Commute a b)
    {a : C.Shape} (pa : P a) {G : γ → Type z} : {c : Free C γ} →
    FreeDep (DepPoly.admit Q) G c → (k : C.Pos a → γ → Free C α) →
    eqv.Rel (.request a fun i => c.bind (k i)) (c.bind fun j => .request a fun i => k i j)
  | .pure j, _, k => eqv.refl (.request a fun i => k i j)
  | .request b f, h, k =>
      match h.parts with
      | ⟨pb, rest⟩ =>
          eqv.trans (commute a b pa pb fun i j => (f j).bind (k i))
            (eqv.request b fun j => Commute.past commute pa (rest j ⟨⟩) k)

end Classes

section Values

variable {P : C.Shape → Type x}

/-- A computation is copyable when each pair of its calls commutes and each call is copyable. -/
theorem Copyable.bind (comm : ∀ (a b : C.Shape), P a → P b → eqv.Commute a b)
    (copy : ∀ (a : C.Shape), P a → eqv.Copyable a) {F : β → Type z} :
    {a : Free C β} → FreeDep (DepPoly.admit P) F a →
    (k : β → β → Free C α) →
    eqv.Rel (a.bind fun i => a.bind fun j => k i j) (a.bind fun i => k i i)
  | .pure i, _, k => eqv.refl (k i i)
  | .request a f, h, k =>
      match h.parts with
      | ⟨pa, rest⟩ =>
          eqv.trans
            (eqv.request a fun i =>
              eqv.symm
                (Commute.past (P := P) (Q := P) comm pa
                  (rest i ⟨⟩) fun i' j => (f i').bind (k j)))
            (eqv.trans
              (copy a pa fun i i' => (f i).bind fun j => (f i').bind (k j))
              (eqv.request a fun i => Copyable.bind comm copy (rest i ⟨⟩) k))

end Values

end Free.Congruence

end Prelude.Container
