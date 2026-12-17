import Sonatina.Sequent.Rel
import Sonatina.Bounce

/-! # Excluding a syntactically unused exit

A join or loop introduces a new head exit in its body. Track the index
of the excluded label through those binders. The proof applies to all
source runs, even before the body receives a target layout. -/

set_option autoImplicit false
set_option genInjectivity false

universe u p e v r err

namespace Sonatina.Sequent
open Prelude Sonatina.Binding Sonatina.Sequent

namespace Unused
section
variable {B : Type u} {A : Ty B} {D : Ctx B} {V : B → Type v}

private def slot (n : Nat) : {D : Ctx B} → Elem A D → Nat
  | _, .here => n
  | _, .there i => slot (n+1) i

private def index : (D : Ctx B) → ExitVal V D → Nat
  | [], z => PEmpty.elim z
  | _ :: D, z => Sum.elim (fun _ => 0) (fun y => (index D y).succ) z

private theorem inject (i : Elem A D) (x : Val V A) (n : Nat) :
    index (V := V) D (ExitVal.inject i x) + n = slot n i := by
  induction i generalizing n with
  | here => exact Nat.zero_add n
  | there _ ih => exact (Nat.succ_add _ n).trans (ih (n+1))

variable {R : Type r} {E : Type err} {n : Nat}

private def Avoid (n : Nat) (f : Relational.Comp R E (ExitVal V D)) : Prop :=
  ∀ {s z t}, f s (.inr (z,t)) → index (V := V) D z ≠ n

private theorem loop {f : Val V A → Relational.Comp R E (ExitVal V (A :: D))}
    (h : ∀ a, Avoid (V := V) (D := A :: D) (n+1) (f a))
    (x : Val V A) : Avoid (V := V) (D := D) n (Relational.iter f x) := by
  intro s z t path
  let inv := fun (_ : Val V A × R) (o : Relational.Out R E (ExitVal V D)) =>
    PLift (∀ z t, o = .inr (z,t) → index (V := V) D z ≠ n)
  refine (Loop.elim (R := inv) ?_ ?_ path).down z t rfl
  · rintro ⟨a,s⟩ out last
    refine ⟨?_⟩
    rintro v t rfl eq
    exact h a last (congrArg Nat.succ eq)
  · exact fun _ _ _ _ next => next

end

variable {R : Type r} {E : Type err} {L : Sig.{u,p,e}} {V : L.Base → Type v} (m : Container.Machine (Eff L V) R E) (ops : PureOp L V)

mutual
  private def consumer {α : Type} (n : Nat) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      ((∀ ρ x, Avoid (V := V) (D := D) n (k.eval (ElgotModel.rel m ops) ρ x)) →
        Bounce (Option α)) → Bounce (Option α)
    | _,_,_, .absurd, done => .more fun _ => done (fun _ x => PEmpty.elim x)
    | _,_,_, .covar i, done =>
      if eq : slot 0 i = n then .done none
      else .more fun _ => done (by
        intro ρ x s y t run
        cases run.down.down
        exact fun h => eq ((inject i x 0).symm.trans h))
    | _,_,_, .muTilde d, done => .more fun _ =>
      command n d fun h => .more fun _ => done (fun ρ x => h ⟨x,ρ⟩)
    | _,_,_, .drop d, done => .more fun _ =>
      command n d fun h => .more fun _ => done (fun ρ _ => h ρ)
    | _,_,_, .split mask d, done => .more fun _ =>
      command n d fun h => .more fun _ => done (fun ρ x => h (All.append (mask.select (x.1,x.2,⟨⟩)) ρ))
    | _,_,_, .caseSum a c b, done => .more fun _ =>
      consumer n a fun left => .more fun _ =>
      consumer n b fun right => .more fun _ => done (by
        intro ρ x
        cases x with
        | inl v => exact left (c.split ρ).1 v
        | inr v => exact right (c.split ρ).2 v)

  private def command {α : Type} (n : Nat) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) →
      ((∀ ρ, Avoid (V := V) (D := D) n (d.eval (ElgotModel.rel m ops) ρ)) →
        Bounce (Option α)) → Bounce (Option α)
    | _,_, .cut p c k, done => .more fun _ =>
      consumer n k fun h => .more fun _ => done (fun ρ => h (c.split ρ).2 (p.evalVal V ops (c.split ρ).1))
    | _,_, .perform op p c k, done => .more fun _ =>
      consumer n k fun h => .more fun _ => done (by
        intro ρ s z t run
        change Relational.resume _ (m (⟨op,p.evalVal V ops (c.split ρ).1⟩,s)) _ at run
        cases eq : m (⟨op,p.evalVal V ops (c.split ρ).1⟩,s) with
        | inl => rw [eq] at run; cases run.down.down
        | inr v =>
          rw [eq] at run
          exact h (c.split ρ).2 v.1 run)
    | _,_, .join d c k, done => .more fun _ =>
      command (n+1) d fun left => .more fun _ =>
      consumer n k fun right => .more fun _ => done (by
        rintro ρ s z t ⟨out,body,rest⟩
        cases out with
        | inl => cases rest.down.down
        | inr pair =>
          rcases pair with ⟨v,s'⟩
          cases v with
          | inl x => exact right (c.split ρ).2 x rest
          | inr y =>
            cases rest.down.down
            exact fun h => left (c.split ρ).1 body (congrArg Nat.succ h))
    | _,_, .loop p c k, done => .more fun _ =>
      consumer (n+1) k fun h => .more fun _ => done (fun ρ =>
        loop (h (c.split ρ).2) (p.evalVal V ops (c.split ρ).1))
end

end Unused

/-- A successful check rules out every return to the local handler. -/
def noHead {L : Sig.{u,p,e}} {V : L.Base → Type v} {R : Type r} {E : Type err}
    (m : Container.Machine (Eff L V) R E) (ops : PureOp L V)
    {A : Ty L.Base} {D Γ : Ctx L.Base} (d : Command L (A :: D) Γ) :
    Option (PLift (∀ {ρ : Env V Γ} {s t : R} {x : Val V A},
      d.eval (ElgotModel.rel m ops) ρ s (.inr (.inl x,t)) → False)) :=
  (Unused.command m ops 0 d fun h => .done (some ⟨fun {ρ _ _ _} run => h ρ run rfl⟩)).run

end Sonatina.Sequent
