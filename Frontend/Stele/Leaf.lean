import Frontend.Stele.Dialect

/-! # Projection onto the internal scalar ABI

A successful projection is a sublanguage witness. Reinserting every operation
by the canonical signature morphism recovers the exact original sequent. -/

set_option autoImplicit false
namespace Frontend.Stele.Procedure
open Sonatina Sonatina.Sequent

def includeOp : SigHom Leaf.Pure Leaf.Eff L.Pure L.Eff where
  pure := id
  eff op := match op with
    | .revert => .inr (.inr .revert)

private theorem both {X Y Z : Type} {a b : X} {c d : Y} (f : X → Y → Z)
    (x : a = b) (y : c = d) : f a c = f b d := by cases x; cases y; rfl

private def producer {A : Sequent.Ty Unit} {Γ : Ctx Unit} (p : Producer L A Γ) :
    {z : Producer Leaf A Γ // z.mapSig includeOp = p} :=
  match p with
  | .unit => ⟨.unit,rfl⟩
  | .var => ⟨.var,rfl⟩
  | .inl p => ⟨.inl (producer p).val,congrArg Producer.inl (producer p).property⟩
  | .inr p => ⟨.inr (producer p).val,congrArg Producer.inr (producer p).property⟩
  | .prim op p => ⟨.prim op (producer p).val,congrArg (Producer.prim op) (producer p).property⟩
  | .pair p w q => ⟨.pair (producer p).val w (producer q).val,
      both (fun x y => Producer.pair x w y) (producer p).property (producer q).property⟩

private def operation {A B : Sequent.Ty Unit} (o : L.Eff A B) :
    Option {q : Leaf.Eff A B // includeOp.eff q = o} := by
  cases o with
  | inl => exact none
  | inr o => cases o with
    | inl => exact none
    | inr o => cases o with
      | revert => exact some ⟨.revert,rfl⟩
      | _ => exact none

mutual
  private def consumer : {A : Sequent.Ty Unit} → {D Γ : Ctx Unit} → (k : Consumer L A D Γ) →
      Option {z : Consumer Leaf A D Γ // z.mapSig includeOp = k}
    | _, _, _, .absurd => some ⟨.absurd,rfl⟩
    | _, _, _, .covar => some ⟨.covar,rfl⟩
    | _, _, _, .muTilde d => do
      let a ← project d
      return ⟨.muTilde a.val,congrArg Consumer.muTilde a.property⟩
    | _, _, _, .drop d => do
      let a ← project d
      return ⟨.drop a.val,congrArg Consumer.drop a.property⟩
    | _, _, _, .split m d => do
      let a ← project d
      return ⟨.split m a.val,congrArg (Consumer.split m) a.property⟩
    | _, _, _, .caseSum l e w r => do
      let x ← consumer l
      let y ← consumer r
      return ⟨.caseSum x.val e w y.val,both (fun a b => Consumer.caseSum a e w b) x.property y.property⟩

  def project : {D Γ : Ctx Unit} → (d : Command L D Γ) →
      Option {z : Command Leaf D Γ // z.mapSig includeOp = d}
    | _, _, .loop .. => none
    | _, _, .cut p w k => do
      let y ← consumer k
      return ⟨.cut (producer p).val w y.val,
        both (fun a b => Command.cut a w b) (producer p).property y.property⟩
    | _, _, .join d e w k => do
      let x ← project d
      let y ← consumer k
      return ⟨.join x.val e w y.val,both (fun a b => Command.join a e w b) x.property y.property⟩
    | _, _, .perform op p w k => do
      let y ← consumer k
      let o ← operation op
      return ⟨.perform o.val (producer p).val w y.val,by
        rw [Command.mapSig, o.property, (producer p).property, y.property]⟩
end

def extract (d : Command L [W] [W]) : Option {p : Procedure // p.body.mapSig includeOp = d} := do
  let q ← project d
  match q.val.decideAcyclic with
  | .isTrue h => return ⟨⟨q.val,h⟩,q.property⟩
  | .isFalse _ => none

end Frontend.Stele.Procedure
