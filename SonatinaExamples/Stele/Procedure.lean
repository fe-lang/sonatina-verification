import Frontend.Stele.Procedure

/-! # Sharing closed scalar procedures

A successful comparison gives an equality witness for reusing the same
linked entry. Compare existential contexts before descending, then check
each routing witness and operator, including literal operands.
-/

set_option autoImplicit false
namespace Frontend.Stele.Procedure
open Sonatina Sonatina.Sequent Sonatina.Binding

private abbrev Same {X : Type} (x y : X) := Option (PLift (x = y))

private def mapEq {X Y : Type} {x y : X} (f : X → Y) (e : Same x y) : Same (f x) (f y) :=
  e.map fun h => ⟨congrArg f h.down⟩

set_option backward.match.sparseCases false in
private def thin {Γ Θ : Ctx Unit} (t u : Thin Γ Θ) : Same t u :=
  match t,u with
  | .nil, .nil => some ⟨rfl⟩
  | .keep x, .keep y => mapEq Thin.keep (thin x y)
  | .skip x, .skip y => mapEq Thin.skip (thin x y)
  | _, _ => none

set_option backward.match.sparseCases false in
private def cover {Γ₁ Γ₂ Γ : Ctx Unit} (t u : Cover Γ₁ Γ₂ Γ) : Same t u :=
  match t,u with
  | .nil, .nil => some ⟨rfl⟩
  | .left x, .left y => mapEq Binding.Sep.left (cover x y)
  | .right x, .right y => mapEq Binding.Sep.right (cover x y)
  | .both x, .both y => mapEq Binding.Sep.both (cover x y)
  | _, _ => none

set_option backward.match.sparseCases false in
private def operation {A B : Ty Unit} (x y : WordArith () A B) : Same x y :=
  match x,y with
  | .literal i, .literal j =>
    if h : i = j then some ⟨congrArg WordArith.literal h⟩ else none
  | .zero, .zero | .one, .one | .add, .add | .mul, .mul | .sub, .sub | .div, .div
  | .mod, .mod | .lt, .lt | .gt, .gt | .eq, .eq | .iszero, .iszero | .pred, .pred => some ⟨rfl⟩
  | _, _ => none

set_option backward.match.sparseCases false in
private def sameProducer {A : Ty Unit} {Γ : Ctx Unit} (p q : Producer Leaf A Γ) : Same p q :=
  match p, q with
  | .var, .var => some ⟨rfl⟩
  | .unit, .unit => some ⟨rfl⟩
  | .inl x, .inl y => mapEq Producer.inl (sameProducer x y)
  | .inr x, .inr y => mapEq Producer.inr (sameProducer x y)
  | .pair (Γ₁ := Γ₁) (Γ₂ := Γ₂) x c y, .pair (Γ₁ := Γ₁') (Γ₂ := Γ₂') a d b => by
    by_cases h : (Γ₁,Γ₂) = (Γ₁',Γ₂')
    · cases h
      exact do
        let left ← sameProducer x a
        let sep ← cover c d
        let right ← sameProducer y b
        return ⟨by rw [left.down,sep.down,right.down]⟩
    · exact none
  | .prim (A := X) op x, .prim (A := Y) op' y => by
    by_cases h : Y = X
    · subst Y
      exact do
        let k ← operation op op'
        let eq ← sameProducer x y
        return ⟨by rw [k.down,eq.down]⟩
    · exact none
  | _, _ => none

set_option backward.match.sparseCases false in
mutual
  private def sameConsumer {A : Ty Unit} {Γ Δ : Ctx Unit} (p q : Consumer Leaf A Γ Δ) : Same p q :=
    match p,q with
    | .absurd, .absurd => some ⟨rfl⟩
    | .covar, .covar => some ⟨rfl⟩
    | .muTilde x, .muTilde y => mapEq Consumer.muTilde (sameCommand x y)
    | .drop x, .drop y => mapEq Consumer.drop (sameCommand x y)
    | .splitBoth x, .splitBoth y => mapEq Consumer.splitBoth (sameCommand x y)
    | .splitFst x, .splitFst y => mapEq Consumer.splitFst (sameCommand x y)
    | .splitSnd x, .splitSnd y => mapEq Consumer.splitSnd (sameCommand x y)
    | .loop x, .loop y => mapEq Consumer.loop (sameConsumer x y)
    | .caseSum (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂) x c e y,
      .caseSum (Γ₁ := Γ₁') (Γ₂ := Γ₂') (Δ₁ := Δ₁') (Δ₂ := Δ₂') a d f b => by
      by_cases h : (Γ₁,Γ₂,Δ₁,Δ₂) = (Γ₁',Γ₂',Δ₁',Δ₂')
      · cases h
        exact do
          let left ← sameConsumer x a
          let input ← cover c d
          let exit ← cover e f
          let right ← sameConsumer y b
          return ⟨by rw [left.down,input.down,exit.down,right.down]⟩
      · exact none
    | _, _ => none

  private def sameCommand {Γ Δ : Ctx Unit} (p q : Command Leaf Γ Δ) : Same p q :=
    match p,q with
    | .cut (A := A) (Γ₁ := Γ₁) (Γ₂ := Γ₂) x c y, .cut (A := B) (Γ₁ := Γ₁') (Γ₂ := Γ₂') a d b => by
      by_cases h : (A,Γ₁,Γ₂) = (B,Γ₁',Γ₂')
      · cases h
        exact do
          let left ← sameProducer x a
          let input ← cover c d
          let right ← sameConsumer y b
          return ⟨by rw [left.down,input.down,right.down]⟩
      · exact none
    | .join (A := A) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂) x c e y,
      .join (A := B) (Γ₁ := Γ₁') (Γ₂ := Γ₂') (Δ₁ := Δ₁') (Δ₂ := Δ₂') a d f b => by
      by_cases h : (A,Γ₁,Γ₂,Δ₁,Δ₂) = (B,Γ₁',Γ₂',Δ₁',Δ₂')
      · cases h
        exact do
          let left ← sameCommand x a
          let input ← cover c d
          let exit ← cover e f
          let right ← sameConsumer y b
          return ⟨by rw [left.down,input.down,exit.down,right.down]⟩
      · exact none
    | .perform (Γ₁ := Γ₁) (Γ₂ := Γ₂) .revert x c y,
      .perform (Γ₁ := Γ₁') (Γ₂ := Γ₂') .revert a d b => by
      by_cases h : (Γ₁,Γ₂) = (Γ₁',Γ₂')
      · cases h
        exact do
          let left ← sameProducer x a
          let input ← cover c d
          let right ← sameConsumer y b
          return ⟨by rw [left.down,input.down,right.down]⟩
      · exact none
    | _, _ => none
end

/-- The support thinnings are part of the calling convention. The proofs
of acyclicity agree by proof irrelevance once the syntax matches. -/
def same (p q : Procedure) : Option (PLift (p = q)) := by
  rcases p with ⟨⟨Γ₁,a,Δ₁,b,x⟩,hx⟩
  rcases q with ⟨⟨Γ₁',c,Δ₁',d,y⟩,hy⟩
  by_cases h : (Γ₁,Δ₁) = (Γ₁',Δ₁')
  · cases h
    exact do
      let input ← thin a c
      let exit ← thin b d
      let body ← sameCommand x y
      return ⟨by cases input.down; cases exit.down; cases body.down; rfl⟩
  · exact none

end Frontend.Stele.Procedure
