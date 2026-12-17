import SteleBridge.ElabBinary

/-! # Fused, checked affine scalar expression -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

private theorem value {Γ : Internal.Ctx} (p : P Γ) (ρ : Env V Γ) (a b : Nat)
    (lt : Nat.lt (prod p ρ) wordMod) :
    prod (prim .add (pair (prim .mul (pair p (lit a))) (lit b))) ρ =
      wrap256 (wrap256 (Nat.mul (prod p ρ) a) + b) := by
  rw [prod_add,prod_mul,prod_lit,prod_lit]
  unfold wrap256
  have h := Nat.mul_mod (prod p ρ) a wordMod
  rw [Nat.mod_eq_of_lt lt] at h
  rw [← h]
  rw [Nat.add_mod _ b wordMod]
  rw [Nat.mod_mod]
  rfl

theorem affineSim {w : Context} {f : Eval} {e : Stele.Expr} (sim : Sim w f e) (a b : Nat) :
    Sim w (affine f a b) (.inRange Arithmetic.uint256 (.binary .add (.binary .mul e (.intLit a)) (.intLit b))) := by
  intro Γ D s ρ sync k d fuel out ok run
  unfold affine at ok
  rcases sim s ρ sync _ d fuel out ok run with
    ⟨ev,bad⟩ | ⟨Δ,i,v,t,ρ',x,ks,sel,ev,rep,path⟩
  · refine .inl ⟨?_,bad⟩
    rw [Stele.evalExpr?.eq_26, Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),
      Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),ev]
    rfl
  obtain ⟨Θ,j,ty,p,t',ρ'',tail,sel',rep',body⟩ := asWord_ok rep ks path
  cases ty <;> try cases tail
  rw [rep'.nat] at ev
  rw [Arithmetic.checkedAffine a b rep'.1 ev]
  let q := prim (L := L) .add (pair (prim .mul (pair p (lit a))) (lit b))
  let limit := (wordMod - 1 - b) / a + 1
  simp only [Bind.bind,Except.bind,check,↓reduceIte] at tail
  cases kt : k (i.comp j) (.word .uint256 q) <;> unfold q at kt <;> rw [kt] at tail <;> cases tail
  rename_i done
  have finish (path : cmd (machineFor w.p) done ρ'' w.st fuel = some out) :
      Outcome w k ρ (.ok (.int (wrap256 (wrap256 (Nat.mul (prod p ρ'') a) + b)))) fuel out := by
    refine .inr ⟨_,i.comp j,.word .uint256 q,done,ρ'',_,kt,?_,rfl,?_,path⟩
    · rw [Thin.selectComp,sel',sel]
    · rw [Rep,show prod q ρ'' = _ from value p ρ'' a b rep'.1]
      exact ⟨Nat.mod_lt _ (by decide),rfl⟩
  by_cases large : b ≥ wordMod
  · rw [if_pos large] at body ⊢
    exact Outcome.failed body
  rw [if_neg large] at body ⊢
  split at body
  next cheap =>
    have cheap' : a = 0 ∨ limit = wordMod := by simpa [limit] using cheap
    rw [if_pos (cheap'.imp_right Or.inl)]
    exact finish body
  next full =>
    have full' : ¬(a = 0 ∨ limit = wordMod) := by simpa [limit] using full
    rw [enforce,branch_iff (prod_lt _ _ _),prod_lit,wrap256_idempotent,
      wrap256_of_lt rep'.1] at body
    split at body
    next pass =>
      rw [if_pos (.inr (.inr pass))]
      exact finish body
    next deny =>
      rw [if_neg (fun x => x.elim (fun h => full' (.inl h))
        (fun h => h.elim (fun t => full' (.inr t)) deny))]
      exact Outcome.failed body

end SteleBridge.Elab
