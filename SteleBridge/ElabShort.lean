import SteleBridge.ElabLeaf

/-! # Boolean negation and conditional evaluation of the right operand -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {w : Context} {f g : Eval} {e a : Stele.Expr} {Γ D Δ : Internal.Ctx}

theorem unarySim (h : Sim w f e) :
    Sim w (fun s k => asCond f s fun i b => k i (.test (!b.1) b.2)) (.unary .not e) := by
  intro Γ D s ρ sync k d fuel out ok run
  rcases asCond_ok h sync ok run with ⟨ev,rfl⟩ | ⟨Δ,i,b,t,ρ',ks,sel,ev,path⟩
  · exact .inl ⟨by rw [Stele.evalExpr?, ev]; rfl,rfl⟩
  refine .inr ⟨Δ,i,.test (!b.1) b.2,t,ρ',.bool (!(asBool b.1 (prod b.2 ρ'))),
    ks,sel,?_,?_,path⟩
  · rw [Stele.evalExpr?,ev]; rfl
  · change Stele.Value.bool _ = .bool (asBool (!b.1) _)
    have flip (inv : Bool) (x : Val V Bit) : (!asBool inv x) = asBool (!inv) x := by
      cases x <;> rfl
    rw [flip]

private abbrev flag {Γ : Internal.Ctx} (b : Bool × B Γ) : C (W :: D) Γ :=
  Internal.choose b (returnVal (lit 1)) (returnVal (lit 0))

private theorem rhsRun (r : Sim w g a) {s : Locals Γ} {ρ : Env V Γ}
    {fuel rhs out} (sync : Sync s ρ (Data.ofFrame w.fr))
    (ok : asCond (D := W :: D) g s (fun _ b => .ok (flag b)) = .ok rhs)
    (run : cmd (machineFor w.p) rhs ρ w.st fuel = some out) :
    (Stele.evalExpr? w.cfg w.fr w.evm a = .revert ∧ out = .inl (revert w.p)) ∨
    ∃ b : Bool, Stele.evalExpr? w.cfg w.fr w.evm a = .ok (.bool b) ∧
      out = .inr (.inl (if b then (1 : Nat) else (0 : Nat)),w.st) := by
  rcases asCond_ok r sync ok run with fail | ⟨Δ,i,b,t,ρ',ks,_,ev,path⟩
  · exact .inl fail
  cases ks
  rw [flag,cmd_flag] at path
  exact .inr ⟨_,ev,(Option.some.inj path).symm⟩

private theorem select (o : Bool) (b : Bool × B Γ) (rhs : C (W :: D) Γ)
    (ρ : Env V Γ) (p : Bool) :
    cmd (machineFor p) (if o then Internal.choose b (returnVal (lit 1)) rhs
       else Internal.choose b rhs (returnVal (lit 0))) ρ =
      if asBool b.1 (prod b.2 ρ) = o then Fuel.ret (.inl (if o then (1 : Nat) else (0 : Nat)))
      else cmd (machineFor p) rhs ρ := by
  cases o <;> simp only [Bool.false_eq_true, if_false, if_true, cmd_choose, test_eq,
    cmd_returnVal, prod_lit] <;> cases asBool b.1 (prod b.2 ρ) <;> rfl

theorem shortSim (o : Bool) (l : Sim w f e) (r : Sim w g a) :
    Sim w (shortCircuit o f g) (.binary (if o then .or else .and) e a) := by
  intro Γ D s ρ sync k d fuel out ok run
  unfold shortCircuit at ok
  rcases asCond_ok l sync ok run with ⟨ev,rfl⟩ | ⟨Δ,i,b,t,ρ',ks,sel,ev,path⟩
  · exact .inl ⟨by cases o <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [Stele.evalExpr?,ev] <;> rfl,rfl⟩
  dsimp only at ks
  cases kr : asCond (D := W :: D) g (shift i s) (fun _ b => .ok (flag b)) <;>
    rw [kr] at ks
  · cases ks
  rename_i rhs
  cases kt : k (.skip i) (.word .bool (var .here)) <;> rw [kt] at ks <;> cases ks
  rename_i tail
  rw [cmd_join, select] at path
  let answer := Stele.evalExpr? w.cfg w.fr w.evm (.binary (if o then .or else .and) e a)
  have next (v : Bool) (ev : answer = .ok (.bool v))
      (go : cmd (machineFor w.p) tail ((if v then (1 : Nat) else (0 : Nat)),ρ') w.st fuel = some out) :
      Outcome w k ρ answer fuel out := by
    refine .inr ⟨W :: Δ, .skip i,.word .bool (var .here),tail,(_,ρ'),_,kt,sel,ev,?_,go⟩
    exact boolRep v
  split at path
  next h =>
    rw [h] at ev
    exact next o (by unfold answer; cases o <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [Stele.evalExpr?,ev] <;> rfl)
      (by rw [cons_bind_fn] at path; exact path)
  next h =>
    have flip : asBool b.1 (prod b.2 ρ') = !o := by
      cases o <;> simp_all only [Bool.not_false, Bool.not_true, Bool.not_eq_true, Bool.not_eq_false]
    rw [flip] at ev
    simp only [Fuel.bind,cons_bind_fn] at path
    cases right : cmd (machineFor w.p) rhs ρ' w.st fuel <;> rw [right] at path
    · cases path
    rcases rhsRun r (sync.shift i sel) kr right with ⟨rhsEq,rfl⟩ | ⟨v,rhsEq,rfl⟩
    · exact .inl ⟨by cases o <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [Stele.evalExpr?,ev,rhsEq] <;> rfl,(Option.some.inj path).symm⟩
    · exact next v (by unfold answer; cases o <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [Stele.evalExpr?,ev,rhsEq] <;> rfl) path

end SteleBridge.Elab
