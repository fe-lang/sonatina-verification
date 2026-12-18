import SteleBridge.Elab
import SteleBridge.Shape

/-! # Continuation semantics for scalar expressions -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {Γ Δ Γ₁ : Internal.Ctx}

theorem mappingSlot_ok {slots : Slots} {name : String} {v : StorageDecl}
    (h : mappingSlot slots name = .ok v) : slot slots name = .ok v := by
  unfold mappingSlot at h
  cases eq : slot slots name <;> rw [eq] at h
  · cases h
  next a =>
    cases ka : a.keys <;> simp only [Bind.bind, Except.bind, ka] at h <;> cases h
    rfl

theorem scalarSlot_ok {slots : Slots} {name : String} {v : StorageDecl}
    (h : scalarSlot slots name = .ok v) : slot slots name = .ok v ∧ v.keys = [] := by
  unfold scalarSlot at h
  cases eq : slot slots name <;> rw [eq] at h
  · cases h
  next a =>
    cases ka : a.keys with
    | nil =>
      simp only [Bind.bind, Except.bind, ka] at h
      cases h; exact ⟨rfl,ka⟩
    | cons =>
      simp only [Bind.bind, Except.bind, ka] at h
      cases h

def Outcome (w : Context) (k : Next Γ Δ) (ρ : Env V Γ) (r : Stele.EvalResult Stele.Value)
    (fuel : Nat) (out : Relational.Out State (Stop w.p) (ExitVal V Δ)) : Prop :=
  (r = .revert ∧ out = .inl (revert w.p)) ∨
  ∃ (Γ₁ : Internal.Ctx) (i : Thin Γ Γ₁) (v : Value Γ₁) (t : C Γ₁ Δ) (ρ' : Env V Γ₁) (x : Stele.Value), k i v = .ok t ∧ i.select ρ' = ρ ∧
    r = .ok x ∧ Rep v ρ' x ∧ cmd (machineFor w.p) t ρ' w.st fuel = some out

def Sim (w : Context) (f : Eval) (e : Stele.Expr) : Prop :=
  ∀ {Γ Δ} (s : Locals Γ) (ρ : Env V Γ), Sync s ρ (Data.ofFrame w.fr) →
    ∀ (k : Next Γ Δ) d fuel out, f s k = .ok d →
    cmd (machineFor w.p) d ρ w.st fuel = some out →
    Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm e) fuel out

variable {w : Context} {s : Locals Γ} {ρ : Env V Γ} {v : Value Γ} {x : Stele.Value}
    {fuel : Nat} {d : C Γ Δ} {out : Relational.Out State (Stop w.p) (ExitVal V Δ)}

theorem test_eq (b : Bool × B Γ) (ρ : Env V Γ) :
    test b ρ = asBool b.1 (prod b.2 ρ) := by
  unfold test; cases prod b.2 ρ <;> rfl

theorem fail_run (p : Bool) (s : State) (ρ : Env V Γ) (fuel : Nat) :
    cmd (machineFor p) (Δ := Δ) fail ρ s fuel = some (.inl (revert p)) := by
  rw [fail, cmd_perform]
  cases p <;> rfl

theorem boolRep (b : Bool) : Represents .bool (if b then 1 else 0) (.bool b) := by
  cases b <;> exact ⟨by decide,rfl⟩

theorem cmd_flag (b : Bool × B Γ) (ρ : Env V Γ) (p : Bool) :
    cmd (Δ := W :: Δ) (machineFor p)
        (Internal.choose b (returnVal (lit 1)) (returnVal (lit 0))) ρ =
      Fuel.ret (.inl (if asBool b.1 (prod b.2 ρ) then (1 : Nat) else (0 : Nat))) := by
  rw [cmd_choose, test_eq]
  split <;> rw [cmd_returnVal,prod_lit] <;> rfl

theorem asWord_ok
    {k : ∀ {Γ₁ : Internal.Ctx}, Thin Γ Γ₁ → Frontend.Stele.Ty → P Γ₁ → Checked (C Γ₁ Δ)}
    (rep : Rep v ρ x) (h : asWord v k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    ∃ (Γ₁ : Internal.Ctx) (i : Thin Γ Γ₁) (t : Frontend.Stele.Ty) (p : P Γ₁) (t' : C Γ₁ Δ) (ρ' : Env V Γ₁),
      k i t p = .ok t' ∧ i.select ρ' = ρ ∧ Represents t (prod p ρ') x ∧
      cmd (machineFor w.p) t' ρ' w.st fuel = some out := by
  cases v with
  | word t a => exact ⟨Γ, .id _,t,a,d,ρ,h,Thin.selectId _,rep,run⟩
  | test inv b =>
    rw [Rep] at rep
    subst x
    rw [asWord] at h
    cases ks : k (.skip (.id _)) .bool (var .here) <;> rw [ks] at h <;> cases h
    rename_i body
    rw [cmd_join,cmd_flag] at run
    let f := asBool inv (prod b ρ)
    change (cons (machineFor w.p) (Sonatina.Frontend.bind body) ρ (if f then (1 : Nat) else (0 : Nat))).run w.st fuel = _ at run
    rw [cons_bind] at run
    refine ⟨_,.skip (.id _),.bool,var .here,body,(if f then (1 : Nat) else (0 : Nat),ρ),
      ks, Thin.selectId ρ,?_,run⟩
    rw [prod_var]
    exact boolRep f

theorem guard_ok {b : Bool × B Γ} (rep : Rep v ρ x)
    (h : v.guard = .ok b) : x = .bool (asBool b.1 (prod b.2 ρ)) := by
  cases v with
  | test inv a => cases h; exact rep
  | word t a =>
    cases t <;> cases h
    rw [Rep,Represents,Decode.unpack] at rep
    obtain ⟨lt,h⟩ := rep
    split at h
    next bound =>
      cases h
      rw [prod_prim]
      change Stele.Value.bool (@BEq.beq Nat _ (prod a ρ) 1) = .bool (asBool true
        (if wrap256 (prod a ρ) = 0 then .inr ⟨⟩ else .inl ⟨⟩))
      rw [wrap256_of_lt lt]
      have ha : @Eq Nat (prod a ρ) 0 ∨ @Eq Nat (prod a ρ) 1 := by omega
      rcases ha with ha | ha <;> rw [ha] <;> rfl
    next => cases h

theorem asCond_ok {f : Eval} {e : Stele.Expr}
    {k : ∀ {Γ₁ : Internal.Ctx}, Thin Γ Γ₁ → Bool × B Γ₁ → Checked (C Γ₁ Δ)}
    (sim : Sim w f e) (sync : Sync s ρ (Data.ofFrame w.fr)) (h : asCond f s k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    (Stele.evalExpr? w.cfg w.fr w.evm e = .revert ∧ out = .inl (revert w.p)) ∨
    ∃ (Γ₁ : Internal.Ctx) (i : Thin Γ Γ₁) (b : Bool × B Γ₁) (t : C Γ₁ Δ) (ρ' : Env V Γ₁), k i b = .ok t ∧ i.select ρ' = ρ ∧
      Stele.evalExpr? w.cfg w.fr w.evm e = .ok (.bool (asBool b.1 (prod b.2 ρ'))) ∧
      cmd (machineFor w.p) t ρ' w.st fuel = some out := by
  rcases sim s ρ sync (fun i x => do k i (← x.guard)) d fuel out h run with
    fail | ⟨Γ₁,i,v,t,ρ',x,ok,sel,eq,rep,path⟩
  · exact .inl fail
  dsimp only at ok
  cases hb : v.guard <;> rw [hb] at ok
  · cases ok
  · exact .inr ⟨_,i,_,t,ρ',ok,sel,eq.trans (congrArg _ (guard_ok rep hb)),path⟩

end SteleBridge.Elab
