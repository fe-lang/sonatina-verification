import SteleBridge.Block
import SteleBridge.Pack

/-! # Finite observations of open loops

The argument decreases on the fuel observation. No bound on the source
counter or user-supplied loop invariant is necessary. -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Sonatina.Frontend (TCmd TCons)
open Builder (cmd cons prod)

variable {u : Site} {b : Block} {f : Eval} {x : Stele.Expr} {xs : List Stele.Stmt}
  {D Γ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {l : Data}

private theorem resumed {vs : List Param} {i : Elem (frame vs) D} {d : C D Γ}
    {t fuel} {out : Obs u D} (sync : Sync s ρ l)
    (ok : Internal.resume vs i s = .ok d)
    (run : cmd (machineFor u.p) d ρ t fuel = some out) :
    ∃ v, Packed vs l v ∧ out = .inr (ExitVal.inject i v,t) := by
  unfold Internal.resume at ok
  cases pk : pack s vs <;> rw [pk] at ok <;> cases ok
  rw [Builder.cmd_cut,Builder.cons_covar] at run
  exact ⟨_,pack_ok sync pk,(Option.some.inj run).symm⟩

private def nextStep (test : Eval) (body : Block) (vs : List Param)
    (ty : Option RTy) (i : Elem Pair D) : Tail (frame vs :: frame vs :: D) :=
  fun t => asCond test t fun j cond => do
    let scope := Internal.shift j t
    let next ← body.run scope (.envelope ty (.there (.there i))) (Internal.resume vs .here)
    let done ← Internal.resume vs (.there .here) scope
    return Internal.choose cond next done

/-- Both continuations unpack exactly the frame written by the body.
The exit and the step are fixed for all iterations. -/
private structure LoopSpec (f : Eval) (b : Block) (s : Locals Γ) (D : Internal.Ctx) where
  ty : Option RTy
  i : Elem Pair D
  k : Tail D
  tail : TCons L (frame (locals b.writes s)) D Γ
  step : TCons L (frame (locals b.writes s)) (frame (locals b.writes s) :: frame (locals b.writes s) :: D) Γ
  leave : unpack k (locals b.writes s) s = .ok tail
  enter : unpack (nextStep f b (locals b.writes s) ty i) (locals b.writes s) s = .ok step

/-- The current packed values and unchanged outer frame jointly
represent the source locals at an iteration boundary. -/
private def LoopState (u : Site) (writes : List String) (s : Locals Γ) (l l' : Data)
    (e : EVM.State) (t : State) (v : Val V (frame (locals writes s))) : Prop :=
  Aligned u l' e t ∧ FrameUpdate s writes l l' v

/-- The loop consumes a decreasing budget while the tail always uses
the original observation budget. -/
private def LoopSpec.Observed (spec : LoopSpec f b s D) (u : Site) (ρ : Env V Γ)
    (v : Val V (frame (locals b.writes s))) (t : State) (n fuel : Nat) (out : Obs u D) : Prop :=
  ∃ mid, Fuel.iterate (cons (machineFor u.p) spec.step ρ) v t n = some mid ∧
    Fuel.resume (Sum.elim (cons (machineFor u.p) spec.tail ρ) Fuel.ret) mid fuel = some out

private theorem rounds (read : Reads u f x) (body : Correct u b (Seq u xs))
    (frameOk : FrameSync s ρ l) (spec : LoopSpec f b s D)
    {fuel out} (n : Nat) {l' e t v} (state : LoopState u b.writes s l l' e t v)
    (observed : spec.Observed u ρ v t n fuel out) :
    ∃ r, Stele.ExecStmt u.cfg (u.fr l') e (.while x xs) r ∧
      Post u l b.writes spec.ty spec.i spec.k fuel r out := by
  obtain ⟨ty,i,k,tail,step,leave,enter⟩ := spec
  induction n generalizing l' e t v with
  | zero => obtain ⟨_,path,_⟩ := observed; cases path
  | succ n ih =>
    obtain ⟨mid,path,resume⟩ := observed
    obtain ⟨align,update⟩ := state
    obtain ⟨Δ,sc,η,d,ok,sy,ns,stepEq⟩ := unpack_ok frameOk enter update (machineFor u.p)
    have rest := update.1
    rw [Fuel.iterate, stepEq] at path
    cases one : cmd (machineFor u.p) d η t n with
    | none => rw [one] at path; cases path
    | some r =>
      rw [one] at path
      unfold nextStep at ok
      rcases asCond_ok (read align True.intro) sy ok one with
        ⟨ex,rfl⟩ | ⟨Ω,j,g,d',η',hc,sel,eq,run⟩
      · cases path
        cases resume
        exact ⟨_,.whileCondRevert ex,.reverted⟩
      dsimp only at hc
      cases cont : b.run (Internal.shift j sc) (.envelope ty (.there (.there i)))
          (Internal.resume (locals b.writes s) .here) <;> rw [cont] at hc
      · cases hc
      cases finish : Internal.resume (locals b.writes s)
          (D := frame (locals b.writes s) :: frame (locals b.writes s) :: D)
          (.there .here) (Internal.shift j sc) <;> rw [finish] at hc <;> cases hc
      rw [Builder.cmd_choose, test_eq] at run
      have sy' := sy.shift j sel
      split at run
      next yes =>
        rw [yes] at eq
        obtain ⟨_,ex,post⟩ := body align True.intro sy' (ns.shift j) ty (.there (.there i))
          (Internal.resume (locals b.writes s) .here) cont run
        cases post with
        | normal next rest' sy'' _ send ret =>
          obtain ⟨v',pk,rfl⟩ := resumed sy'' send ret
          obtain ⟨r,ex',post⟩ := ih ⟨next,fun a h => (rest' a h).trans (rest a h),pk⟩
            ⟨mid,path,resume⟩
          exact ⟨r,.whileTrue eq ex ex',post⟩
        | returned next rep =>
          cases path
          cases resume
          exact ⟨_,.whileReturn eq ex,.returned next rep⟩
        | reverted =>
          cases path
          cases resume
          exact ⟨_,.whileRevert eq ex,.reverted⟩
        | forbidden p =>
          cases path
          cases resume
          exact ⟨_,.whileStatic eq ex,.forbidden p⟩
      next no =>
        rw [Bool.eq_false_iff.mpr no] at eq
        obtain ⟨v',pk,rfl⟩ := resumed sy' finish run
        cases path
        obtain ⟨_,_,_,_,exit,sy'',ns'',leaveEq⟩ := unpack_ok frameOk leave ⟨rest,pk⟩ (machineFor u.p)
        refine ⟨_,.whileFalse eq,.normal align rest sy'' ns'' exit ?_⟩
        rw [← leaveEq]
        exact resume

theorem loop_ok (read : Reads u f x) (body : Correct u b (Seq u xs)) :
    Correct u (loopBlock f b) (S u (.while x xs)) := by
  intro l e t align _ Γ D s ρ sync names ty i k d fuel out hc run
  change (do
    let init ← pack s (locals b.writes s)
    let tail ← unpack k (locals b.writes s) s
    let step ← unpack (nextStep f b (locals b.writes s) ty i) (locals b.writes s) s
    return Sonatina.Frontend.join (Sonatina.Frontend.loop init step) tail) = Except.ok d at hc
  cases pk : pack s (locals b.writes s) <;> rw [pk] at hc
  · cases hc
  cases leave : unpack k (locals b.writes s) s <;> rw [leave] at hc
  · cases hc
  cases enter : unpack (nextStep f b (locals b.writes s) ty i) (locals b.writes s) s <;>
    rw [enter] at hc <;> cases hc
  rename_i init tail step
  rw [Builder.cmd_join,Builder.cmd_loop] at run
  simp only [Fuel.bind,Fuel.iter] at run
  cases path : Fuel.iterate (cons (machineFor u.p) step ρ) (prod init ρ) t fuel <;> rw [path] at run
  · cases run
  exact rounds read body ⟨sync,names⟩ ⟨ty,i,k,tail,step,leave,enter⟩ fuel
    ⟨align,fun _ _ => rfl,pack_ok sync pk⟩ ⟨_,path,run⟩

end SteleBridge.Elab
