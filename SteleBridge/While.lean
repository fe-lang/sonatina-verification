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

theorem resumed {vs : List Param} {i : Elem (frame vs) D} {d : C D Γ}
    {t fuel} {out : Obs u D} (sync : Sync s ρ l)
    (ok : Internal.resume vs i s = .ok d)
    (run : cmd (machineFor u.p) d ρ t fuel = some out) :
    ∃ v, Packed vs l v ∧ out = .inr (ExitVal.inject i v,t) := by
  unfold Internal.resume at ok
  cases pk : pack s vs <;> rw [pk] at ok <;> cases ok
  rw [Builder.cmd_cut,Builder.cons_covar] at run
  exact ⟨_,pack_ok sync pk,(Option.some.inj run).symm⟩

theorem break_ok : Correct u (loopExit true) (S u .break) := by
  intro l e t align _ Γ D s ρ sync _ ty i ctrl k d fuel out hc run
  cases ctrl with
  | outside => cases hc
  | inside b c =>
    obtain ⟨_,pk,rfl⟩ := resumed (vs := b.vars) (i := b.label) sync hc run
    exact ⟨_,.break,.broke align (fun _ _ => rfl) pk⟩

theorem continue_ok : Correct u (loopExit false) (S u .continue) := by
  intro l e t align _ Γ D s ρ sync _ ty i ctrl k d fuel out hc run
  cases ctrl with
  | outside => cases hc
  | inside b c =>
    obtain ⟨_,pk,rfl⟩ := resumed (vs := c.vars) (i := c.label) sync hc run
    exact ⟨_,.continue,.continued align (fun _ _ => rfl) pk⟩

/-- The same open loop implements a while body or a for body with
a shared post block. Only the source iteration rules differ. -/
structure IterationRules (exit failure advance skip escape retCase revertCase denied : Prop) : Prop where
  stop : exit
  fail : failure
  step : advance
  next : skip
  leave : escape
  ret : retCase
  rev : revertCase
  deny : denied

abbrev LoopRules (u : Site) (x : Stele.Expr) (src loop : Runs) : Prop :=
  IterationRules
    (∀ {fr e}, Stele.evalExpr? u.cfg fr e x = .ok (.bool false) → loop fr e (.ok fr e))
    (∀ {fr e}, Stele.evalExpr? u.cfg fr e x = .revert → loop fr e .reverted)
    (∀ {fr e fr' e' r}, Stele.evalExpr? u.cfg fr e x = .ok (.bool true) →
      src fr e (.ok fr' e') → loop fr' e' r → loop fr e r)
    (∀ {fr e fr' e' r}, Stele.evalExpr? u.cfg fr e x = .ok (.bool true) →
      src fr e (.continue fr' e') → loop fr' e' r → loop fr e r)
    (∀ {fr e fr' e'}, Stele.evalExpr? u.cfg fr e x = .ok (.bool true) →
      src fr e (.break fr' e') → loop fr e (.ok fr' e'))
    (∀ {fr e fr' e' vs}, Stele.evalExpr? u.cfg fr e x = .ok (.bool true) →
      src fr e (.returned fr' e' vs) → loop fr e (.returned fr' e' vs))
    (∀ {fr e}, Stele.evalExpr? u.cfg fr e x = .ok (.bool true) →
      src fr e .reverted → loop fr e .reverted)
    (∀ {fr e}, Stele.evalExpr? u.cfg fr e x = .ok (.bool true) →
      src fr e .staticViolation → loop fr e .staticViolation)

private def nextStep (test : Eval) (body : Block) (vs : List Param)
    (ty : ResultKind) (i : Elem ty.shape D) : Tail (frame vs :: frame vs :: D) :=
  fun t => asCond test t fun j cond => do
    let scope := Internal.shift j t
    let next ← body.run scope (.result ty (.there (.there i))) (loopControl vs) (Internal.resume vs .here)
    let done ← Internal.resume vs (.there .here) scope
    return Internal.choose cond next done

/-- Both continuations unpack exactly the frame written by the body.
The exit and the step are fixed for all iterations. -/
private structure LoopSpec (f : Eval) (b : Block) (s : Locals Γ) (D : Internal.Ctx) where
  ty : ResultKind
  i : Elem ty.shape D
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

variable {src iter : Runs} {ctrl : Control D} {fuel : Nat} {out : Obs u D}

private theorem rounds (rules : LoopRules u x src iter) (read : Reads u f x) (body : Correct u b src)
    (frameOk : FrameSync s ρ l) (spec : LoopSpec f b s D)
     (n : Nat) {l' e t v} (state : LoopState u b.writes s l l' e t v)
    (observed : spec.Observed u ρ v t n fuel out) :
    ∃ r, iter (u.fr l') e r ∧
      Post u l b.writes spec.ty spec.i spec.k fuel ctrl r out := by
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
        exact ⟨_,rules.fail ex,.reverted⟩
      dsimp only at hc
      cases cont : b.run (Internal.shift j sc) (.result ty (.there (.there i)))
          (loopControl (locals b.writes s)) (Internal.resume (locals b.writes s) .here) <;> rw [cont] at hc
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
          (loopControl (locals b.writes s)) (Internal.resume (locals b.writes s) .here) cont run
        cases post with
        | normal next rest' sy'' _ send ret =>
          obtain ⟨v',pk,rfl⟩ := resumed sy'' send ret
          obtain ⟨r,ex',post⟩ := ih ⟨next,fun a h => (rest' a h).trans (rest a h),pk⟩
            ⟨mid,path,resume⟩
          exact ⟨r,rules.step eq ex ex',post⟩
        | continued next rest' pk =>
          obtain ⟨r,ex',post⟩ := ih ⟨next,fun a h => (rest' a h).trans (rest a h),pk⟩
            ⟨mid,path,resume⟩
          exact ⟨r,rules.next eq ex ex',post⟩
        | broke next rest' pk =>
          cases path
          have done := fun a h => (rest' a h).trans (rest a h)
          obtain ⟨_,_,_,_,exit,sy'',ns'',leaveEq⟩ := unpack_ok frameOk leave ⟨done,pk⟩ (machineFor u.p)
          refine ⟨_,rules.leave eq ex,.normal next done sy'' ns'' exit ?_⟩
          rw [← leaveEq]
          exact resume
        | returned next rep =>
          cases path
          cases resume
          exact ⟨_,rules.ret eq ex,.returned next rep⟩
        | reverted =>
          cases path
          cases resume
          exact ⟨_,rules.rev eq ex,.reverted⟩
        | forbidden p =>
          cases path
          cases resume
          exact ⟨_,rules.deny eq ex,.forbidden p⟩
      next no =>
        rw [Bool.eq_false_iff.mpr no] at eq
        obtain ⟨v',pk,rfl⟩ := resumed sy' finish run
        cases path
        obtain ⟨_,_,_,_,exit,sy'',ns'',leaveEq⟩ := unpack_ok frameOk leave ⟨rest,pk⟩ (machineFor u.p)
        refine ⟨_,rules.stop eq,.normal align rest sy'' ns'' exit ?_⟩
        rw [← leaveEq]
        exact resume

theorem iterate_ok (rules : LoopRules u x src iter)
    (read : Reads u f x) (body : Correct u b src) : Correct u (loopBlock f b) iter := by
  intro l e t align _ Γ D s ρ sync names ty i ctrl k d fuel out hc run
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
  obtain ⟨n,eq⟩ := Builder.cmd_loop (machineFor u.p) init step ρ t fuel
  rw [Builder.cmd_join] at run
  simp only [Fuel.bind,eq] at run
  cases path : Fuel.iterate (cons (machineFor u.p) step ρ) (prod init ρ) t n <;> rw [path] at run
  · cases run
  exact rounds rules read body ⟨sync,names⟩ ⟨ty,i,k,tail,step,leave,enter⟩ n
    ⟨align,fun _ _ => rfl,pack_ok sync pk⟩ ⟨_,path,run⟩

theorem loop_ok (read : Reads u f x) (body : Correct u b (Seq u xs)) :
    Correct u (loopBlock f b) (S u (.while x xs)) :=
  iterate_ok ⟨.whileFalse,.whileCondRevert,.whileTrue,.whileContinue,.whileBreak,
    .whileReturn,.whileRevert,.whileStatic⟩ read body

end SteleBridge.Elab
