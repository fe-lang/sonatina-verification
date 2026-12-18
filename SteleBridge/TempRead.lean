import SteleBridge.Keys

/-! # Transient mappings share the persistent key evaluation order -/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

theorem keySteps (cfg fr evm name pre) (keys : Keys) :
    Stele.evalTransientStorageRefSteps cfg fr evm name pre (sourceKeys keys) =
    Stele.evalStorageRefSteps cfg fr evm name pre (sourceKeys keys) := by
  cases keys with
  | nil => rw [sourceKeys,Stele.evalTransientStorageRefSteps,Stele.evalStorageRefSteps]
  | cons x xs =>
    have ih := fun p => keySteps cfg fr evm name p xs
    simp only [sourceKeys,Stele.evalTransientStorageRefSteps,Stele.evalStorageRefSteps,
      Stele.evalTransientStorageRefStep,Stele.evalStorageRefStep,ih]

variable {Γ D : Internal.Ctx}
private theorem tloadRun (w : Context) (b : P Γ) (ρ : Env V Γ)
    (d : C D (W :: Γ)) (fuel : Nat) (n : Nat) (h : prod b ρ = n)
    (lt : n < wordMod) :
    cmd (machineFor w.p) (call (.inr (.inr (.extra .tload))) b d) ρ w.st fuel =
    cmd (machineFor w.p) d (wrap256 (w.st.aux.transient n),ρ) w.st fuel := by
  rw [cmd_call,h]
  have req : machineFor w.p (⟨.inr (.inr (.extra .tload)),n⟩,w.st) =
      .inr (wrap256 (w.st.aux.transient n),w.st) := by
    cases w.p <;> simp [machineFor,machine,Static.machine,step,Static.step,wrap256_of_lt lt] <;> rfl
  simp only [Fuel.request,req,Fuel.resume]

theorem tempRead (w : Context) (entry : Frontend.Stele.StorageDecl) {xs : Keys}
    (mem : entry ∈ w.b.transient) (keys : KeySound w xs) (checked : Bool) :
    Sim w (expr w.slots (.extra (.transient entry) xs) checked)
      (source (.extra (.transient entry) xs)) := by
  intro Γ D s ρ sync k d fuel out el run
  obtain ⟨ty,layout,cfg,shape⟩ := w.extra.2.1 entry mem
  change (do
    Internal.check .uint256 entry.ty
    resolve w.slots xs entry.keys s (lit entry.slot) fun i key => do
      return call (.inr (.inr (.extra .tload))) key
        (← k (.skip i) (.word .uint256 (var .here)))) = .ok d at el
  rw [ty] at el
  rcases resolve_ok keys entry.keys entry.name [] s ρ sync (lit entry.slot) (.ofNat entry.slot)
      (by rw [prod_lit]; rfl) _ d fuel out el run with
    ⟨rev,stop⟩ | ⟨ks,Δ,i,ρ',b,_,len,steps,back,pos,kb,path⟩
  · refine .inl ⟨?_,stop⟩
    simp only [srcTemp,Stele.evalExpr?,Stele.resolveTransientStorageRef?,Stele.evalTransientStorageRef,
      keySteps,rev,Stele.EvalResult.bind,Bind.bind]
  cases kt : k (.skip i) (.word .uint256 (var .here)) <;> rw [kt] at kb <;> cases kb
  rename_i t
  let a := ks.foldl Cells.dig (.ofNat entry.slot)
  let v := wrap256 (w.st.aux.transient a.toNat)
  rw [tloadRun w _ _ _ _ a.toNat pos a.val.isLt] at path
  refine .inr ⟨W :: Δ,.skip i,.word .uint256 (var .here),t,(v,ρ'),.int v,kt,back,?_,?_,path⟩
  · obtain ⟨ref,atKey⟩ := shape ks len
    have read := Stele.solidityTransientStorageBackend_read_elem layout _ (.int Reuse.uint256Int)
      w.evm _ atKey
    simp only [srcTemp,Stele.evalExpr?,Stele.resolveTransientStorageRef?,Stele.evalTransientStorageRef,
      keySteps,steps,ref,cfg,Stele.EvalResult.ofOption,Stele.EvalResult.bind,Bind.bind,pure,
      read,Cells.fullTransient,w.extra.2.2.1]
    rfl
  · rw [Rep,prod_var]
    exact ⟨Nat.mod_lt _ (by decide),rfl⟩

end SteleBridge.Elab
