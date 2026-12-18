import SteleBridge.ElabLeaf

/-! # Left-to-right Solidity mapping access
A successful key step consumes exactly one ABI word and one index.
The continuation sees the original environment through the composed thinning. -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {w : Context} {Γ D : Internal.Ctx}

def KeySound (w : Context) : Keys → Prop
  | .nil => True
  | .cons x xs => Sim w (expr w.slots x false) (source x) ∧ KeySound w xs

private theorem keyWord {t n v} (rep : Represents t n v) :
    ∃ k, Stele.valueToKey? v = some k ∧ (Stele.keyValueToWord k).toNat = n := by
  obtain ⟨lt,h⟩ := rep
  cases t with
  | uint256 =>
    cases h
    refine ⟨.int n,rfl,?_⟩
    rw [Stele.keyValueToWord,EVM.wordOfInt,if_neg (by omega)]
    exact Ethereum.UInt256.toNat_ofNat_of_lt lt
  | bool =>
    rw [Decode.unpack] at h
    split at h
    next bound =>
      cases h
      have casesN : n = 0 ∨ n = 1 := by omega
      rcases casesN with rfl | rfl
      · exact ⟨.bool false,rfl,rfl⟩
      · exact ⟨.bool true,rfl,rfl⟩
    next => cases h
  | address =>
    rw [Decode.unpack] at h
    split at h
    next bound =>
      cases h
      exact ⟨.address (.ofNat n),rfl,Nat.mod_eq_of_lt bound⟩
    next => cases h

private theorem hashRun (w : Context) (a b : P Γ) (ρ : Env V Γ)
    (d : C D (W :: Γ)) (fuel : Nat) :
    cmd (machineFor w.p) (call (.inr (.inr .hash)) (pair a b) d) ρ w.st fuel =
    cmd (machineFor w.p) d (w.st.hash (prod a ρ) (prod b ρ),ρ) w.st fuel := by
  rw [cmd_call,prod_pair]
  cases w.p <;> rfl

set_option backward.match.sparseCases false in
theorem resolve_ok {Γ : Internal.Ctx} {xs : Keys} (hs : KeySound w xs) (ts : List Frontend.Stele.Ty)
    (n : String) (pre : List Stele.EvaledStorageRefStep)
    (s : Locals Γ) (ρ : Env V Γ) (sync : Sync s ρ (Data.ofFrame w.fr))
    (a : P Γ) (slot : Ethereum.UInt256) (atSlot : prod a ρ = slot.toNat)
    (k : KeyCont Γ D) (d : C D Γ) fuel out
    (el : resolve w.slots xs ts s a k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    (Stele.evalStorageRefSteps w.cfg w.fr w.evm n pre (sourceKeys xs) = .revert ∧
      out = .inl (revert w.p)) ∨
    ∃ (ks : List Stele.KeyValue) (Δ : Internal.Ctx) (i : Thin Γ Δ)
      (ρ' : Env V Δ) (b : P Δ) (d' : C D Δ),
      ks.length = ts.length ∧
      Stele.evalStorageRefSteps w.cfg w.fr w.evm n pre (sourceKeys xs) =
        .ok (ks.map Stele.EvaledStorageRefStep.mindex) ∧
      i.select ρ' = ρ ∧ prod b ρ' = (ks.foldl Cells.dig slot).toNat ∧
      k i b = .ok d' ∧ cmd (machineFor w.p) d' ρ' w.st fuel = some out := by
  cases xs with
  | nil =>
    cases ts with
    | nil =>
      refine .inr ⟨[],_,.id _,ρ,a,d,rfl,?_,Thin.selectId _,atSlot,el,run⟩
      rw [sourceKeys,Stele.evalStorageRefSteps]; rfl
    | cons => cases el
  | cons x xs =>
    cases ts with
    | nil => cases el
    | cons t ts =>
      obtain ⟨hx,rest⟩ := hs
      change expr w.slots x false s (fun i v => asWord v fun j u b => do
        Internal.check t u
        let ij := i.comp j
        return call (.inr (.inr .hash)) (pair b (rename ij a))
          (← resolve w.slots xs ts (shift (.skip ij) s) (var .here)
            fun m => k ((Thin.skip ij).comp m))) = .ok d at el
      rcases hx s ρ sync _ _ _ _ el run with ⟨rev,stop⟩ | ⟨Δ,i,v,_,σ,X,ev,sel,e,rep,path⟩
      · refine .inl ⟨?_,stop⟩
        simp only [sourceKeys,Stele.evalStorageRefSteps,Stele.evalStorageRefStep,rev,Bind.bind,Stele.EvalResult.bind]
      obtain ⟨Θ,j,u,p,_,τ,h,sel',r,go⟩ := asWord_ok (w := w) rep ev path
      dsimp only at h
      cases ok : Internal.check t u <;> rw [ok] at h
      · cases h
      next =>
        let ij := i.comp j
        let next : KeyCont (W :: Θ) D := fun m => k ((Thin.skip ij).comp m)
        cases follow : resolve w.slots xs ts (shift (.skip ij) s) (var .here) next with
        | error _ =>
          simp only [ij,next] at follow
          simp only [follow,Bind.bind,Except.bind] at h
          cases h
        | ok body =>
          have eq := follow
          simp only [ij,next] at eq
          simp only [eq,Bind.bind,Except.bind,pure,Except.pure] at h
          cases h
          obtain ⟨key,keyOk,word⟩ := keyWord r
          have recover : ij.select τ = ρ := by rw [show ij = i.comp j from rfl,Thin.selectComp,sel',sel]
          rw [hashRun,prod_rename,recover,atSlot,← word,w.hash] at go
          let σ' : Env V (W :: Θ) := ((Cells.dig slot key).toNat,τ)
          have hsel : (Thin.skip ij).select σ' = ρ := recover
          rcases resolve_ok rest ts n (pre ++ [.mindex key]) _ σ' (sync.shift _ hsel)
            (var .here) (Cells.dig slot key) (by rw [prod_var]; rfl)
            next body fuel out follow go with ⟨failure,stop⟩ | ⟨ks,_,m,ρ',b,d',len,steps,back,pos,tail,done⟩
          · refine .inl ⟨?_,stop⟩
            simp only [sourceKeys,Stele.evalStorageRefSteps,Stele.evalStorageRefStep,e,keyOk,
              Stele.EvalResult.ofOption,Bind.bind,Stele.EvalResult.bind,pure,failure]
          · refine .inr ⟨key::ks,_,(Thin.skip ij).comp m,ρ',b,d',by simp [len],?_,
              by rw [Thin.selectComp,back,hsel],by rw [List.foldl_cons]; exact pos,tail,done⟩
            simp only [sourceKeys,Stele.evalStorageRefSteps,Stele.evalStorageRefStep,e,keyOk,
              Stele.EvalResult.ofOption,Bind.bind,Stele.EvalResult.bind,pure,steps,List.map_cons]

private theorem loadRun (w : Context) (b : P Γ) (ρ : Env V Γ)
    (d : C D (W :: Γ)) (fuel : Nat) (n : Nat) (h : prod b ρ = n)
    (lt : n < wordMod) :
    cmd (machineFor w.p) (call (.inr (.inl .load)) b d) ρ w.st fuel =
    cmd (machineFor w.p) d (wrap256 (w.st.store n),ρ) w.st fuel := by
  rw [cmd_call,h]
  have req : machineFor w.p (⟨.inr (.inl .load),n⟩,w.st) =
      .inr (wrap256 (w.st.store n),w.st) := by
    cases w.p <;> simp [machineFor,machine,Static.machine,step,Static.step,wrap256_of_lt lt] <;> rfl
  simp only [Fuel.request,req,Fuel.resume]

theorem mapRead (w : Context) (n : String) {xs : Keys} (keys : KeySound w xs) (checked : Bool) :
    Sim w (expr w.slots (.mapped n xs) checked) (source (.mapped n xs)) := by
  intro Γ D s ρ sync k d fuel out el run
  change (mappingSlot w.slots n >>= fun v => resolve w.slots xs v.keys s (lit v.slot) fun i a => do
    return call (.inr (.inl .load)) a (← k (.skip i) (.word .uint256 (var .here)))) = .ok d at el
  cases h : mappingSlot w.slots n <;> rw [h] at el
  · cases el
  next entry =>
    dsimp only [Bind.bind,Except.bind] at el
    rcases resolve_ok keys entry.keys n [] s ρ sync (lit entry.slot) (.ofNat entry.slot)
      (by rw [prod_lit]; rfl) _ d fuel out el run with
      ⟨rev,stop⟩ | ⟨ks,Δ,i,ρ',b,_,len,steps,back,pos,kb,path⟩
    · exact .inl ⟨w.storageRead.2.2.2 rev,stop⟩
    cases kt : k (.skip i) (.word .uint256 (var .here)) <;> rw [kt] at kb <;> cases kb
    rename_i t
    let a := ks.foldl Cells.dig (.ofNat entry.slot)
    let v := wrap256 (w.st.store a.toNat)
    rw [loadRun w _ _ _ _ a.toNat pos a.val.isLt] at path
    refine .inr ⟨W :: Δ,.skip i,.word .uint256 (var .here),t,(v,ρ'),.int v,kt,
      back,w.storageRead.2.2.1 (mappingSlot_ok h) len steps,?_,path⟩
    rw [Rep,prod_var]
    exact ⟨Nat.mod_lt _ (by decide),rfl⟩

end SteleBridge.Elab
