import SteleBridge.ElabLeaf

/-! # Left-to-right Solidity mapping access
A successful key step consumes exactly one ABI word and one index.
The continuation sees the original environment through the composed thinning. -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {w : Context} {Γ Δ : Internal.Ctx}

def KeySound (w : Context) : Keys → Prop
  | .nil => True
  | .cons x xs => Sim w (expr w.tables x false) (source x) ∧ KeySound w xs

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
    (d : C (W :: Γ) Δ) (fuel : Nat) :
    cmd (machineFor w.p) (call (.inr (.inr .hash)) (pair a b) d) ρ w.st fuel =
    cmd (machineFor w.p) d (w.st.hash (prod a ρ) (prod b ρ),ρ) w.st fuel := by
  rw [cmd_call,prod_pair]
  cases w.p <;> rfl

/-- A mapping cursor tracks the already evaluated prefix, the suffix
types still to consume, and the slot shared with the compiled producer. -/
structure KeyCursor (Γ : Internal.Ctx) where
  locals : Locals Γ
  env : Env V Γ
  name : String
  steps : List Stele.EvaledStorageRefStep
  types : List Frontend.Stele.Ty
  addr : P Γ
  slot : Ethereum.UInt256

def KeyCursor.Valid (cursor : KeyCursor Γ) (w : Context) : Prop :=
  Sync cursor.locals cursor.env (Data.ofFrame w.fr) ∧ prod cursor.addr cursor.env = cursor.slot.toNat

set_option backward.match.sparseCases false in
theorem resolve_ok {Γ : Internal.Ctx} {xs : Keys} (hs : KeySound w xs) (cursor : KeyCursor Γ)
    (valid : cursor.Valid w)
    {k : KeyCont Γ Δ} {d fuel out}
    (el : resolve w.tables xs cursor.types cursor.locals cursor.addr k = .ok d)
    (run : cmd (machineFor w.p) d cursor.env w.st fuel = some out) :
    (Stele.evalStorageRefSteps w.cfg w.fr w.evm cursor.name cursor.steps (sourceKeys xs) = .revert ∧
      out = .inl (revert w.p)) ∨
    ∃ (ks : List Stele.KeyValue) (Γ₁ : Internal.Ctx) (i : Thin Γ Γ₁)
      (ρ' : Env V Γ₁) (b : P Γ₁) (d' : C Γ₁ Δ),
      ks.length = cursor.types.length ∧
      Stele.evalStorageRefSteps w.cfg w.fr w.evm cursor.name cursor.steps (sourceKeys xs) =
        .ok (ks.map Stele.EvaledStorageRefStep.mindex) ∧
      i.select ρ' = cursor.env ∧ prod b ρ' = (ks.foldl Cells.dig cursor.slot).toNat ∧
      k i b = .ok d' ∧ cmd (machineFor w.p) d' ρ' w.st fuel = some out := by
  obtain ⟨s,ρ,n,pre,ts,a,slot⟩ := cursor
  dsimp only [KeyCursor.Valid] at valid el run ⊢
  obtain ⟨sync,atSlot⟩ := valid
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
      change expr w.tables x false s (fun i v => asWord v fun j u b => do
        Internal.check t u
        let ij := i.comp j
        return call (.inr (.inr .hash)) (pair b (rename ij a))
          (← resolve w.tables xs ts (shift (.skip ij) s) (var .here)
            fun m => k ((Thin.skip ij).comp m))) = .ok d at el
      rcases hx s ρ sync _ _ _ _ el run with ⟨rev,stop⟩ | ⟨Γ₁,i,v,_,σ,X,ev,sel,e,rep,path⟩
      · refine .inl ⟨?_,stop⟩
        simp only [sourceKeys,Stele.evalStorageRefSteps,Stele.evalStorageRefStep,rev,Bind.bind,Stele.EvalResult.bind]
      obtain ⟨Θ,j,u,p,_,τ,h,sel',r,go⟩ := asWord_ok (w := w) rep ev path
      dsimp only at h
      cases ok : Internal.check t u <;> rw [ok] at h
      · cases h
      next =>
        let ij := i.comp j
        let next : KeyCont (W :: Θ) Δ := fun m => k ((Thin.skip ij).comp m)
        cases follow : resolve w.tables xs ts (shift (.skip ij) s) (var .here) next with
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
          have pos : prod (var (L := L) (A := W) .here) σ' = (Cells.dig slot key).toNat := by
            rw [prod_var]; rfl
          have result := resolve_ok (k := next) rest
            ⟨_,σ',n,pre ++ [.mindex key],ts,var .here,Cells.dig slot key⟩
            ⟨sync.shift _ hsel,pos⟩ follow go
          dsimp only at result
          rcases result with ⟨failure,stop⟩ | ⟨ks,_,m,ρ',b,d',len,steps,back,pos,tail,done⟩
          · refine .inl ⟨?_,stop⟩
            simp only [sourceKeys,Stele.evalStorageRefSteps,Stele.evalStorageRefStep,e,keyOk,
              Stele.EvalResult.ofOption,Bind.bind,Stele.EvalResult.bind,pure,failure]
          · refine .inr ⟨key::ks,_,(Thin.skip ij).comp m,ρ',b,d',by simp [len],?_,
              by rw [Thin.selectComp,back,hsel],by rw [List.foldl_cons]; exact pos,tail,done⟩
            simp only [sourceKeys,Stele.evalStorageRefSteps,Stele.evalStorageRefStep,e,keyOk,
              Stele.EvalResult.ofOption,Bind.bind,Stele.EvalResult.bind,pure,steps,List.map_cons]

theorem Sync.cursor {s : Locals Γ} {ρ : Env V Γ} (sync : Sync s ρ (Data.ofFrame w.fr))
    (n : String) (entry : Frontend.Stele.StorageDecl) :
    (KeyCursor.mk s ρ n [] entry.keys (lit entry.slot) (.ofNat entry.slot)).Valid w :=
  ⟨sync, by dsimp only; rw [prod_lit]; rfl⟩

private theorem loadRun (w : Context) (b : P Γ) (ρ : Env V Γ)
    (d : C (W :: Γ) Δ) (fuel : Nat) (n : Nat) (h : prod b ρ = n)
    (lt : n < wordMod) :
    cmd (machineFor w.p) (call (.inr (.inl .load)) b d) ρ w.st fuel =
    cmd (machineFor w.p) d (wrap256 (w.st.store n),ρ) w.st fuel := by
  rw [cmd_call,h]
  have req : machineFor w.p (⟨.inr (.inl .load),n⟩,w.st) =
      .inr (wrap256 (w.st.store n),w.st) := by
    cases w.p <;> simp [machineFor,machine,Static.machine,step,Static.step,wrap256_of_lt lt] <;> rfl
  simp only [Fuel.request,req,Fuel.resume]

theorem mapRead (w : Context) (n : String) {xs : Keys} (keys : KeySound w xs) (checked : Bool) :
    Sim w (expr w.tables (.mapped n xs) checked) (source (.mapped n xs)) := by
  intro Γ Δ s ρ sync k d fuel out el run
  change (mappingSlot w.slots n >>= fun v => resolve w.tables xs v.keys s (lit v.slot) fun i a => do
    return call (.inr (.inl .load)) a (unpackSlot v (← k (.skip i) (.word v.ty (var .here))))) = .ok d at el
  cases h : mappingSlot w.slots n <;> rw [h] at el
  · cases el
  next entry =>
    dsimp only [Bind.bind,Except.bind] at el
    have result := resolve_ok keys _ (sync.cursor n entry) el run
    dsimp only at result
    rcases result with
      ⟨rev,stop⟩ | ⟨ks,Γ₁,i,ρ',b,_,len,steps,back,pos,kb,path⟩
    · exact .inl ⟨w.storageRead.2.2.2 rev,stop⟩
    cases kt : k (.skip i) (.word entry.ty (var .here)) <;> rw [kt] at kb <;> cases kb
    rename_i t
    let a := ks.foldl Cells.dig (.ofNat entry.slot)
    let v := wrap256 (w.st.store a.toNat)
    rw [loadRun w _ _ _ _ a.toNat pos a.val.isLt] at path
    obtain ⟨x,eq,rep⟩ := w.storageRead.2.2.1 (mappingSlot_ok h) len steps
    rw [unpackSlot_ok entry _ (show v < wordMod from Nat.mod_lt _ (by decide))] at path
    refine .inr ⟨W :: Γ₁,.skip i,.word entry.ty (var .here),t,(Packed.get entry v,ρ'),x,kt,
      back,eq,?_,path⟩
    rw [Rep,prod_var]
    exact rep

/- Transient mappings share the persistent key evaluation order. -/
theorem keySteps (cfg fr evm name pre) (keys : Keys) :
    Stele.evalTransientStorageRefSteps cfg fr evm name pre (sourceKeys keys) =
    Stele.evalStorageRefSteps cfg fr evm name pre (sourceKeys keys) := by
  cases keys with
  | nil => rw [sourceKeys,Stele.evalTransientStorageRefSteps,Stele.evalStorageRefSteps]
  | cons x xs =>
    have ih := fun p => keySteps cfg fr evm name p xs
    simp only [sourceKeys,Stele.evalTransientStorageRefSteps,Stele.evalStorageRefSteps,
      Stele.evalTransientStorageRefStep,Stele.evalStorageRefStep,ih]

private theorem tloadRun (w : Context) (b : P Γ) (ρ : Env V Γ)
    (d : C (W :: Γ) Δ) (fuel : Nat) (n : Nat) (h : prod b ρ = n)
    (lt : n < wordMod) :
    cmd (machineFor w.p) (call (.inr (.inr (.extra .tload))) b d) ρ w.st fuel =
    cmd (machineFor w.p) d (wrap256 (w.st.aux.transient n),ρ) w.st fuel := by
  rw [cmd_call,h]
  have req : machineFor w.p (⟨.inr (.inr (.extra .tload)),n⟩,w.st) =
      .inr (wrap256 (w.st.aux.transient n),w.st) := by
    cases w.p <;> simp [machineFor,machine,Static.machine,step,Static.step,wrap256_of_lt lt] <;> rfl
  simp only [Fuel.request,req,Fuel.resume]

theorem tempRead (w : Context) (name : String) {xs : Keys}
    (existsEntry : (w.b.transient.find? (·.name == name)).isSome)
    (keys : KeySound w xs) (checked : Bool) :
    Sim w (expr w.tables (.extra (.transient name) xs) checked)
      (source (.extra (.transient name) xs)) := by
  intro Γ Δ s ρ sync k d fuel out el run
  obtain ⟨entry,found⟩ := Option.isSome_iff_exists.mp existsEntry
  have nm := List.find?_some found
  simp only [beq_iff_eq] at nm
  subst name
  obtain ⟨layout,cfg,shape⟩ := w.extra.2.1 entry (List.mem_of_find?_eq_some found)
  change (do
    let entry ← slot w.b.transient entry.name
    resolve w.tables xs entry.keys s (lit entry.slot) fun i key => do
      return call (.inr (.inr (.extra .tload))) key
        (unpackSlot entry (← k (.skip i) (.word entry.ty (var .here))))) = .ok d at el
  have looked : slot w.b.transient entry.name = .ok entry := by
    conv => lhs; whnf
    rw [found]
  rw [looked] at el
  have result := resolve_ok keys _ (sync.cursor entry.name entry) el run
  dsimp only at result
  rcases result with
    ⟨rev,stop⟩ | ⟨ks,Γ₁,i,ρ',b,_,len,steps,back,pos,kb,path⟩
  · refine .inl ⟨?_,stop⟩
    simp only [srcTemp,Stele.evalExpr?,Stele.resolveTransientStorageRef?,Stele.evalTransientStorageRef,
      keySteps,rev,Stele.EvalResult.bind,Bind.bind]
  cases kt : k (.skip i) (.word entry.ty (var .here)) <;> rw [kt] at kb <;> cases kb
  rename_i t
  let a := ks.foldl Cells.dig (.ofNat entry.slot)
  let v := wrap256 (w.st.aux.transient a.toNat)
  rw [tloadRun w _ _ _ _ a.toNat pos a.val.isLt] at path
  rw [unpackSlot_ok entry _ (show v < wordMod from Nat.mod_lt _ (by decide))] at path
  refine .inr ⟨W :: Γ₁,.skip i,.word entry.ty (var .here),t,(Packed.get entry v,ρ'),
    Stele.transientLocLoad w.evm (Packed.loc entry a),kt,back,?_,?_,path⟩
  · obtain ⟨ref,atKey⟩ := shape ks len
    have read := Stele.solidityTransientStorageBackend_read_elem layout _ (scalarName entry.ty)
      w.evm _ atKey
    simp only [srcTemp,Stele.evalExpr?,Stele.resolveTransientStorageRef?,Stele.evalTransientStorageRef,
      keySteps,steps,ref,cfg,Stele.EvalResult.ofOption,Stele.EvalResult.bind,Bind.bind,pure,
      read]
    rfl
  · rw [Rep,prod_var]
    have eq := Packed.readTransient w.evm a entry
    rw [w.extra.2.2.1] at eq
    exact ⟨Packed.norm_lt _ (Packed.extract_lt _ _),eq⟩

end SteleBridge.Elab
