import SteleBridge.Elab

/-! # Exact storage and immutable environment along block execution -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab

open EvmBridge Sonatina Frontend.Stele Frontend.Stele.Internal

structure BindingSite (Input Config : Type) (permission : Input → Bool → Prop)
    (agrees : Layout → Config → Stele.ContractDecl → Prop)
    (Temp : Config → Stele.ContractDecl → Frontend.Stele.StorageDecl → Prop)
    (covers : Layout → Stele.ContractDecl → Slots → Prop) where
  b : Ingest.Bindings
  cfg : Config
  layout : Layout
  c : Stele.ContractDecl
  slots : Slots
  x : Input
  p : Bool
  mode : permission x p
  agree : agrees layout cfg c
  cells : covers layout c slots
  nodup : (c.immutables.map Stele.ImmutableDecl.name).Nodup
  temporary : ∀ v ∈ b.transient, Temp cfg c v
  declaration : ∀ d ∈ b.immutables, ∃ t, Stele.immutableType? c d.name = some t ∧ Ingest.scalar t = .ok d.ty

def AtSlot (layout : Layout) (c : Stele.ContractDecl) (name : String) (v : Frontend.Stele.StorageDecl) :=
  c.storage ≠ [] ∧ v.ty = .uint256 ∧ v.slot < wordMod ∧
  ∀ ks : List Stele.KeyValue, ks.length = v.keys.length →
    let ref := Stele.EvaledStorageRef.mk name (ks.map Stele.EvaledStorageRefStep.mindex)
    Stele.storageTypeAt? c.storage ref = some (.elem (.int Reuse.uint256Int)) ∧
    layout.storage ref = some (.leaf (Cells.loc (ks.foldl Cells.dig (.ofNat v.slot))))

noncomputable abbrev Site := BindingSite Tx Stele.Config
  (fun x p => p = x.I.perm) Layout.Agrees AtTransient
  (fun layout c slots => ∀ {name v}, slot slots name = .ok v → AtSlot layout c name v)

theorem Site.immTy (u : Site) (d : Param) (h : d ∈ u.b.immutables) :
    ∃ t, Stele.immutableType? u.c d.name = some t ∧ Ingest.scalar t = .ok d.ty :=
  u.declaration d h

noncomputable abbrev Site.fr (u : Site) (l : Data) : Stele.Frame :=
  {contract := u.c, locals := l.locals, immutables := l.imms}

def Site.memory (u : Site) (s : State) (σ : Ethereum.AccountMap) : Prop :=
  ExactAccount u.x.I.codeOwner u.x.σ s.aux.present s.store s.aux.transient σ

def Aligned (u : Site) (l : Data) (e : EVM.State) (t : State) : Prop :=
  (∀ n er ty, l.locals.get? n ≠ some (.storageRef er ty)) ∧
  e.executionEnv = u.x.I ∧
  t.fields = Typed.Lower.callFields (frameData u.x.I) ∧
  t.hash = SonatinaExamples.Stele.hashPair (frameData u.x.I) ∧
  u.memory t e.accountMap ∧
  (u.b.ctor = true → Stele.immutablesFit u.c l.imms) ∧
  ImmutableReads u.b l.imms t.aux.imm ∧ t.aux.read = SonatinaExamples.Stele.envData (TxData u.x)

variable {u : Site} {l : Data} {e : EVM.State} {t : State}

theorem Aligned.clean (h : Aligned u l e t) : ∀ n er ty, l.locals.get? n ≠ some (.storageRef er ty) := h.1
theorem Aligned.env (h : Aligned u l e t) : e.executionEnv = u.x.I := h.2.1
theorem Aligned.fields (h : Aligned u l e t) : t.fields = Typed.Lower.callFields (frameData u.x.I) := h.2.2.1
theorem Aligned.hash (h : Aligned u l e t) :
    t.hash = SonatinaExamples.Stele.hashPair (frameData u.x.I) := h.2.2.2.1
theorem Aligned.store (h : Aligned u l e t) : u.memory t e.accountMap := h.2.2.2.2.1
theorem Aligned.immutable (h : Aligned u l e t) (ctor : u.b.ctor = true) :
    Stele.immutablesFit u.c l.imms := h.2.2.2.2.2.1 ctor
theorem Aligned.readImm (h : Aligned u l e t) : ImmutableReads u.b l.imms t.aux.imm :=
  h.2.2.2.2.2.2.1
theorem Aligned.input (h : Aligned u l e t) :
    t.aux.read = SonatinaExamples.Stele.envData (TxData u.x) := h.2.2.2.2.2.2.2
theorem Aligned.set (h : Aligned u l e t) (_ctor : u.b.ctor = true) (imms : Stele.Store)
    (fit : Stele.immutablesFit u.c imms) : Aligned u {l with imms := imms} e t :=
  ⟨h.clean,h.env,h.fields,h.hash,h.store,(fun _ => fit),(fun no => by simp [_ctor] at no),h.input⟩
theorem Aligned.permission (h : Aligned u l e t) : u.p = e.executionEnv.perm := by rw [h.env,u.mode]

theorem Aligned.resolve (h : Aligned u l e t) {name v keys steps} (atSlot : slot u.slots name = .ok v)
    (len : (keys : List Stele.KeyValue).length = v.keys.length)
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps =
      .ok (keys.map Stele.EvaledStorageRefStep.mindex)) :
    Stele.resolveStorageRef? u.cfg (u.fr l) e ⟨name,steps⟩ =
      .ok (⟨name,keys.map Stele.EvaledStorageRefStep.mindex⟩, .elem (.int Reuse.uint256Int)) := by
  have a : Stele.evalStorageRef u.cfg (u.fr l) e ⟨name,steps⟩ =
      .ok ⟨name,keys.map Stele.EvaledStorageRefStep.mindex⟩ := by
    simp only [Stele.evalStorageRef,ev,Stele.EvalResult.bind,bind,pure]
  rw [Stele.resolveStorageRef?]
  have b := ((u.cells atSlot).2.2.2 keys len).1
  have clean := h.clean name
  cases opt : (u.fr l).locals.get? name with
  | none => rw [a]; simp only [b, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
  | some x =>
    cases x <;> first | exact (clean _ _ opt).elim | (rw [a]; simp only [b, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure])

private theorem Aligned.failed (h : Aligned u l e t) {name steps}
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps = .revert) :
    Stele.resolveStorageRef? u.cfg (u.fr l) e ⟨name,steps⟩ = .revert := by
  have a : Stele.evalStorageRef u.cfg (u.fr l) e ⟨name,steps⟩ = .revert := by
    simp only [Stele.evalStorageRef,ev,Stele.EvalResult.bind,bind,pure]
  rw [Stele.resolveStorageRef?]
  have clean := h.clean name
  cases opt : (u.fr l).locals.get? name with
  | none => rw [a]
  | some x =>
    cases x <;> first | exact (clean _ _ opt).elim | rw [a]

theorem Aligned.exact (h : Aligned u l e t) :
    ExactAccount e.executionEnv.codeOwner u.x.σ t.aux.present t.store t.aux.transient e.accountMap := by
  rw [h.env]; exact h.store

private theorem addrRep (a : Ethereum.AccountAddress) :
    Represents .address (wrap256 a.val) (.address a) := by
  have lt : a.val < 2^160 := a.isLt
  have fit := lt.trans (by decide : 2^160 < wordMod)
  rw [wrap256_of_lt fit]
  refine ⟨fit,?_⟩
  rw [Decode.unpack,if_pos lt]
  exact congrArg (fun b => some (Stele.Value.address b)) (Fin.ext (Nat.mod_eq_of_lt lt))

private theorem uintRep (n : Nat) :
    Represents .uint256 (wrap256 n) (.int (Ethereum.UInt256.ofNat n).toNat) :=
  ⟨Nat.mod_lt _ (by decide),rfl⟩

private theorem aux_ok (h : Aligned u l e t) : ExtraReads u.b u.cfg (u.fr l) e t := by
  refine ⟨h.readImm,u.temporary,?_,?_⟩
  · intro k
    have r := h.exact.readTransient k.toNat k.val.isLt
    rw [show Ethereum.UInt256.ofNat k.toNat = k from
      congrArg Ethereum.UInt256.mk (Fin.ext (wrap256_of_lt k.val.isLt))] at r
    exact r
  · intro f
    rw [h.input]
    cases f <;> simp only [fieldName,Stele.envValue,h.env,SonatinaExamples.Stele.envData,TxData]
    case this => exact addrRep _
    case origin => exact addrRep _
    case coinbase => exact addrRep _
    case prevrandao =>
      rw [wrap256_of_lt (show (frameData u.x.I).prevrandao < wordMod from u.x.I.header.prevRandao.val.isLt)]
      exact ⟨u.x.I.header.prevRandao.val.isLt,rfl⟩
    case selfbalance =>
      have bal := h.exact.balance
      rw [h.env] at bal
      rw [← bal]
      cases eq : e.accountMap.get? u.x.I.codeOwner <;>
        simp only [Ethereum.State.lookupAccount,eq,Option.elim,Option.option]
      · exact ⟨by decide,rfl⟩
      · rename_i a
        rw [wrap256_of_lt (show a.balance.toNat < wordMod from a.balance.val.isLt)]
        exact ⟨a.balance.val.isLt,rfl⟩
    case chainid => exact ⟨Nat.mod_lt _ (by decide),rfl⟩
    all_goals exact uintRep _

noncomputable def Aligned.ctx (h : Aligned u l e t) : Context where
  b := u.b
  p := u.p
  slots := u.slots
  st := t
  cfg := u.cfg
  fr := u.fr l
  evm := e
  value := by
    rw [h.fields]
    change Represents _ (wrap256 (frameData u.x.I).callvalue) (.int e.executionEnv.weiValue.toNat)
    rw [(frameData_rel u.x.I).2.1,h.env]
    exact ⟨u.x.I.weiValue.val.isLt,rfl⟩
  sender := by
    rw [h.fields]
    change Represents _ (wrap256 (frameData u.x.I).caller) (.address e.executionEnv.source)
    rw [(frameData_rel u.x.I).1,h.env]
    have lt : u.x.I.source.val < 2^160 := u.x.I.source.isLt
    refine ⟨lt.trans (by decide),?_⟩
    rw [Decode.unpack, if_pos lt]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt lt)
  extra := aux_ok h
  storageRead := by
    refine ⟨?_,?_,?_,?_⟩
    · intro key slot
      rw [h.hash]
      exact Cells.dig_eq _ _ _
    · intro _ _ atSlot
      obtain ⟨_,ty,bound,_⟩ := u.cells atSlot
      exact ⟨ty,bound⟩
    · intro n v keys steps atSlot len ev
      obtain ⟨ne,_,_,shape⟩ := u.cells atSlot
      have atKey := (shape keys len).2
      let key := keys.foldl Cells.dig (.ofNat v.slot)
      have loc : Stele.solidityLeafLoc? u.layout.storage
          ⟨n,keys.map Stele.EvaledStorageRefStep.mindex⟩ e = some (Cells.loc key) := by
        rw [Stele.solidityLeafLoc?,atKey]
      simp only [Stele.evalExpr?, h.resolve atSlot len ev, u.agree.2.1, Stele.solidityStorageBackend,
        Stele.solidityReadStorage?, loc, Cells.read e key (h.exact),
        Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
      rfl
    · intro n steps ev
      simp only [Stele.evalExpr?, h.failed ev, Stele.EvalResult.bind, bind]

theorem Aligned.insert (h : Aligned u l e t) {ty n v} (rep : Represents ty n v) (name : String) :
    Aligned u (l.insert name v) e t := by
  refine ⟨?_,h.env,h.fields,h.hash,h.store,h.immutable,h.readImm,h.input⟩
  intro a er b
  simp only [Data.insert]
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  split
  · have H := rep.2
    cases ty <;> rw [Decode.unpack] at H <;> try split at H
    all_goals cases H <;> simp
  · exact h.clean a er b

theorem Aligned.writeRevert (h : Aligned u l e t) {name steps}
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps = .revert) (n : Nat) :
    Stele.assignStorageRef? u.cfg (u.fr l) e .storage ⟨name,steps⟩ (.int n) = .revert := by
  simp only [Stele.assignStorageRef?,h.failed ev, Stele.EvalResult.bind, bind]

theorem Aligned.writeMap (h : Aligned u l e t) {name v keys steps} (atSlot : slot u.slots name = .ok v)
    (len : (keys : List Stele.KeyValue).length = v.keys.length)
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps =
      .ok (keys.map Stele.EvaledStorageRefStep.mindex)) (n : Nat) :
    u.p = e.executionEnv.perm ∧ v.ty = .uint256 ∧ ∃ e',
      Stele.assignStorageRef? u.cfg (u.fr l) e .storage ⟨name,steps⟩ (.int n) =
        .ok (u.fr l,e') ∧ Aligned u l e' (t.put (keys.foldl Cells.dig (.ofNat v.slot)).toNat n) := by
  obtain ⟨ne,ty,_,shape⟩ := u.cells atSlot
  have atKey := (shape keys len).2
  let key := keys.foldl Cells.dig (.ofNat v.slot)
  refine ⟨h.permission,ty,
    Stele.EVM.storageStore e e.executionEnv.codeOwner key (Ethereum.UInt256.ofNat n),?_,?_⟩
  · have loc : Stele.solidityLeafLoc? u.layout.storage
        ⟨name,keys.map Stele.EvaledStorageRefStep.mindex⟩ e = some (Cells.loc key) := by
      rw [Stele.solidityLeafLoc?,atKey]
    simp only [Stele.assignStorageRef?,h.resolve atSlot len ev, u.agree.2.1, Stele.solidityStorageBackend,
      Stele.solidityWriteStorage?, loc, Cells.write, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
  · refine ⟨h.clean,?_,h.fields,h.hash,?_,h.immutable,h.readImm,h.input⟩
    · unfold Stele.EVM.storageStore
      cases e.lookupAccount e.executionEnv.codeOwner <;> exact h.env
    · rw [Site.memory, ← h.env]
      exact Cells.write_exact e key n (h.exact)

theorem Aligned.write (h : Aligned u l e t) {name v} (atSlot : slot u.slots name = .ok v)
    (noKeys : v.keys = []) (n : Nat) :
    u.p = e.executionEnv.perm ∧ v.ty = .uint256 ∧ ∃ e',
      Stele.assignStorageRef? u.cfg (u.fr l) e .storage {base := name} (.int n) =
        .ok (u.fr l,e') ∧ Aligned u l e' (t.put v.slot n) := by
  have small := (u.cells atSlot).2.2.1
  have step := h.writeMap (keys := []) (steps := []) atSlot (by rw [noKeys]; rfl)
    (by rw [Stele.evalStorageRefSteps]; rfl) n
  simpa only [List.foldl_nil, Ethereum.UInt256.toNat_ofNat_of_lt small] using step

end SteleBridge.Elab
