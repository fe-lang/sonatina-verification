import SteleBridge.Elab

/-! # Exact storage and immutable environment along block execution -/

set_option autoImplicit false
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
  methods : ∀ m ∈ b.external, m ∈ layout.external
  cells : covers layout c slots
  nodup : (c.immutables.map Stele.ImmutableDecl.name).Nodup
  temporary : ∀ v ∈ b.transient, Temp cfg c v
  procedures : b.procedures ≠ [] → c.functions.mapM Ingest.procedure = .ok b.procedures
  declaration : ∀ d ∈ b.immutables, ∃ t, Stele.immutableType? c d.name = some t ∧ Ingest.scalar t = .ok d.ty

def AtSlot (layout : Layout) (c : Stele.ContractDecl) (name : String) (v : Frontend.Stele.StorageDecl) :=
  c.storage ≠ [] ∧ v.slot < wordMod ∧
  ∀ ks : List Stele.KeyValue, ks.length = v.keys.length →
    let ref := Stele.EvaledStorageRef.mk name (ks.map Stele.EvaledStorageRefStep.mindex)
    Stele.storageTypeAt? c.storage ref = some (.elem (scalarName v.ty)) ∧
    layout.storage ref = some (.leaf (Packed.loc v (ks.foldl Cells.dig (.ofNat v.slot))))

noncomputable abbrev Site := BindingSite Tx Stele.Config
  (fun x p => p = x.I.perm) Layout.Agrees AtTransient
  (fun layout c slots => ∀ {name v}, slot slots name = .ok v → AtSlot layout c name v)

def BindingSite.tables {Input Config : Type} {perm agrees temp covers}
    (u : BindingSite Input Config perm agrees temp covers) : Tables := ⟨u.b,u.slots⟩

theorem Site.immTy (u : Site) (d : Param) (h : d ∈ u.b.immutables) :
    ∃ t, Stele.immutableType? u.c d.name = some t ∧ Ingest.scalar t = .ok d.ty :=
  u.declaration d h

noncomputable abbrev Site.fr (u : Site) (l : Data) : Stele.Frame :=
  {contract := u.c, locals := l.locals, immutables := l.imms}

def Site.memory (u : Site) (s : State) (σ : Ethereum.AccountMap) : Prop :=
  ExactAccount u.x.I.codeOwner (decodeToken s.aux.token) s.aux.present s.store s.aux.transient σ

def Channel (x : Tx) (orig : Ethereum.AccountMap) (provider : Host)
    (tok : Nat → Nat) (read : Frontend.Stele.Field → Nat) : Prop :=
  orig = x.σ₀ ∧ provider = sourceHost (session x).host ∧
    read = SonatinaExamples.Stele.envData (TxData {x with σ := decodeToken tok})

def Aligned (u : Site) (l : Data) (e : EVM.State) (t : State) : Prop :=
  (∀ n er ty, l.locals.get? n ≠ some (.storageRef er ty)) ∧
  e.executionEnv = u.x.I ∧
  t.fields = Typed.Lower.callFields (frameData u.x.I) ∧
  t.hash = SonatinaExamples.Stele.hashPair (frameData u.x.I) ∧
  u.memory t e.accountMap ∧
  (u.b.ctor = true → Stele.immutablesFit u.c l.imms) ∧
  ImmutableReads u.b l.imms t.aux.imm ∧ Channel u.x e.σ₀ t.aux.host t.aux.token t.aux.read ∧
  (u.b.procedures ≠ [] → t.aux.procedures = u.b.procedures)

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
    Channel u.x e.σ₀ t.aux.host t.aux.token t.aux.read := h.2.2.2.2.2.2.2.1
theorem Aligned.procedures (h : Aligned u l e t) :
    u.b.procedures ≠ [] → t.aux.procedures = u.b.procedures := h.2.2.2.2.2.2.2.2
theorem Aligned.set (h : Aligned u l e t) (_ctor : u.b.ctor = true) (imms : Stele.Store)
    (fit : Stele.immutablesFit u.c imms) : Aligned u {l with imms := imms} e t :=
  ⟨h.clean,h.env,h.fields,h.hash,h.store,(fun _ => fit),(fun no => by simp [_ctor] at no),h.input,h.procedures⟩
theorem Aligned.permission (h : Aligned u l e t) : u.p = e.executionEnv.perm := by rw [h.env,u.mode]

theorem Aligned.resolve (h : Aligned u l e t) {name v keys steps} (atSlot : slot u.slots name = .ok v)
    (len : (keys : List Stele.KeyValue).length = v.keys.length)
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps =
      .ok (keys.map Stele.EvaledStorageRefStep.mindex)) :
    Stele.resolveStorageRef? u.cfg (u.fr l) e ⟨name,steps⟩ =
      .ok (⟨name,keys.map Stele.EvaledStorageRefStep.mindex⟩, .elem (scalarName v.ty)) := by
  have a : Stele.evalStorageRef u.cfg (u.fr l) e ⟨name,steps⟩ =
      .ok ⟨name,keys.map Stele.EvaledStorageRefStep.mindex⟩ := by
    simp only [Stele.evalStorageRef,ev,Stele.EvalResult.bind,bind,pure]
  rw [Stele.resolveStorageRef?]
  have b := ((u.cells atSlot).2.2 keys len).1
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
    ExactAccount e.executionEnv.codeOwner (decodeToken t.aux.token) t.aux.present t.store t.aux.transient e.accountMap := by
  rw [h.env]; exact h.store

theorem Aligned.load (h : Aligned u l e t) (k : Ethereum.UInt256) :
    Stele.EVM.storageLoad e e.executionEnv.codeOwner k = Ethereum.UInt256.ofNat (t.store k.toNat) := by
  have r := h.exact.read k.toNat k.val.isLt
  rw [show Ethereum.UInt256.ofNat k.toNat = k from
    congrArg Ethereum.UInt256.mk (Fin.ext (wrap256_of_lt k.val.isLt))] at r
  exact r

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
    rw [h.input.2.2]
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

theorem Aligned.afterGas (h : Aligned u l e t) : Aligned u l e t.gas.2 :=
  ⟨h.clean,h.env,h.fields,h.hash,h.store,h.immutable,h.readImm,h.input,h.procedures⟩

private theorem Aligned.query (h : Aligned u l e t) (q : Query) (a : Nat) :
    t.query q a = oracleQuery e q a := by
  have eq : AccountViewMap u.x.I.codeOwner (hostView t.account) = e.accountMap :=
    recoverMap h.store
  unfold State.query
  rw [h.input.2.1]
  let f := fresh e.accountMap u.x.σ₀ ((script u.x).gas t.aux.index) ((script u.x).substate t.aux.index) u.x.I
  have fq : wrap256 (((script u.x).host u.x.σ₀ u.x.I).query t.aux.index (hostQuery q) a
      (hostView t.account)) = oracleQuery f q a := by
    simp only [Script.host,eq]
    have wr (v : Ethereum.UInt256) : wrap256 v.toNat = v.toNat := wrap256_of_lt v.val.isLt
    cases q <;> exact wr _
  refine fq.trans ?_
  cases q
  · rfl
  · rfl
  · simp only [oracleQuery,Ethereum.State.extCodeHash,Ethereum.State.lookupAccount]; rw [show f.accountMap = e.accountMap from rfl]; split <;> rfl
  · simp only [oracleQuery,Ethereum.State.blockHash,h.env]; rfl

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
  queries := h.query
  storageRead := by
    refine ⟨?_,?_,?_,?_⟩
    · intro key slot
      rw [h.hash]
      exact Cells.dig_eq _ _ _
    · intro _ _ atSlot
      exact (u.cells atSlot).2.1
    · intro n v keys steps atSlot len ev
      obtain ⟨_,_,shape⟩ := u.cells atSlot
      have atKey := (shape keys len).2
      let key := keys.foldl Cells.dig (.ofNat v.slot)
      have loc : Stele.solidityLeafLoc? u.layout.storage
          ⟨n,keys.map Stele.EvaledStorageRefStep.mindex⟩ e = some (Packed.loc v key) := by
        rw [Stele.solidityLeafLoc?,atKey]
      refine ⟨Stele.storageLocLoad e (Packed.loc v key),?_,
        Packed.norm_lt v.ty (Packed.extract_lt _ _),?_⟩
      · simp only [Stele.evalExpr?, h.resolve atSlot len ev, u.agree.2.1, Stele.solidityStorageBackend,
          Stele.solidityReadStorage?, loc, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
      · have read := Packed.read e key v
        rw [h.load key] at read
        exact read
    · intro n steps ev
      simp only [Stele.evalExpr?, h.failed ev, Stele.EvalResult.bind, bind]

theorem Aligned.insert (h : Aligned u l e t) {ty n v} (rep : Represents ty n v) (name : String) :
    Aligned u (l.insert name v) e t := by
  refine ⟨?_,h.env,h.fields,h.hash,h.store,h.immutable,h.readImm,h.input,h.procedures⟩
  intro a er b
  simp only [Data.insert]
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  split
  · have H := rep.2
    cases ty <;> rw [Decode.unpack] at H <;> try split at H
    all_goals cases H <;> simp
  · exact h.clean a er b

theorem Aligned.writeRevert (h : Aligned u l e t) {name steps}
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps = .revert) (x : Stele.Value) :
    Stele.assignStorageRef? u.cfg (u.fr l) e .storage ⟨name,steps⟩ x = .revert := by
  simp only [Stele.assignStorageRef?,h.failed ev, Stele.EvalResult.bind, bind]

theorem Aligned.writeMap (h : Aligned u l e t) {name v keys steps} (atSlot : slot u.slots name = .ok v)
    (len : (keys : List Stele.KeyValue).length = v.keys.length)
    (ev : Stele.evalStorageRefSteps u.cfg (u.fr l) e name [] steps =
      .ok (keys.map Stele.EvaledStorageRefStep.mindex)) {n x} (rep : Represents v.ty n x) :
    ∃ e', Stele.assignStorageRef? u.cfg (u.fr l) e .storage ⟨name,steps⟩ x =
        .ok (u.fr l,e') ∧
      let j := (keys.foldl Cells.dig (.ofNat v.slot)).toNat
      Aligned u l e' (t.put j (Packed.merge v.range (wrap256 (t.store j)) n)) := by
  obtain ⟨_,_,shape⟩ := u.cells atSlot
  have atKey := (shape keys len).2
  let key := keys.foldl Cells.dig (.ofNat v.slot)
  let val := Packed.merge v.range (wrap256 (t.store key.toNat)) n
  refine ⟨Stele.EVM.storageStore e e.executionEnv.codeOwner key (Ethereum.UInt256.ofNat val),?_,?_⟩
  · have loc : Stele.solidityLeafLoc? u.layout.storage
        ⟨name,keys.map Stele.EvaledStorageRefStep.mindex⟩ e = some (Packed.loc v key) := by
      rw [Stele.solidityLeafLoc?,atKey]
    have write := Packed.write e key v rep.2 rep.1
    rw [h.load key] at write
    simp only [Stele.assignStorageRef?,h.resolve atSlot len ev, u.agree.2.1, Stele.solidityStorageBackend,
      Stele.solidityWriteStorage?, loc, write, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
    rfl
  · refine ⟨h.clean,?_,h.fields,h.hash,?_,h.immutable,h.readImm,?_,h.procedures⟩
    · unfold Stele.EVM.storageStore
      cases e.lookupAccount e.executionEnv.codeOwner <;> exact h.env
    · rw [Site.memory, ← h.env]
      exact Cells.write_exact e key val h.exact
    · unfold Stele.EVM.storageStore
      cases e.lookupAccount e.executionEnv.codeOwner <;> exact h.input

theorem Aligned.write (h : Aligned u l e t) {name v} (atSlot : slot u.slots name = .ok v)
    (noKeys : v.keys = []) {n x} (rep : Represents v.ty n x) :
    ∃ e', Stele.assignStorageRef? u.cfg (u.fr l) e .storage {base := name} x =
        .ok (u.fr l,e') ∧ Aligned u l e' (t.put v.slot (Packed.merge v.range (wrap256 (t.store v.slot)) n)) := by
  have small := (u.cells atSlot).2.1
  have step := h.writeMap (keys := []) (steps := []) atSlot (by rw [noKeys]; rfl)
    (by rw [Stele.evalStorageRefSteps]; rfl) rep
  simpa only [List.foldl_nil, Ethereum.UInt256.toNat_ofNat_of_lt small] using step

end SteleBridge.Elab
