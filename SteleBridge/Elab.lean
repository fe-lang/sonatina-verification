import SteleBridge.Decode
import SteleBridge.Packed
import SteleBridge.Certify
import SteleBridge.Mode
import SteleBridge.Builder

/-! # Scalar value and scope simulation -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (prod lookup_embed)

def Stop : Bool → Type
  | true => Unit
  | false => Bool

def machineFor : (p : Bool) → Container.Machine (Eff L V) State (Stop p)
  | true => machine
  | false => Static.machine

def revert : (p : Bool) → Stop p
  | true => ()
  | false => false

def violation : (p : Bool) → Stop p
  | true => ()
  | false => true

def Represents (t : Frontend.Stele.Ty) (n : Nat) (x : Stele.Value) : Prop :=
  n < wordMod ∧ Decode.unpack t n = some x

def asBool (inv : Bool) (x : Val V Bit) := Sum.elim (fun _ => inv) (fun _ => !inv) x

variable {Γ Δ : Internal.Ctx}

def Rep (v : Value Γ) (ρ : Env V Γ) (x : Stele.Value) : Prop :=
  match v with
  | .word t a => Represents t (prod a ρ) x
  | .test inv b => x = .bool (asBool inv (prod b ρ))

/-- Separate namespaces for source locals and immutable bindings. The
builder reserves a prefix for the latter during construction. -/
structure Bindings (Store : Type) where
  locals : Store
  imms : Store

noncomputable abbrev Data := Bindings Stele.Store

noncomputable def Data.get? (l : Data) (name : String) : Option Stele.Value :=
  if secret name then (String.fromUTF8? (name.toByteArray.extract 1 name.toByteArray.size)).bind fun n => l.imms.get? n else l.locals.get? name

theorem Data.private_get (l : Data) (n : String) :
    l.get? (privateName n) = l.imms.get? n := by
  rw [Data.get?, if_pos (secret_private n)]
  have tail : (privateName n).toByteArray.extract 1 (privateName n).toByteArray.size = n.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,ByteArray.size,
      ← Array.length_toList]
    simp [privateName]
  rw [tail,String.fromUTF8?,dif_pos n.isValidUTF8]
  rfl

noncomputable def Data.insert (l : Data) (name : String) (v : Stele.Value) : Data :=
  { l with locals := l.locals.insert name v }

noncomputable def Data.ofFrame (fr : Stele.Frame) : Data := ⟨fr.locals,fr.immutables⟩

def Sync (s : Locals Γ) (ρ : Env V Γ) (l : Data) : Prop :=
  ∀ a ∈ s, ∃ x, l.get? a.1.name = some x ∧ Represents a.1.ty (All.lookup ρ a.2) x

/-- Parameterization keeps the external oracle types confined to the
noncomputable instantiation. -/
structure Evaluation (Config Frame World : Type)
    (payment senderOK queriesOK : State → World → Prop)
    (more : Ingest.Bindings → Config → Frame → World → State → Prop)
    (reads : Config → Frame → World → Slots → State → Prop) where
  p : Bool
  b : Ingest.Bindings
  slots : Slots
  st : State
  cfg : Config
  fr : Frame
  evm : World
  value : payment st evm
  sender : senderOK st evm
  extra : more b cfg fr evm st
  storageRead : reads cfg fr evm slots st
  queries : queriesOK st evm

/-- Each access uses freshly evaluated indices, in source order. The
compiled hash acts on the two big-endian words used by Solidity. -/
def StorageReads (cfg : Stele.Config) (fr : Stele.Frame) (e : EVM.State)
    (slots : Slots) (st : State) : Prop :=
  (∀ (slot : Ethereum.UInt256) (k : Stele.KeyValue),
    st.hash (Stele.keyValueToWord k).toNat slot.toNat = (Cells.dig slot k).toNat) ∧
  (∀ {name v}, slot slots name = .ok v → v.slot < wordMod) ∧
  (∀ {name v keys steps}, slot slots name = .ok v →
    (keys : List Stele.KeyValue).length = v.keys.length →
    Stele.evalStorageRefSteps cfg fr e name [] steps =
      .ok (keys.map Stele.EvaledStorageRefStep.mindex) →
    ∃ x, Stele.evalExpr? cfg fr e (.storage ⟨name,steps⟩) = .ok x ∧
      Represents v.ty (Packed.get v (wrap256 (st.store (keys.foldl Cells.dig (.ofNat v.slot)).toNat))) x) ∧
  ∀ {name steps}, Stele.evalStorageRefSteps cfg fr e name [] steps = .revert →
    Stele.evalExpr? cfg fr e (.storage ⟨name,steps⟩) = .revert

def ImmutableReads (b : Ingest.Bindings) (imms : Stele.Store) (read : String → Nat) : Prop :=
  b.ctor = false → ∀ d ∈ b.immutables, ∃ v, imms.get? d.name = some v ∧
    Represents d.ty (wrap256 (read d.name)) v

def AtTransient (cfg : Stele.Config) (c : Stele.ContractDecl) (v : Frontend.Stele.StorageDecl) : Prop :=
  ∃ layout, cfg.transientBackend = Stele.solidityTransientStorageBackend layout ∧
  ∀ ks : List Stele.KeyValue, ks.length = v.keys.length →
    let ref := Stele.EvaledStorageRef.mk v.name (ks.map Stele.EvaledStorageRefStep.mindex)
    Stele.storageTypeAt? c.transient ref = some (.elem (scalarName v.ty)) ∧
    layout ref = some (.leaf (Packed.loc v (ks.foldl Cells.dig (.ofNat v.slot))))

set_option backward.match.sparseCases false in
def ExtraReads (b : Ingest.Bindings) (cfg : Stele.Config) (fr : Stele.Frame)
    (e : EVM.State) (s : State) :=
  ImmutableReads b fr.immutables s.aux.imm ∧
  (∀ v ∈ b.transient, AtTransient cfg fr.contract v) ∧
  (∀ k, Stele.EVM.transientLoad e e.executionEnv.codeOwner k =
    Ethereum.UInt256.ofNat (s.aux.transient k.toNat)) ∧
  (∀ f : Frontend.Stele.Field, Represents (match f with
    | .this | .origin | .coinbase => .address
    | _ => .uint256) (wrap256 (s.aux.read f)) (Stele.envValue e (fieldName f)))

noncomputable def oracleQuery (e : EVM.State) (q : Query) (n : Nat) : Nat :=
  match q with
  | .balance => (e.balance (.ofNat n)).2.toNat
  | .extcodesize => (e.extCodeSize (.ofNat n)).2.toNat
  | .extcodehash => (e.extCodeHash (.ofNat n)).2.toNat
  | .blockhash => (e.blockHash (.ofNat n)).toNat

noncomputable abbrev Context := Evaluation Stele.Config Stele.Frame EVM.State
  (fun st evm => Represents .uint256 st.fields.callvalue (Stele.envValue evm .callvalue))
  (fun st evm => Represents .address st.fields.caller (Stele.envValue evm .caller))
  (fun st evm => ∀ q n, st.query q n = oracleQuery evm q n)
  ExtraReads StorageReads

theorem Context.hash (w : Context) (slot : Ethereum.UInt256) (k : Stele.KeyValue) :
    w.st.hash (Stele.keyValueToWord k).toNat slot.toNat = (Cells.dig slot k).toNat :=
  w.storageRead.1 slot k

theorem Context.base (w : Context) {name v} (atSlot : slot w.slots name = .ok v) :
    v.slot < wordMod :=
  w.storageRead.2.1 atSlot

theorem Context.scalarRead (w : Context) {name v} (atSlot : slot w.slots name = .ok v)
    (none : v.keys = []) :
    v.slot < wordMod ∧ ∃ x,
    Stele.evalExpr? w.cfg w.fr w.evm (.storage { base := name }) = .ok x ∧
    Represents v.ty (Packed.get v (wrap256 (w.st.store v.slot))) x := by
  have small := w.base atSlot
  refine ⟨small,?_⟩
  have h := w.storageRead.2.2.1 (steps := []) (keys := []) atSlot (by rw [none]; rfl)
    (by rw [Stele.evalStorageRefSteps]; rfl)
  simpa only [List.foldl_nil, Ethereum.UInt256.toNat_ofNat_of_lt small] using h

def Names (s : Locals Γ) : Prop := (s.map (fun b => b.1.name)).Nodup

variable {s : Locals Γ} {ρ : Env V Γ} {l : Data}

/-- The source frame and the compiled locals agree, with unique live names. -/
def FrameSync (s : Locals Γ) (ρ : Env V Γ) (l : Data) : Prop := Sync s ρ l ∧ Names s

def Rest (writes : List String) (l l' : Data) := ∀ n, n ∉ writes → l'.get? n = l.get? n

theorem Sync.empty : Sync ([] : Locals Γ) ρ l := by simp [Sync]

theorem Sync.shift (h : Sync s ρ l) (i : Thin Γ Δ) {ρ' : Env V Δ}
    (sel : i.select ρ' = ρ) : Sync (Internal.shift i s) ρ' l := by
  rintro a ha
  obtain ⟨⟨p,j⟩,hmem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,hx,hv⟩ := h _ hmem
  exact ⟨x,hx,by simpa only [lookup_embed, sel] using hv⟩

theorem Sync.find (h : Sync s ρ l) {name a} (eq : findVar s name = .ok a) :
    ∃ x, l.get? name = some x ∧ Represents a.1.ty (All.lookup ρ a.2) x := by
  unfold findVar at eq
  split at eq
  next ha =>
    cases eq
    obtain ⟨x,hx,hv⟩ := h _ (List.mem_of_find?_eq_some ha)
    have b := List.find?_some ha
    change (a.1.name == name) = true at b
    have he := eq_of_beq b
    exact ⟨x,he ▸ hx,hv⟩
  · cases eq

theorem Sync.pushVar (h : Sync s ρ l) (v : Param) {n x} (rep : Represents v.ty n x) (pub : secret v.name = false) :
    Sync (Internal.pushVar v s) (n,ρ) (l.insert v.name x) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨x,by simp [Data.get?,Data.insert,pub],rep⟩
  obtain ⟨⟨p,j⟩,hmem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hmem,ne⟩ := List.mem_filter.mp hmem
  obtain ⟨y,hy,hv⟩ := h _ hmem
  have neq : p.name ≠ v.name := by simpa using ne
  refine ⟨y,?_,?_⟩
  · simpa [Data.get?,Data.insert,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,Ne.symm neq] using hy
  · rw [lookup_embed]
    change Represents p.ty (All.lookup ((Thin.id Γ).select ρ) j) y
    rw [Thin.selectId]
    exact hv

theorem Names.shift (h : Names s) (i : Thin Γ Δ) : Names (Internal.shift i s) := by
  simpa [Names,Internal.shift,List.map_map, Function.comp_def] using h

theorem Names.pushVar (h : Names s) (v : Param) : Names (Internal.pushVar v s) := by
  apply List.nodup_cons.mpr
  constructor
  · simp [Internal.shift, List.map_map]
  · apply Names.shift
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h

end SteleBridge.Elab
