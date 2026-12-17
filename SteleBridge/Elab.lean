import SteleBridge.Decode
import SteleBridge.Cells
import SteleBridge.Certify
import SteleBridge.Builder

/-! # Scalar value and scope simulation -/

set_option autoImplicit false
set_option genInjectivity false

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

def Sync (s : Locals Γ) (ρ : Env V Γ) (l : Stele.Store) : Prop :=
  ∀ a ∈ s, ∃ x, l.get? a.1.name = some x ∧ Represents a.1.ty (All.lookup ρ a.2) x

/-- Parameterization keeps the external oracle types confined to the
noncomputable instantiation. -/
structure Evaluation (Config Frame World : Type)
    (payment senderOK : State → World → Prop)
    (reads : Config → Frame → World → Slots → State → Prop) where
  p : Bool
  slots : Slots
  st : State
  cfg : Config
  fr : Frame
  evm : World
  value : payment st evm
  sender : senderOK st evm
  storageRead : reads cfg fr evm slots st

/-- Each access uses freshly evaluated indices, in source order. The
compiled hash acts on the two big-endian words used by Solidity. -/
def StorageReads (cfg : Stele.Config) (fr : Stele.Frame) (e : EVM.State)
    (slots : Slots) (st : State) : Prop :=
  (∀ (slot : Ethereum.UInt256) (k : Stele.KeyValue),
    st.hash (Stele.keyValueToWord k).toNat slot.toNat = (Cells.dig slot k).toNat) ∧
  (∀ {name v}, slot slots name = .ok v → v.ty = .uint256 ∧ v.slot < wordMod) ∧
  (∀ {name v keys steps}, slot slots name = .ok v →
    (keys : List Stele.KeyValue).length = v.keys.length →
    Stele.evalStorageRefSteps cfg fr e name [] steps =
      .ok (keys.map Stele.EvaledStorageRefStep.mindex) →
    Stele.evalExpr? cfg fr e (.storage ⟨name,steps⟩) =
      .ok (.int (wrap256 (st.store (keys.foldl Cells.dig (.ofNat v.slot)).toNat)))) ∧
  ∀ {name steps}, Stele.evalStorageRefSteps cfg fr e name [] steps = .revert →
    Stele.evalExpr? cfg fr e (.storage ⟨name,steps⟩) = .revert

noncomputable abbrev Context := Evaluation Stele.Config Stele.Frame EVM.State
  (fun st evm => Represents .uint256 st.fields.callvalue (Stele.envValue evm .callvalue))
  (fun st evm => Represents .address st.fields.caller (Stele.envValue evm .caller))
  StorageReads

theorem Context.hash (w : Context) (slot : Ethereum.UInt256) (k : Stele.KeyValue) :
    w.st.hash (Stele.keyValueToWord k).toNat slot.toNat = (Cells.dig slot k).toNat :=
  w.storageRead.1 slot k

theorem Context.base (w : Context) {name v} (atSlot : slot w.slots name = .ok v) :
    v.ty = .uint256 ∧ v.slot < wordMod :=
  w.storageRead.2.1 atSlot

theorem Context.scalarRead (w : Context) {name v} (atSlot : slot w.slots name = .ok v)
    (none : v.keys = []) :
    v.ty = .uint256 ∧ v.slot < wordMod ∧
    Stele.evalExpr? w.cfg w.fr w.evm (.storage { base := name }) =
      .ok (.int (wrap256 (w.st.store v.slot))) := by
  obtain ⟨ty,small⟩ := w.base atSlot
  refine ⟨ty,small,?_⟩
  have h := w.storageRead.2.2.1 (steps := []) (keys := []) atSlot (by rw [none]; rfl)
    (by rw [Stele.evalStorageRefSteps]; rfl)
  simpa only [List.foldl_nil, Ethereum.UInt256.toNat_ofNat_of_lt small] using h

def Names (s : Locals Γ) : Prop := (s.map (fun b => b.1.name)).Nodup

variable {s : Locals Γ} {ρ : Env V Γ} {l : Stele.Store}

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

theorem Sync.pushVar (h : Sync s ρ l) (v : Param) {n x} (rep : Represents v.ty n x) :
    Sync (Internal.pushVar v s) (n,ρ) (l.insert v.name x) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨x,by simp,rep⟩
  obtain ⟨⟨p,j⟩,hmem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hmem,ne⟩ := List.mem_filter.mp hmem
  obtain ⟨y,hy,hv⟩ := h _ hmem
  have neq : p.name ≠ v.name := by simpa using ne
  refine ⟨y,?_,?_⟩
  · simpa [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,Ne.symm neq] using hy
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
