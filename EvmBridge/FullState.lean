import EvmBridge.State

/-! The source uses mathematical storage functions and owner-free log entries.
The oracle uses one account map and tags entries with the executing owner. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

theorem ofNat_wrap256 (x : Nat) : UInt256.ofNat (wrap256 x) = UInt256.ofNat x :=
  congrArg UInt256.mk (Fin.ext (wrap256_idempotent x))

/-- The pinned oracle reads CALLER from the source of the current call. -/
def EnvRel (cd : CallData) (I : ExecutionEnv) : Prop :=
  wrap256 cd.caller = I.source.val ∧
  wrap256 cd.callvalue = I.weiValue.toNat ∧
  I.calldata = ⟨cd.bytes.toArray⟩ ∧
  ∀ xs, cd.hash xs = fromByteArrayBigEndian (KEC ⟨xs.toArray⟩)

/-- Canonical call data for any oracle environment, including its hash function. -/
noncomputable def frameData (I : ExecutionEnv) : CallData :=
  ⟨I.source.val, I.weiValue.toNat, I.calldata.data.toList,
    fun xs => fromByteArrayBigEndian (KEC ⟨xs.toArray⟩)⟩

theorem frameData_rel (I : ExecutionEnv) : EnvRel (frameData I) I := by
  refine ⟨wrap256_of_lt (I.source.isLt.trans (by decide : AccountAddress.size < wordMod)),
    wrap256_of_lt I.weiValue.val.isLt, ?_, fun _ => rfl⟩
  simp [frameData]

def PermRel (allowed : Access → Prop) (I : ExecutionEnv) : Prop :=
  (∀ k, allowed (.sstore k) → I.perm = true) ∧ (allowed .log → I.perm = true)

def StorageRel (owner : AccountAddress) (st : Sonatina.Storage) (σ : AccountMap) : Prop :=
  ∃ acc, σ.get? owner = some acc ∧ ∀ k : Nat, k < wordMod →
    acc.storage.getD (UInt256.ofNat k) ⟨0⟩ = UInt256.ofNat (st k)

/-- An existing account supplies a total, zero-defaulted local storage. -/
noncomputable def accountStorage (acc : Account) : Sonatina.Storage :=
  fun k => (acc.storage.getD (UInt256.ofNat k) ⟨0⟩).toNat

theorem accountStorage_rel {owner : AccountAddress} {σ : AccountMap} {acc : Account}
    (present : σ.get? owner = some acc) : StorageRel owner (accountStorage acc) σ := by
  refine ⟨acc, present, fun k _ => ?_⟩
  let v := acc.storage.getD (UInt256.ofNat k) ⟨0⟩
  exact congrArg UInt256.mk (Fin.ext (wrap256_of_lt v.val.isLt).symm)

def Others (owner : AccountAddress) (before after : AccountMap) : Prop :=
  ∀ a, a ≠ owner → after.get? a = before.get? a

noncomputable def encodeLog (owner : AccountAddress) (l : Sonatina.Log) : LogEntry :=
  ⟨owner, (l.topics.map UInt256.ofNat).toArray, ⟨l.data.toArray⟩⟩

def LogsRel (owner : AccountAddress) (init : LogSeries) (logs : List Sonatina.Log)
    (A : Substate) : Prop :=
  A.logSeries = init ++ (logs.map (encodeLog owner)).toArray

def FullStateRel (cd : CallData) (code : List Opcode) (allowed : Access → Prop)
    (σ : AccountMap) (init : LogSeries) (m : Machine) (s : State) : Prop :=
  StateRel code m s ∧ EnvRel cd s.executionEnv ∧ PermRel allowed s.executionEnv ∧
  StorageRel s.executionEnv.codeOwner m.world.storage s.accountMap ∧
  Others s.executionEnv.codeOwner σ s.accountMap ∧
  LogsRel s.executionEnv.codeOwner init m.world.logs s.substate

def WorldSim (init : LogSeries) (code : List Opcode) (s : State) (g : Nat)
    (t : Sonatina.Step) : Prop :=
  (s.machineState.gasAvailable.toNat < g ∧
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
  ∃ s' h δ, Xstep (D_J s.executionEnv.code 0) s = .ok (s', h) ∧
    δ ≤ g ∧ s'.machineState.gasAvailable.toNat + δ = s.machineState.gasAvailable.toNat ∧
    s'.executionEnv = s.executionEnv ∧
    Others s.executionEnv.codeOwner s.accountMap s'.accountMap ∧
    match t with
    | .next n => h = none ∧ 0 < δ ∧ StateRel code n s' ∧
        StorageRel s.executionEnv.codeOwner n.world.storage s'.accountMap ∧
        LogsRel s.executionEnv.codeOwner init n.world.logs s'.substate
    | .halt o => h = some (output o) ∧
        match o with
        | .returned _ st logs => StorageRel s.executionEnv.codeOwner st s'.accountMap ∧
            LogsRel s.executionEnv.codeOwner init logs s'.substate
        | .reverted _ => True

end EvmBridge
