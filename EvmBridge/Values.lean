import EvmBridge.State

/-! The source uses mathematical storage functions and owner-free log entries.
The oracle uses one account map and tags entries with the executing owner. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

theorem ofNat_wrap256 (x : Nat) : UInt256.ofNat (wrap256 x) = UInt256.ofNat x :=
  congrArg UInt256.mk (Fin.ext (wrap256_idempotent x))

/-- Ambient reads whose values are constant across a frame. SELFBALANCE
depends on the account map and has a separate access capability. -/
def Extras (cd : CallData) (I : ExecutionEnv) (suffix : Sonatina.Bytes) : Prop :=
  cd.address = I.codeOwner.val ∧
  cd.origin = I.sender.val ∧
  cd.gasprice = I.gasPrice ∧
  cd.coinbase = I.header.beneficiary.val ∧
  cd.timestamp = I.header.timestamp ∧
  cd.number = I.header.number ∧
  cd.prevrandao = I.header.prevRandao.toNat ∧
  cd.gaslimit = I.header.gasLimit ∧
  cd.chainid = Ethereum.chainId ∧
  cd.basefee = I.header.baseFeePerGas ∧
  cd.codeTail = suffix ∧ cd.imm = fun _ => 0

theorem Extras.tail {cd : CallData} {I : ExecutionEnv} {suffix : Sonatina.Bytes} (h : Extras cd I suffix) : cd.codeTail = suffix :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem Extras.imm {cd : CallData} {I : ExecutionEnv} {suffix : Sonatina.Bytes}
    (h : Extras cd I suffix) : cd.imm = fun _ => 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2

/-- The pinned oracle reads CALLER from the source of the current call. -/
def EnvRel (cd : CallData) (I : ExecutionEnv) (suffix : Sonatina.Bytes := []) : Prop :=
  wrap256 cd.caller = I.source.val ∧
  wrap256 cd.callvalue = I.weiValue.toNat ∧
  I.calldata = ⟨cd.bytes.toArray⟩ ∧
  (∀ xs, cd.hash xs = fromByteArrayBigEndian (KEC ⟨xs.toArray⟩)) ∧ Extras cd I suffix

/-- Canonical call data for any oracle environment, including its hash function. -/
noncomputable def frameData (I : ExecutionEnv) : CallData :=
  { caller := I.source.val
    callvalue := I.weiValue.toNat
    bytes := I.calldata.data.toList
    hash := fun xs => fromByteArrayBigEndian (KEC ⟨xs.toArray⟩)
    address := I.codeOwner.val
    origin := I.sender.val
    gasprice := I.gasPrice
    coinbase := I.header.beneficiary.val
    timestamp := I.header.timestamp
    number := I.header.number
    prevrandao := I.header.prevRandao.toNat
    gaslimit := I.header.gasLimit
    chainid := Ethereum.chainId
    basefee := I.header.baseFeePerGas }

theorem frameData_rel (I : ExecutionEnv) : EnvRel (frameData I) I := by
  refine ⟨wrap256_of_lt (I.source.isLt.trans (by decide : AccountAddress.size < wordMod)),
    wrap256_of_lt I.weiValue.val.isLt, ?_, (fun _ => rfl), by repeat' first | exact rfl | constructor⟩
  simp [frameData]

/-- The storage-only interface leaves transient state and account balance
unconstrained. Require evidence that no instruction consults these fields. -/
def NoAux (allowed : Access → Prop) : Prop :=
  (∀ k, ¬ allowed (.tload k)) ∧ (∀ k, ¬ allowed (.tstore k)) ∧ ¬ allowed .selfbalance

def LegacyPerm (allowed : Access → Prop) (I : ExecutionEnv) : Prop :=
  (∀ k, allowed (.sstore k) → I.perm = true) ∧ (allowed .log → I.perm = true) ∧ NoAux allowed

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


def PermRel (allowed : Access → Prop) (I : ExecutionEnv) : Prop :=
  (∀ k, allowed (.sstore k) → I.perm = true) ∧ (allowed .log → I.perm = true) ∧
  (∀ k, allowed (.tstore k) → I.perm = true)

theorem LegacyPerm.perm {P : Access → Prop} {I : ExecutionEnv}
    (legacy : LegacyPerm P I) : PermRel P I :=
  ⟨legacy.1, legacy.2.1, fun k h => False.elim (legacy.2.2.2.1 k h)⟩

end EvmBridge
