import EvmBridge.Accounts

/-! Every step transports the same frame invariant. Only the account observation
varies. A caller that provides normalized persistent reads alone cannot authorize
transient reads or balance queries. Exact observations include explicit zeros. -/
namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM
open Ethereum.UInt256 (ofNat)

inductive Observation where
  | words
  | slots
  | account

/-- Invariant parameters shared by the one-step and multi-step simulations.
The parameters keep the oracle's classical map implementation out of the
generated projections. -/
structure FrameContext (Accounts Logs : Type) where
  view : Observation
  cd : CallData
  code : List Opcode
  allowed : Access → Prop
  initial : Accounts
  logs : Logs

noncomputable abbrev FrameCtx := FrameContext AccountMap LogSeries

/-- The arguments of Cancun Ξ in invocation order. -/
structure OracleInputs (Accounts Gas Journal Env : Type) where
  σ : Accounts
  σ₀ : Accounts
  gas : Gas
  A : Journal
  I : Env

noncomputable abbrev OracleEntry := OracleInputs AccountMap UInt256 Substate ExecutionEnv

noncomputable abbrev OracleEntry.result (x : OracleEntry) := Ξ x.σ x.σ₀ x.gas x.A x.I

/-- Code identity, addressability and the interpretation of environment reads
for an executable prefix with an optional deployment suffix. -/
def OracleEntry.Loaded (x : OracleEntry) (cd : CallData) (code : List Opcode)
    (suffix : Sonatina.Bytes := []) : Prop :=
  (encode code).length < wordMod ∧ x.I.code = image code suffix ∧ EnvRel cd x.I suffix

def BalanceRel (cd : CallData) (owner : AccountAddress) (σ : AccountMap) : Prop :=
  (σ.get? owner).elim ⟨0⟩ (·.balance) = ofNat cd.selfbalance

def AccountRel (view : Observation) (cd : CallData) (allowed : Access → Prop)
    (initial : AccountMap) (owner : AccountAddress) (st tr : Sonatina.Storage) (σ : AccountMap) : Prop :=
  match view with
  | .words => cd.present = true ∧ NoAux allowed ∧ StorageRel owner st σ ∧ Others owner initial σ
  | .slots => cd.present = true ∧ NoAux allowed ∧ ExactStorage owner initial st σ
  | .account => ExactAccount owner initial cd.present st tr σ ∧ BalanceRel cd owner initial

namespace AccountRel

variable {view : Observation} {cd : CallData} {P : Access → Prop}
  {σ τ : AccountMap} {owner : AccountAddress} {st tr : Sonatina.Storage}

theorem read (h : AccountRel view cd P σ owner st tr τ) (k : Nat) (small : k < wordMod) :
    (τ.get? owner).option ⟨0⟩ (fun a => a.storage.getD (ofNat k) ⟨0⟩) = ofNat (st k) := by
  have use (sr : StorageRel owner st τ) :
      (τ.get? owner).option ⟨0⟩ (fun a => a.storage.getD (ofNat k) ⟨0⟩) = ofNat (st k) := by
    obtain ⟨a, he, slots⟩ := sr
    rw [he]; exact slots k small
  cases view with
  | account => exact h.1.read k small
  | words => exact use h.2.2.1
  | slots => exact use h.2.2.toStorageRel

theorem readTransient (h : AccountRel view cd P σ owner st tr τ) (auth : ∃ i, P (.tload i))
    (k : Nat) (small : k < wordMod) :
    (τ.get? owner).option ⟨0⟩ (fun a => a.tstorage.getD (ofNat k) ⟨0⟩) = ofNat (tr k) := by
  cases view with
  | account => exact h.1.readTransient k small
  | words | slots => exact (h.2.1.1 _ auth.choose_spec).elim

theorem balance (h : AccountRel view cd P σ owner st tr τ) (auth : P .selfbalance) :
    BalanceRel cd owner τ := by
  cases view with
  | account => exact h.1.balance.trans h.2
  | words | slots => exact (h.2.1.2.2 auth).elim

theorem writeTransient (h : AccountRel view cd P σ owner st tr τ) (k v : Nat)
    (auth : P (.tstore (wrap256 k))) :
    AccountRel view cd P σ owner st (if cd.present then Machine.store tr k v else tr)
      ((τ.get? owner).option τ (fun a => τ.insert owner (a.updateTransientStorage (ofNat k) (ofNat v)))) := by
  cases view with
  | account => exact ⟨h.1.writeTransient k v, h.2⟩
  | words | slots => exact (h.2.1.2.1 _ auth).elim

end AccountRel

/-- Current account fields can differ from entry after re-entrancy. -/
def current (cd : CallData) (w : World) : CallData :=
  {cd with present := w.present cd, selfbalance := w.balance cd}

theorem current_idle {w : World} (h : w.Idle) (cd : CallData) : current cd w = cd := by
  rw [current,h.present,h.balance]

/-- Exact journal equality for closed frames. Recursive messages have
independent logs that are outside the scalar observation. -/
def Journal (owner : AccountAddress) (initial : Option LogSeries) (logs : List Sonatina.Log)
    (sub : Substate) : Prop :=
  ∀ start, initial = some start → LogsRel owner start logs sub

theorem Journal.exact {owner : AccountAddress} {start : LogSeries} {logs : List Sonatina.Log}
    {sub : Substate} (h : Journal owner (some start) logs sub) : LogsRel owner start logs sub :=
  h start rfl

def WorldSim (view : Observation) (cd : CallData) (allowed : Access → Prop)
    (σ : AccountMap) (init : Option LogSeries) (code : List Opcode) (s : State) (g : Nat)
    (t : Sonatina.Step) : Prop :=
  (s.machineState.gasAvailable.toNat < g ∧
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
  ∃ s' h δ, Xstep (D_J s.executionEnv.code 0) s = .ok (s', h) ∧
    δ ≤ g ∧ s'.machineState.gasAvailable.toNat + δ = s.machineState.gasAvailable.toNat ∧
    s'.executionEnv = s.executionEnv ∧
    match t with
    | .next n => h = none ∧ 0 < δ ∧ g ≤ 22100 * δ ∧ StateRel code n s' cd.codeTail ∧
        AccountRel view cd allowed σ s.executionEnv.codeOwner n.world.storage n.world.transient s'.accountMap ∧
        Journal s.executionEnv.codeOwner init n.world.logs s'.substate
    | .halt o => h = some (output o) ∧
        match o with
        | .returned _ st logs tr _ => AccountRel view cd allowed σ s.executionEnv.codeOwner st tr s'.accountMap ∧
            Journal s.executionEnv.codeOwner init logs s'.substate
        | .reverted _ => True

end EvmBridge
