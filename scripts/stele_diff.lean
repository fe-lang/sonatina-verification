import SteleBridge.Checks
import SonatinaExamples.Stele

/-! Execute the pinned source interpreter and Cancun oracle on identical messages.
The test matrix names the source failure class before projecting it to a revert. -/

set_option autoImplicit false

open SteleBridge.Checks SteleBridge.Fixtures Sonatina

private def vaultCfg : Stele.Config :=
  { storageBackend := Stele.solidityStorageBackend vaultStorage
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := Stele.genSolidityConstructorDeployment [] }

private def fixture : Fixture → Stele.Config × Stele.ContractDecl × List Opcode
  | .truth => (truthConfig, truthContract, SonatinaExamples.Stele.Truth.artifact.val.code)
  | .pow => (powConfig, Pow.powContract, SonatinaExamples.Stele.Pow.artifact.val.code)
  | .reuse => (cConfig, Reuse.cContract, SonatinaExamples.Stele.Reuse.artifact.val.code)
  | .autoTruth => (truthConfig, truthContract, truthCode)
  | .checkedPow => (powConfig, checkedPow, checkedPowCode)
  | .vault => (vaultCfg, vault, vaultCode)
  | .spin => (truthConfig, spin, spinCode)

private def storage (σ : Ethereum.AccountMap) (owner : Ethereum.AccountAddress)
    (k : Nat := 0) : Option Nat :=
  (σ.get? owner).map fun a => (a.storage.getD (.ofNat k) ⟨0⟩).toNat

private def sourceOK (I : Ethereum.ExecutionEnv) (σ : Ethereum.AccountMap)
    (gas : Ethereum.UInt256) (cfg : Stele.Config) (decl : Stele.ContractDecl)
    (want : Expected) : Bool :=
  let (result, _) := Stele.Interp.steleExecRun 2048 (Stele.Interp.thetaOracle gas) ()
    cfg decl ∅ σ σ gas default I
  match want, result with
  | .returned data slot, .ran (.result (.returned _ evm vs)) (.abi tys) =>
    ABI.encodeReturnValues? tys (vs.getD []) == some ⟨data.toArray⟩ &&
      storage evm.accountMap I.codeOwner == some slot && evm.substate.logSeries.isEmpty
  | .balances data total count, .ran (.result (.returned _ evm vs)) (.abi tys) =>
    ABI.encodeReturnValues? tys (vs.getD []) == some ⟨data.toArray⟩ &&
      storage evm.accountMap I.codeOwner == some total &&
      storage evm.accountMap I.codeOwner 1 == some count && evm.substate.logSeries.isEmpty
  | .exhausted, .ran .outOfFuel _ => true
  | .noMatch, .ran (.result .noMatch) _
  | .decodingFailed, .ran (.result .decodingFailed) _
  | .reverted, .ran (.result .reverted) _
  | .staticViolation, .ran (.result .staticViolation) _ => true
  | _, _ => false

private def targetOK (I : Ethereum.ExecutionEnv) (σ : Ethereum.AccountMap)
    (gas : Ethereum.UInt256) (want : Expected) : Bool :=
  match want, Ethereum.EVM.Ξ σ σ gas default I with
  | .returned data slot, .ok (.success (σ', _, A) bytes) =>
    bytes == ⟨data.toArray⟩ && storage σ' I.codeOwner == some slot && A.logSeries.isEmpty
  | .balances data total count, .ok (.success (σ', _, A) bytes) =>
    bytes == ⟨data.toArray⟩ && storage σ' I.codeOwner == some total &&
      storage σ' I.codeOwner 1 == some count && A.logSeries.isEmpty
  | .exhausted, .error .OutOfGass => true
  | .noMatch, .ok (.revert _ bytes)
  | .decodingFailed, .ok (.revert _ bytes)
  | .reverted, .ok (.revert _ bytes) => bytes.size == 0
  | .staticViolation, .error .StaticModeViolation => true
  | _, _ => false

def main : IO Unit := do
  for c in cases, n in [:cases.length] do
    let (cfg, decl, code) := fixture c.fixture
    let I : Ethereum.ExecutionEnv := { (default : Ethereum.ExecutionEnv) with
      calldata := ⟨c.data.toArray⟩, code := ⟨(encode code).toArray⟩,
      weiValue := .ofNat c.value, perm := c.perm }
    let owner : Ethereum.Account := match c.fixture with
      | .vault => Ethereum.Account.updateStorage default ⟨0⟩ ⟨5⟩
      | _ => default
    let σ := (∅ : Ethereum.AccountMap).insert I.codeOwner owner
    let gas := Ethereum.UInt256.ofNat (match c.fixture with | .spin => 300 | _ => 100000)
    let details := s!"{decl.name}, case {n + 1}, calldata {c.data}, value {c.value}, perm {c.perm}"
    unless sourceOK I σ gas cfg decl c.expected do
      throw (IO.userError s!"Stele.Interp mismatch ({details})")
    unless targetOK I σ gas c.expected do
      throw (IO.userError s!"Cancun Ξ mismatch ({details})")
  IO.println s!"Stele.Interp ↔ compiled Cancun Ξ: {cases.length}/{cases.length} cases passed"
