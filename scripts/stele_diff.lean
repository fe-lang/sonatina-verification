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

private def guardStorage : Stele.StorageLayout := fun ref =>
  match ref.base, ref.steps with
  | "cells", [.mindex key] => some (.leaf (ERC20.erc20Uint256Loc
      (ERC20.erc20MappingSlot (Stele.keyValueToWord key) ⟨0⟩)))
  | _, _ => none

private def fixture : Fixture → Stele.Config × Stele.ContractDecl × List Opcode
  | .truth => (truthConfig, truthContract, SonatinaExamples.Stele.Truth.artifact.val.code)
  | .pow => (powConfig, Pow.powContract, SonatinaExamples.Stele.Pow.artifact.val.code)
  | .reuse => (cConfig, Reuse.cContract, SonatinaExamples.Stele.Reuse.artifact.val.code)
  | .autoTruth => (truthConfig, truthContract, truthCode)
  | .checkedPow => (powConfig, checkedPow, checkedPowCode)
  | .vault => (vaultCfg, vault, vaultCode)
  | .spin => (truthConfig, spin, spinCode)
  | .erc20 .. => (erc20Config, ERC20.erc20Contract, erc20Code)

private def account (l : Ledger) : Ethereum.Account :=
  let a := Ethereum.Account.updateStorage default ⟨2⟩ ⟨100⟩
  let b := a.updateStorage (ERC20.erc20BalanceOfSlot (.address 1)) (.ofNat l.holder)
  let c := b.updateStorage (ERC20.erc20BalanceOfSlot (.address 2)) (.ofNat l.recipient)
  c.updateStorage (ERC20.erc20AllowanceSlot (.address 1) (.address 3)) (.ofNat l.allowance)

private def ledgerOK (σ : Ethereum.AccountMap) (owner : Ethereum.AccountAddress)
    (l : Ledger) : Bool :=
  (σ.get? owner).map (·.storage.toList) == some (account l).storage.toList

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
  | .token word state _, .ran (.result (.returned _ evm vs)) (.abi tys) =>
    ABI.encodeReturnValues? tys (vs.getD []) == some (Ethereum.UInt256.ofNat word).toByteArray &&
      ledgerOK evm.accountMap I.codeOwner state
  | .signalled, .ran (.result (.returned _ evm vs)) (.abi tys) =>
    ABI.encodeReturnValues? tys (vs.getD []) == some ByteArray.empty &&
      (evm.accountMap.get? I.codeOwner).isNone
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
  | .token word state emitted, .ok (.success (σ', _, A) bytes) =>
    bytes == (Ethereum.UInt256.ofNat word).toByteArray && ledgerOK σ' I.codeOwner state &&
      A.logSeries == (if emitted then #[⟨I.codeOwner, #[], ByteArray.empty⟩] else #[])
  | .signalled, .ok (.success (σ', _, A) bytes) =>
    bytes.isEmpty && (σ'.get? I.codeOwner).isNone &&
      A.logSeries == #[⟨I.codeOwner, #[], ByteArray.empty⟩]
  | .exhausted, .error .OutOfGass => true
  | .noMatch, .ok (.revert _ bytes)
  | .decodingFailed, .ok (.revert _ bytes)
  | .reverted, .ok (.revert _ bytes) => bytes.size == 0
  | .staticViolation, .error .StaticModeViolation => true
  | _, _ => false

private def check (cfg : Stele.Config) (decl : Stele.ContractDecl) (I : Ethereum.ExecutionEnv)
    (σ : Ethereum.AccountMap) (gas : Ethereum.UInt256) (expected : Expected)
    (n : Nat) : IO Unit := do
  let details := s!"{decl.name}, case {n}, sender {I.sender.val}, calldata {I.calldata.data.toList}, value {I.weiValue.toNat}, perm {I.perm}"
  unless sourceOK I σ gas cfg decl expected do
    throw (IO.userError s!"Stele.Interp mismatch ({details})")
  unless targetOK I σ gas expected do
    throw (IO.userError s!"Cancun Ξ mismatch ({details})")

def main : IO Unit := do
  for c in cases, n in [:cases.length] do
    let (cfg, decl, code) := fixture c.fixture
    let sender : Ethereum.AccountAddress :=
      Fin.ofNat _ (match c.fixture with | .erc20 caller _ => caller | _ => 0)
    let I : Ethereum.ExecutionEnv := { (default : Ethereum.ExecutionEnv) with
      codeOwner := 100, sender, source := sender, calldata := ⟨c.data.toArray⟩, code := ⟨(encode code).toArray⟩,
      weiValue := .ofNat c.value, perm := c.perm }
    let owner : Ethereum.Account := match c.fixture with
      | .erc20 _ ledger => account ledger
      | .vault => Ethereum.Account.updateStorage default ⟨0⟩ ⟨5⟩
      | _ => default
    let σ := (∅ : Ethereum.AccountMap).insert I.codeOwner owner
    let gas := Ethereum.UInt256.ofNat (match c.fixture with | .spin => 300 | _ => 100000)
    check cfg decl I σ gas c.expected (n + 1)
  for (signal,arg,perm,expected) in guardCases, n in [:guardCases.length] do
    let decl := guardContract signal
    let name := if signal then "signal(uint256)" else "write(uint256)"
    let sel := (Ethereum.KEC name.toByteArray).extract 0 4
    let layout : SteleBridge.Layout := ⟨guardStorage,
      [sel.data.toList.foldl (fun n b => 256*n + b.toNat) 0]⟩
    let code ← IO.ofExcept (SteleBridge.compile layout decl)
    let cfg := {vaultCfg with storageBackend := Stele.solidityStorageBackend guardStorage}
    let I : Ethereum.ExecutionEnv := { (default : Ethereum.ExecutionEnv) with
      calldata := sel ++ (Ethereum.UInt256.ofNat arg).toByteArray, code := ⟨(encode code).toArray⟩,
      perm }
    let σ := if signal then ∅ else (∅ : Ethereum.AccountMap).insert I.codeOwner default
    check cfg decl I σ (.ofNat 100000) expected (cases.length + n + 1)
  let count := cases.length + guardCases.length
  IO.println s!"Stele.Interp ↔ compiled Cancun Ξ: {count}/{count} cases passed"
