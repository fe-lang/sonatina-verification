import SteleBridge.Checks
import SteleBridgeAuto.Checks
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

namespace Deployment
open Ethereum Ethereum.EVM SteleBridge.Auto

private def peak (valid : Array UInt256) : Nat → State → Nat → IO Nat
  | 0, _, _ => throw (IO.userError "initcode step count exceeded gas")
  | n+1, s, high => do
    let high := max high s.machineState.stack.length
    match Xstep valid s with
    | .ok (next, none) => peak valid n next high
    | .ok (next, some _) => return max high next.machineState.stack.length
    | .error err => throw (IO.userError s!"deployment trace raised {repr err}")

private def budget := UInt256.ofNat 100000

private def trace (σ : AccountMap) (I : ExecutionEnv) : IO Nat :=
  peak (D_J I.code 0) (budget.toNat + 1)
    { (default : State) with
      accountMap := σ, σ₀ := σ,
      executionEnv := I, machineState.gasAvailable := .ofUInt256 budget } 0

private def cells (I : ExecutionEnv) (σ : AccountMap) :=
  (σ.get? I.codeOwner).map (·.storage.toList)

/-- Use the actual output of the Cancun deployment as code. The Stele
interpreter restarts with the immutable store of its constructor run. -/
private def post (cfg : Stele.Config) (decl : Stele.ContractDecl) (imms : Stele.Store)
    (σ : AccountMap) (I : ExecutionEnv) (id : Nat) (args : List Nat)
    (expected : Option Nat) (log : Bool) : IO Unit := do
  let data := Sonatina.beBytes 4 id ++ args.flatMap (Sonatina.beBytes 32)
  let I := { I with calldata := ⟨data.toArray⟩ }
  let name := s!"{decl.name} selector {id}"
  let high ← trace σ I
  let (ref,_) := Stele.Interp.steleExecRun 2048 (Stele.Interp.thetaOracle budget) ()
    cfg decl (Stele.restrictImmutables decl imms) σ σ budget default I
  let remain ← match ref, Ξ σ σ budget default I, expected with
    | .ran (.result (.returned _ st vs)) (.abi tys),
      .ok (.success (σ',gas,A) bytes), some want => do
      unless ABI.encodeReturnValues? tys (vs.getD []) == some bytes &&
          bytes == (UInt256.ofNat want).toByteArray && cells I σ' == cells I st.accountMap &&
          A.logSeries == (if log then #[⟨I.codeOwner,#[],.empty⟩] else #[]) do
        throw (IO.userError s!"deployed data, state, or event mismatch ({name})")
      pure gas
    | .ran (.result .noMatch) _, .ok (.revert gas bytes), none => do
      unless bytes.isEmpty do throw (IO.userError s!"nonempty deployed revert ({name})")
      pure gas
    | _, _, _ => throw (IO.userError s!"post-deployment mismatch ({name})")
  IO.println s!"  {name}, runtime peak {high}, gas {budget.toNat - remain.toNat}"

private def run (cfg : Stele.Config) (decl : Stele.ContractDecl) (obj : SteleBridge.Creation.Output)
    (args : List Stele.Value) (calls : List (Nat × List Nat × Option Nat × Bool))
    (event := false) (early := false) : IO (ByteArray × Stele.Store × AccountMap) := do
  let init := obj.initcode
  let runtime := fun imms : Stele.Store => EvmBridge.codeBytes (resolveCode
    { CallData.basic 0 0 [] (fun _ => 0) with
      imm := fun n => (Reasoning.Immutables.wordsOf imms n).toNat } obj.runtime)
  let some image := cfg.selfDeployment init args
    | throw (IO.userError s!"constructor ABI rejected {decl.name}")
  let I : ExecutionEnv := { (default : ExecutionEnv) with
      codeOwner := 100,
      sender := 1, source := 1, code := image, perm := true }
  let σ := (∅ : AccountMap).insert I.codeOwner default
  let high ← trace σ I
  let some (.result (.returned frame e result),_) :=
      Stele.Interp.steleCtorExecRun 2048 (Stele.Interp.thetaOracle budget) ()
        cfg decl args σ σ budget default I
    | throw (IO.userError s!"Stele constructor failed ({decl.name})")
  let .ok (.success (σ',gas,A) bytes) := Ξ σ σ budget default I
    | throw (IO.userError s!"Cancun deployment failed ({decl.name})")
  unless result.isSome == early && (result.getD []).isEmpty do
    throw (IO.userError s!"unexpected constructor return ({decl.name})")
  unless bytes == runtime frame.immutables && cells I σ' == cells I e.accountMap &&
      A.logSeries == (if event then #[⟨I.codeOwner,#[],.empty⟩] else #[]) do
    throw (IO.userError s!"deployment image, state, or event mismatch ({decl.name})")
  IO.println s!"{decl.name} init {init.size} B + {image.size-init.size} B ABI, runtime {bytes.size} B, init peak {high}, gas {budget.toNat-gas.toNat}"
  for (id,params,want,log) in calls do
    post cfg decl frame.immutables σ' { I with code := bytes } id params want log
  return (bytes, frame.immutables, σ')

private def rejectValue (cfg : Stele.Config) (decl : Stele.ContractDecl) (init : ByteArray)
    (args : List Stele.Value) : IO Unit := do
  let some image := cfg.selfDeployment init args
    | throw (IO.userError s!"constructor ABI rejected {decl.name}")
  let I : ExecutionEnv := { (default : ExecutionEnv) with
    codeOwner := 100, sender := 1, source := 1, code := image, perm := true, weiValue := ⟨1⟩ }
  let σ := (∅ : AccountMap).insert I.codeOwner default
  let some (.result .reverted,_) :=
      Stele.Interp.steleCtorExecRun 2048 (Stele.Interp.thetaOracle budget) ()
        cfg decl args σ σ budget default I
    | throw (IO.userError s!"Stele expected nonpayable revert ({decl.name})")
  let .ok (.revert gas data) := Ξ σ σ budget default I
    | throw (IO.userError s!"Cancun expected nonpayable revert ({decl.name})")
  unless data.isEmpty do throw (IO.userError "nonempty constructor revert")
  IO.println s!"{decl.name} nonpayable constructor, gas {budget.toNat-gas.toNat}"

private inductive Result where
  | ok (word : Option Nat)
  | reverted
  | forbidden

private structure Invocation where
  cfg : Stele.Config
  contract : Stele.ContractDecl
  runtime : ByteArray
  sender : Nat
  time : Nat := 0
  value : Nat := 0
  writable : Bool := true

/-- Restart both oracles from the same transaction snapshot. Compare the
entire account map, including balances and state modified by callbacks. -/
private def invoke (q : Invocation) (σ : AccountMap) (name : String) (selector : Nat)
    (args : List Nat) (expect : Result) (imms : Stele.Store := ∅) (depth : Fin 1025 := 0) : IO AccountMap := do
  let data := Sonatina.beBytes 4 selector ++ args.flatMap (Sonatina.beBytes 32)
  let I : ExecutionEnv := { (default : ExecutionEnv) with
    codeOwner := 100, sender := .ofNat q.sender, source := .ofNat q.sender,
    depth := depth, weiValue := .ofNat q.value, code := q.runtime, perm := q.writable,
    header.timestamp := q.time, calldata := ⟨data.toArray⟩ }
  let (ref,_) := Stele.Interp.steleExecRun 2048 (Stele.Interp.thetaOracle budget) ()
    q.cfg q.contract (Stele.restrictImmutables q.contract imms) σ σ budget default I
  let (next,remain) ← match ref, Ξ σ σ budget default I, expect with
    | .ran (.result (.returned _ st vs)) (.abi tys), .ok (.success (σ',gas,_) bs), .ok word => do
      unless ABI.encodeReturnValues? tys (vs.getD []) == some bs &&
          bs == word.elim ByteArray.empty (fun n => (UInt256.ofNat n).toByteArray) &&
          σ'.toList == st.accountMap.toList do
        throw (IO.userError s!"{name} return or account mismatch")
      pure (σ',gas)
    | .ran (.result .reverted) _, .ok (.revert gas _), .reverted => pure (σ,gas)
    | .ran (.result .staticViolation) _, .error .StaticModeViolation, .forbidden => do
      IO.println s!"  {name}, static violation"
      return σ
    | _, _, _ => throw (IO.userError s!"{name} external frame mismatch")
  let high ← trace σ I
  IO.println s!"  {name}, runtime peak {high}, gas {budget.toNat - remain.toNat}"
  return next

private def messages : IO Unit := do
  let .ok power := SteleBridge.Creation.build checkedPowLayout checkedPow
    | throw (IO.userError "checked Pow creation rejected")
  let (pow,_,_) ← run powConfig checkedPow power [] []
  let (caller,_,cs) ← run callerConfig Caller.callerContract callerImage [] []
  let q : Invocation := ⟨callerConfig,Caller.callerContract,caller,20,0,0,true⟩
  let callee := { (default : Account) with code := pow }
  let σ := cs.insert 200 callee
  let done ← invoke q σ "Caller.run" 0x381fd190 [200,5] (.ok none)
  unless storage done 100 == some 32 do throw (IO.userError "Pow result missing")
  let _ ← invoke q σ "call depth limit" 0x381fd190 [200,5] .reverted (depth := 1024)
  let _ ← invoke q σ "callee revert" 0x381fd190 [200,256] .reverted
  let _ ← invoke q (σ.insert 200 default) "empty return" 0x381fd190 [200,5] .reverted
  let _ ← invoke {q with writable := false} σ "static run" 0x381fd190 [200,5] .forbidden
  let (auction,_,s) ← run simpleAuctionConfig SimpleAuction.simpleAuctionContract
    auctionImage [.int 12,.address 22] []
  let a : Invocation := ⟨simpleAuctionConfig,SimpleAuction.simpleAuctionContract,auction,20,0,0,true⟩
  -- Ξ starts after the transaction has credited the payment to the owner.
  let credit := fun (σ : AccountMap) (v : Nat) =>
    let acc := (σ.get? 100).getD default
    σ.insert 100 {acc with balance := .ofNat (acc.balance.toNat + v)}
  let first ← invoke {a with value := 7} (credit s 7) "bid" 0x1998aeef [] (.ok none)
  let second ← invoke {a with value := 11,sender := 21} (credit first 11) "outbid" 0x1998aeef [] (.ok none)
  for (name,sel,want) in [("beneficiary",0x38af3eed,22),("end time",0x4b449cba,12),
      ("highest bidder",0x91f90157,21),("highest bid",0xd57bde79,11)] do
    let _ ← invoke {a with writable := false} second name sel [] (.ok (some want))
  let _ ← invoke {a with writable := false} second "static withdrawal" 0x3ccfd60b [] .forbidden
  -- A reverting contract receives no refund. Its pending credit must survive.
  let receiver := { (default : Account) with code := pow }
  let failed ← invoke a (second.insert 20 receiver) "failed refund" 0x3ccfd60b [] (.ok (some 0))
  unless cells { (default : ExecutionEnv) with codeOwner := 100 } failed ==
      cells { (default : ExecutionEnv) with codeOwner := 100 } second do
    throw (IO.userError "failed refund lost credit")
  let paid ← invoke a (failed.insert 20 default) "withdraw" 0x3ccfd60b [] (.ok (some 1))
  let endCall := {a with time := 13}
  let _ ← invoke endCall (paid.insert 22 receiver) "failed auctionEnd" 0x2a24f46c [] .reverted
  let done ← invoke endCall paid "auctionEnd" 0x2a24f46c [] (.ok none)
  unless (done.get? 20).map (·.balance.toNat) == some 7 &&
    (done.get? 22).map (·.balance.toNat) == some 11 && storage done 100 5 == some 1 do
    throw (IO.userError "auction settlement mismatch")
  let _ ← invoke endCall done "repeated auctionEnd" 0x2a24f46c [] .reverted


private def controlConfig : Stele.Config :=
  { storageBackend := Stele.solidityStorageBackend Control.layout.storage
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := Stele.genSolidityConstructorDeployment Control.contract.ctor.params }

private theorem controlConfig_eq : controlConfig = Control.config := rfl

private def checkModes : IO Unit := do
  let (runtime,imms,σ) ← run controlConfig Control.contract Control.image []
    [(0x29e99f07,[0],some 1,false), (0x29e99f07,[2],some 1,false),
     (0x29e99f07,[3],some 3,false), (0x29e99f07,[9],some 6,false)] (early := true)
  let q : Invocation := ⟨controlConfig,Control.contract,runtime,200,0,0,true⟩
  let funded := σ.insert 100 { (σ.get? 100).getD default with balance := .ofNat 9 }
  let ownerOnly := funded.insert 200 default
  let _ ← invoke q ownerOnly "Control.modes, value transfer" 0x87fa72e1 [5] (.ok (some 5)) imms
  let _ ← invoke q ownerOnly "Control.modes, insufficient funds" 0x87fa72e1 [10] .reverted imms
  let staticFrame := { q with writable := false }
  let _ ← invoke staticFrame ownerOnly "Control.modes, static" 0x87fa72e1 [0] (.ok (some 0)) imms
  let _ ← invoke staticFrame ownerOnly "Control.modes, static value transfer" 0x87fa72e1 [1] .forbidden imms

private def earlyConfig : Stele.Config :=
  { storageBackend := Stele.solidityStorageBackend Early.layout.storage
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := Stele.genSolidityConstructorDeployment Early.contract.ctor.params }

private theorem earlyConfig_eq : earlyConfig = Early.config := rfl

def checkAll : IO Unit := do
  checkModes
  messages
  for flag in [true,false] do
    let _ ← run earlyConfig Early.contract Early.image [.bool flag]
      [(0x59e02dd7,[],some (if flag then 1 else 99),false)] (early := flag)
  let _ ← run ctorTruthConfig CtorTruth.contract ctorTruthImage []
    [(0x9e9f51d2,[],some 1,false)]
  let _ ← run ctorStoreConfig CtorStore.contract ctorStoreImage [.int 77]
    [(0,[],none,false)]
  for flag in [true,false] do
    let scale := if flag then 5 else 0
    let _ ← run TinyImmutable.config TinyImmutable.contract tinyImmutableImage [.address 1,.int 5,.bool flag]
      [(0x8da5cb5b,[],some 1,false),
       (0xf51e181a,[],some scale,false),
       (0xed1bd76c,[7],some (7*scale),false),
       (0xed1bd76c,[2^255],some (if flag then 2^255 else 0),false)]
  let _ ← run erc20Config ERC20.erc20Contract erc20Image [.int 100]
    [(0x18160ddd,[],some 100,false),(0x70a08231,[1],some 100,false),
     (0xa9059cbb,[2,7],some 1,true)] true
  rejectValue TinyImmutable.config TinyImmutable.contract tinyImmutableImage.initcode [.address 1,.int 5,.bool false]
  rejectValue erc20Config ERC20.erc20Contract erc20Image.initcode [.int 100]

end Deployment

namespace SteleBridge.Extended
open Stele

private def query : Config :=
  { storageBackend := solidityStorageBackend layout.storage
    transientBackend := solidityTransientStorageBackend layout.transient
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

private theorem query_eq : query = config := rfl

private def expectedAccounts (owner : Bool) (word total : Nat) : Ethereum.AccountMap :=
  let account := (Ethereum.Account.updateStorage default ⟨0⟩ (.ofNat total)).updateTransientStorage
    ⟨0⟩ (.ofNat word)
  if owner then (∅ : Ethereum.AccountMap).insert 100 account else ∅

private def storageOK (p : Probe) (word total : Nat) (σ : Ethereum.AccountMap) : Bool :=
  let look := fun (accounts : Ethereum.AccountMap) => (accounts.get? 100).map fun a =>
    (a.storage.toList, a.tstorage.toList)
  look σ == look (expectedAccounts p.owner word total)

def check : IO Unit := do
  for n in ([0,1,4] : List Nat) do
    let (code,imms,σ) ← Deployment.run query contract image [.int n]
      [(0x59e02dd7,[],some 0,false)]
    let mask := (Reasoning.Immutables.wordsOf imms "mask").toNat
    unless mask == (if n == 0 then 0 else 3) && storage σ 100 == some n do
      throw (IO.userError "incorrect persistent count or patched mask")
    checkMessages code imms mask
where
 checkMessages (code : ByteArray) (imms : Stele.Store) (mask : Nat) : IO Unit := do
  let gas := Ethereum.UInt256.ofNat 100000
  for p in probes do
    let I := { (default : Ethereum.ExecutionEnv) with
      codeOwner := 100, calldata := ⟨p.data.toArray⟩, perm := p.perm,
      code }
    let σ := expectedAccounts p.owner 77 91
    let (source, _) := Interp.steleExecRun 2048 (Interp.thetaOracle gas) ()
      query contract imms σ σ gas default I
    -- Pinned EVMLean executes AccountMap.get! on a missing owner in
    -- SLOAD and SSTORE pricing. Its logical default is covered by the
    -- account theorem. Exercise the same image here without that panic.
    if !p.owner && p.data.take 4 == beBytes 4 0x29e99f07 then
      let cd := { CallData.basic 0 0 p.data (fun _ => 0) with
        present := false, imm := fun name => (Reasoning.Immutables.wordsOf imms name).toNat }
      let program := resolveCode cd image.runtime
      let some (_, .returned [] st [_] tr _) := Sonatina.Machine.run cd program 1024
          ⟨0,[],World.entry fun _ => 0⟩
        | throw (IO.userError "absent-owner execution failed")
      let .ran (.result (.returned _ state vs)) (.abi tys) := source
        | throw (IO.userError "absent-owner source failed")
      unless EvmBridge.codeBytes program == code && st 0 == 0 && tr 0 == 0 &&
          storageOK p 0 0 state.accountMap && ABI.encodeReturnValues? tys (vs.getD []) == some .empty do
        throw (IO.userError "absent-owner write changed storage or returned unexpected data")
      IO.println "  absent-owner writes preserved both empty maps (Machine.run)"
      continue
    match p.expect, source, Ethereum.EVM.Ξ σ σ gas default I with
    | .success data slot, .ran (.result (.returned _ state vs)) (.abi tys),
      .ok (.success (target,g,A) bytes) =>
      let wrote := p.data.take 4 == beBytes 4 0x29e99f07
      let total := if wrote then 91 ^^^ slot else 91
      let word := if wrote then mask ^^^ slot else slot
      let logs : Array Ethereum.LogEntry := if wrote then #[⟨I.codeOwner,#[],ByteArray.empty⟩] else #[]
      unless bytes == ⟨data.toArray⟩ && ABI.encodeReturnValues? tys (vs.getD []) == some bytes &&
          storageOK p word total state.accountMap && storageOK p word total target && A.logSeries == logs do
        throw (IO.userError s!"TransientProbe {p.label} returned unexpected data or state")
      let high ← Deployment.trace σ I
      IO.println s!"  {p.label} peak {high}, gas {gas.toNat - g.toNat}"
    | .fail, .ran (.result .reverted) _, .ok (.revert g bytes)
    | .decode, .ran (.result .decodingFailed) _, .ok (.revert g bytes) =>
      unless bytes.isEmpty do throw (IO.userError s!"Unexpected {p.label} revert data")
      IO.println s!"  {p.label} revert gas {gas.toNat - g.toNat}"
    | .forbidden, .ran (.result .staticViolation) _, .error .StaticModeViolation =>
      IO.println s!"  {p.label} violation"
    | _, _, _ => throw (IO.userError s!"TransientProbe {p.label} outcome mismatch")

end SteleBridge.Extended

/-- A sequence of checked calls shares each trailing continuation.
Measure assembled bytes so the regression includes the actual jump layout. -/
private def checkedBytes (count : Nat) : Option Nat := do
  let request := Frontend.Stele.Stmt.checked true (.env .caller) (.intLit 0)
    "quote" [] "x" "e" [] []
  let d ← (Frontend.Stele.elaborateExtended {name := "Linear", external := [⟨"quote",42,[]⟩],transitions := [{
    name := "main", selector := 777, params := [], returnType := some .uint256
    body := List.replicate count request ++ [.return [.intLit 7]]}]}).toOption
  let a ← ((SteleBridge.Static.target []).prepare d).toOption
  return (encode a.val.code).length

def main : IO Unit := do
  let sizes := [1,2,3,4].map checkedBytes
  unless sizes == [some 232, some 393, some 554, some 715] do
    throw (IO.userError s!"Sequential try/catch size mismatch: {repr sizes}")
  IO.println "Sequential try/catch: 232 / 393 / 554 / 715 B (+161 B per continuation)"
  Deployment.checkAll
  SteleBridge.Extended.check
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
      [sel.data.toList.foldl (fun n b => 256*n + b.toNat) 0],fun _ => none,[]⟩
    let code ← IO.ofExcept (SteleBridge.compile layout decl)
    let cfg := {vaultCfg with storageBackend := Stele.solidityStorageBackend guardStorage}
    let I : Ethereum.ExecutionEnv := { (default : Ethereum.ExecutionEnv) with
      calldata := sel ++ (Ethereum.UInt256.ofNat arg).toByteArray, code := ⟨(encode code).toArray⟩,
      perm }
    let σ := if signal then ∅ else (∅ : Ethereum.AccountMap).insert I.codeOwner default
    check cfg decl I σ (.ofNat 100000) expected (cases.length + n + 1)
  let count := cases.length + guardCases.length
  IO.println s!"Stele.Interp ↔ compiled Cancun Ξ: {count}/{count} cases passed"
