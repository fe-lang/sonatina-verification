import SteleBridge.Constructor
import SteleBridge
import SteleBridge.Checks.Guard
import SteleBridge.Fixtures
import SteleBridge.ERC20
import Stele.Interp
import Backend.Evm.EvmCode

/-! # Negative ingestion checks and the differential execution matrix

The external driver in `scripts/stele_diff.lean` tests each case against both
`Stele.Interp` and Cancun execution of the emitted bytes. No interpreter run
serves as evidence for a refinement theorem. -/

set_option autoImplicit false
namespace SteleBridge.Checks
open Sonatina

theorem rejectAllocation : Ingest.expr (.newBytes (.intLit 32)) = .error "newBytes" := rfl

theorem rejectExternal : Ingest.stmt (.externalCall (.env .caller) "f" (.intLit 0) [] "r" true)
    = .error "unknown external method" := rfl

theorem rejectRawPayload :
    Ingest.stmt (.lowLevelCall (.env .caller) (.intLit 0) (.newBytes (.intLit 1)) "ok" "data" true) =
      .error "expected empty raw calldata" := rfl

theorem rejectStaticPayment :
    Admission.callIn {} [] .staticcall (.env .caller) (.intLit 1) =
      .error "nonzero static call payment" := rfl

theorem rejectMultiReturn :
    Ingest.stmt (.return [.intLit 0, .boolLit true]) = .error "multi-return" := rfl

theorem rejectUnchecked :
    admit Frontend.Stele.pow = .error "unchecked arithmetic or invalid range guard" := rfl

theorem rejectMissingProcedure :
    Admission.statements [.internalCall "missing" [.intLit 0] "result"] =
      .error "unknown internal procedure" := rfl

theorem rejectSelectorCollision :
    admit { Frontend.Stele.truth with
      transitions := Frontend.Stele.truth.transitions ++ Frontend.Stele.truth.transitions } =
      .error "duplicate selector" := rfl

theorem acceptBoolSlot :
    admit { Frontend.Stele.truth with storage := [⟨⟨"flag", .bool⟩, 0, [], ⟨5,1,by decide⟩⟩] } =
      .ok () := rfl

theorem rejectUnderGuard :
    Admission.checked (.inRange .uint256 (.binary .add (.binary .sub (.var "x") (.intLit 1))
      (.intLit 2))) = false := rfl

theorem acceptAffine :
    Admission.checked (.inRange .uint256 (.binary .add (.binary .mul (.var "x") (.intLit 2))
      (.intLit 1))) = true := rfl

/-- Initial and expected ERC20 storage. Addresses 1 and 2 hold tokens,
address 3 spends on behalf of 1. Total supply is always slot 2 = 100.
Adversarial states test arithmetic even on inconsistent supplies. -/
structure Ledger where
  holder : Nat
  recipient : Nat
  allowance : Nat

inductive Fixture where
  | truth | pow | reuse | autoTruth | checkedPow | vault | spin
  | erc20 (caller : Nat) (state : Ledger)

inductive Expected where
  | returned (data : Bytes) (slot : Nat)
  | balances (data : Bytes) (total count : Nat)
  | token (word : Nat) (state : Ledger) (emitted : Bool)
  | signalled
  | reverted | noMatch | decodingFailed | staticViolation | exhausted

structure Case where
  fixture : Fixture
  data : Bytes
  expected : Expected
  perm : Bool := true
  value : Nat := 0

/-- Run each transition from a fresh account, including self-transfers
whose second read must observe the debit and writes forbidden by STATICCALL. -/
def tokenCases : List Case :=
  let start : Ledger := ⟨100,0,40⟩
  let owner := Fixture.erc20 1 start
  let spender := Fixture.erc20 3 start
  let abi (id : Nat) (xs : List Nat) := beBytes 4 id ++ xs.flatMap (beBytes 32)
  let approve := abi 0x095ea7b3 [3,7]
  let transfer := fun dest n => abi 0xa9059cbb [dest,n]
  let transferFrom := fun dest n => abi 0x23b872dd [1,dest,n]
  let sent := Expected.token 1 ⟨93,7,40⟩ true
  let spent := Expected.token 1 ⟨93,7,33⟩ true
  [ ⟨owner, abi 0x18160ddd [], .token 100 start false, false, 0⟩,
    ⟨owner, abi 0x70a08231 [1], .token 100 start false, false, 0⟩,
    ⟨owner, abi 0xdd62ed3e [1,3], .token 40 start false, false, 0⟩,
    ⟨owner, abi 0xdd62ed3e [3,1], .token 0 start false, false, 0⟩,
    ⟨owner, approve, .token 1 ⟨100,0,7⟩ true, true, 0⟩,
    ⟨owner, approve, .staticViolation, false, 0⟩,
    ⟨owner, approve, .reverted, true, 1⟩,
    ⟨owner, transfer 2 7, sent, true, 0⟩,
    ⟨owner, transfer 1 7, .token 1 start true, true, 0⟩,
    ⟨owner, transfer 2 101, .reverted, true, 0⟩,
    ⟨.erc20 1 ⟨100,wordMod-1,40⟩, transfer 2 1, .reverted, true, 0⟩,
    ⟨owner, transfer 2 7, .reverted, true, 1⟩,
    ⟨owner, transfer 2 7, .staticViolation, false, 0⟩,
    ⟨owner, transfer 2 101, .reverted, false, 0⟩,
    ⟨owner, transfer 2 7 ++ [0xca,0xfe], sent, true, 0⟩,
    ⟨owner, (transfer 2 7).take 67, .decodingFailed, true, 0⟩,
    ⟨owner, (transfer 2 7).take 3, .noMatch, true, 0⟩,
    ⟨owner, transfer (Nat.pow 2 160) 7, .decodingFailed, true, 0⟩,
    ⟨spender, transferFrom 2 7, spent, true, 0⟩,
    ⟨spender, transferFrom 1 7, .token 1 ⟨100,0,33⟩ true, true, 0⟩,
    ⟨spender, transferFrom 2 41, .reverted, true, 0⟩,
    ⟨.erc20 3 ⟨5,0,40⟩, transferFrom 2 7, .reverted, true, 0⟩,
    ⟨spender, transferFrom 2 7, .staticViolation, false, 0⟩,
    ⟨spender, transferFrom 2 41, .reverted, false, 0⟩ ]

/-- Write computes n - 1 for its RHS and n + 1 for its key. Signal
evaluates the checked increment in its second argument with no storage.
Each arithmetic failure must revert before a static permission fault. -/
def guardContract (signal : Bool) : Stele.ContractDecl :=
  let key := ERC20.valueInUInt256 (.binary .add (.var "n") (.intLit 1))
  let rhs := ERC20.valueInUInt256 (.binary .sub (.var "n") (.intLit 1))
  let cell : Stele.StorageRef := ⟨"cells",[.mindex key]⟩
  let action : Stele.Stmt := if signal then .emit "Signal" [.var "n",key]
    else .assign .storage cell rhs
  { name := if signal then "Signal" else "Write"
    storage := if signal then [] else
      [{ name := "cells", ty := .mapping (.int ERC20.uint256Int) ERC20.uint256Storage }]
    ctor := { params := [], body := [] }
    transitions := [{ name := if signal then "signal" else "write"
                      params := [{name := "n", ty := ERC20.uint256}]
                      returnType := []
                      body := [action,.return []] }] }

def guardCases : List (Bool × Nat × Bool × Expected) :=
  [ (false,0,false,.reverted), (false,wordMod-1,false,.reverted),
    (false,2,false,.staticViolation), (true,wordMod-1,false,.reverted),
    (true,2,false,.staticViolation), (true,2,true,.signalled) ]

/-- The same input, value and permission bit are supplied to both engines.
Failures distinguish source dispatch, ABI, execution and static permission. -/
def cases : List Case :=
  let t := beBytes 4 0x9e9f51d2
  let p := beBytes 4 0x442b7ffb
  let f := beBytes 4 0xb3de648b
  let g := beBytes 4 0xe420264a
  let word := beBytes 32
  let short : Bytes := [0x9e,0x9f,0x51]
  let unknown := beBytes 4 123
  let incomplete := List.replicate 31 (0 : UInt8)
  let overflow := word (Nat.pow 2 255)
  let yes := Expected.returned (word 1) 0
  [ ⟨.truth, t, yes, true, 0⟩,
    ⟨.truth, t ++ [0xff], yes, false, 0⟩,
    ⟨.truth, t, .reverted, true, 1⟩,
    ⟨.truth, short, .noMatch, true, 0⟩,
    ⟨.truth, unknown, .noMatch, true, 0⟩,
    ⟨.pow, p ++ word 0, yes, true, 0⟩,
    ⟨.pow, p ++ word 5, .returned (word 32) 0, true, 0⟩,
    ⟨.pow, p ++ word 5 ++ [0xff], .returned (word 32) 0, false, 0⟩,
    ⟨.pow, p ++ word 255, .returned overflow 0, true, 0⟩,
    ⟨.pow, p ++ word 256, .reverted, true, 0⟩,
    ⟨.pow, p ++ word 5, .reverted, true, 1⟩,
    ⟨.pow, short, .noMatch, false, 0⟩,
    ⟨.pow, unknown ++ word 3, .noMatch, true, 0⟩,
    ⟨.pow, p ++ incomplete, .decodingFailed, true, 0⟩,
    ⟨.reuse, f ++ word 7, .returned (word 15) 0, true, 0⟩,
    ⟨.reuse, f ++ word 7 ++ [0xff], .returned (word 15) 0, false, 0⟩,
    ⟨.reuse, g ++ word 7, .returned [] 15, true, 0⟩,
    ⟨.reuse, g ++ word 7 ++ [0xff], .returned [] 15, true, 0⟩,
    ⟨.reuse, g ++ word 7, .staticViolation, false, 0⟩,
    ⟨.reuse, f ++ overflow, .reverted, true, 0⟩,
    ⟨.reuse, g ++ overflow, .reverted, true, 0⟩,
    ⟨.reuse, g ++ overflow, .reverted, false, 0⟩,
    ⟨.reuse, g ++ word 7, .reverted, true, 1⟩,
    ⟨.reuse, short, .noMatch, true, 0⟩,
    ⟨.reuse, unknown ++ word 7, .noMatch, true, 0⟩,
    ⟨.reuse, f ++ incomplete, .decodingFailed, false, 0⟩,
    ⟨.reuse, g ++ incomplete, .decodingFailed, true, 0⟩,
    ⟨.autoTruth, t, yes, true, 0⟩,
    ⟨.autoTruth, t ++ [0xff], yes, false, 0⟩,
    ⟨.autoTruth, short, .noMatch, true, 0⟩,
    ⟨.autoTruth, t, .reverted, true, 1⟩,
    ⟨.checkedPow, p ++ word 0, yes, true, 0⟩,
    ⟨.checkedPow, p ++ word 5 ++ [0xfe], .returned (word 32) 0, false, 0⟩,
    ⟨.checkedPow, p ++ word 255, .returned overflow 0, true, 0⟩,
    ⟨.checkedPow, p ++ word 256, .reverted, true, 0⟩,
    ⟨.checkedPow, p ++ incomplete, .decodingFailed, true, 0⟩,
    ⟨.spin, beBytes 4 0xf0acd7d5, .exhausted, true, 0⟩ ] ++
    -- Vault starts with total = 5 and count = 0. Two rounds take opposite branches.
    let deposit := beBytes 4 0xb6b55f25
    let step := beBytes 4 0x3a1cde75
    let get := beBytes 4 0x6d4ce63c
    [ ⟨.vault, deposit ++ word 9, .balances (word 14) 14 0, true, 0⟩,
      ⟨.vault, deposit ++ word 9, .staticViolation, false, 0⟩,
      ⟨.vault, deposit ++ word 9, .reverted, true, 1⟩,
      ⟨.vault, deposit ++ word (wordMod - 1), .reverted, true, 0⟩,
      ⟨.vault, deposit ++ word (wordMod - 1), .reverted, false, 0⟩,
      ⟨.vault, deposit ++ incomplete, .decodingFailed, true, 0⟩,
      ⟨.vault, get, .balances (word 5) 5 0, false, 0⟩,
      ⟨.vault, step ++ word 0, .balances [] 5 0, false, 0⟩,
      ⟨.vault, step ++ word 1, .balances [] 7 1, true, 0⟩,
      ⟨.vault, step ++ word 2, .balances [] 8 2, true, 0⟩,
      ⟨.vault, step ++ word 2, .staticViolation, false, 0⟩ ] ++ tokenCases

end SteleBridge.Checks
