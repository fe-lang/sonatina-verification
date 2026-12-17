import SteleBridge
import SteleBridge.Fixtures
import Stele.Interp
import Backend.Evm.EvmCode

/-! # Negative ingestion checks and the differential execution matrix

The external driver in `scripts/stele_diff.lean` tests each case against both
`Stele.Interp` and Cancun execution of the emitted bytes. No interpreter run
serves as evidence for a refinement theorem. -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Checks
open Sonatina

theorem rejectAllocation : Ingest.expr (.newBytes (.intLit 32)) = .error "newBytes" := rfl

theorem rejectExternal : Ingest.stmt (.externalCall (.env .caller) "f" (.intLit 0) [] "r" true)
    = .error "externalCall" := rfl

theorem rejectMultiReturn :
    Ingest.stmt (.return [.intLit 0, .boolLit true]) = .error "multi-return" := rfl

theorem rejectUnchecked :
    admit Frontend.Stele.pow = .error "unchecked arithmetic or invalid range guard" := rfl

theorem rejectInternal :
    admit Frontend.Stele.reuse = .error "internal call requires shared dispatcher" := rfl

theorem rejectSelectorCollision :
    admit { Frontend.Stele.truth with
      transitions := Frontend.Stele.truth.transitions ++ Frontend.Stele.truth.transitions } =
      .error "duplicate selector" := rfl

theorem rejectBoolSlot :
    admit { Frontend.Stele.truth with storage := [⟨⟨"flag", .bool⟩, 0⟩] } =
      .error "automatic certification requires uint256 storage" := rfl

theorem rejectUnderGuard :
    Admission.checked (.inRange .uint256 (.binary .add (.binary .sub (.var "x") (.intLit 1))
      (.intLit 2))) = false := rfl

theorem acceptAffine :
    Admission.checked (.inRange .uint256 (.binary .add (.binary .mul (.var "x") (.intLit 2))
      (.intLit 1))) = true := rfl

inductive Fixture where
  | truth | pow | reuse | autoTruth | checkedPow | vault | spin

inductive Expected where
  | returned (data : Bytes) (slot : Nat)
  | balances (data : Bytes) (total count : Nat)
  | reverted | noMatch | decodingFailed | staticViolation | exhausted

structure Case where
  fixture : Fixture
  data : Bytes
  expected : Expected
  perm : Bool := true
  value : Nat := 0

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
      ⟨.vault, step ++ word 2, .staticViolation, false, 0⟩ ]

end SteleBridge.Checks
