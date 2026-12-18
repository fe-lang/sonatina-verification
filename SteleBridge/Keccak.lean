import Ethereum.SpongeHash.Keccak256
import Mathlib.Tactic.Basic

/-! # Kernel reduction for short selector signatures

Use the fixed lane layout for one padded block. The round equation checks
every rotation and destination against the pinned permutation on arbitrary
lane values. No oracle computation enters the kernel as an axiom. -/

namespace SteleBridge.Selector
open Ethereum.Keccak256
open private roundConstants absorb finalBlock absorbBlock encodeDigest decodeLane rotateLeft
  from Ethereum.SpongeHash.Keccak256

private structure Lanes where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  a4 : UInt64
  a5 : UInt64
  a6 : UInt64
  a7 : UInt64
  a8 : UInt64
  a9 : UInt64
  a10 : UInt64
  a11 : UInt64
  a12 : UInt64
  a13 : UInt64
  a14 : UInt64
  a15 : UInt64
  a16 : UInt64
  a17 : UInt64
  a18 : UInt64
  a19 : UInt64
  a20 : UInt64
  a21 : UInt64
  a22 : UInt64
  a23 : UInt64
  a24 : UInt64

private def vector (s : Lanes) : State :=
  ⟨#[s.a0, s.a1, s.a2, s.a3, s.a4,
     s.a5, s.a6, s.a7, s.a8, s.a9,
     s.a10, s.a11, s.a12, s.a13, s.a14,
     s.a15, s.a16, s.a17, s.a18, s.a19,
     s.a20, s.a21, s.a22, s.a23, s.a24], rfl⟩

private noncomputable def roundLanes (s : Lanes) (c : UInt64) : Lanes :=
  let t0 := s.a0 ^^^ s.a5 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let t1 := s.a1 ^^^ s.a6 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let t2 := s.a2 ^^^ s.a7 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let t3 := s.a3 ^^^ s.a8 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let t4 := s.a4 ^^^ s.a9 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := t4 ^^^ rotateLeft t1 1
  let d1 := t0 ^^^ rotateLeft t2 1
  let d2 := t1 ^^^ rotateLeft t3 1
  let d3 := t2 ^^^ rotateLeft t4 1
  let d4 := t3 ^^^ rotateLeft t0 1
  let b0 := rotateLeft (s.a0 ^^^ d0) 0
  let b10 := rotateLeft (s.a1 ^^^ d1) 1
  let b20 := rotateLeft (s.a2 ^^^ d2) 62
  let b5 := rotateLeft (s.a3 ^^^ d3) 28
  let b15 := rotateLeft (s.a4 ^^^ d4) 27
  let b16 := rotateLeft (s.a5 ^^^ d0) 36
  let b1 := rotateLeft (s.a6 ^^^ d1) 44
  let b11 := rotateLeft (s.a7 ^^^ d2) 6
  let b21 := rotateLeft (s.a8 ^^^ d3) 55
  let b6 := rotateLeft (s.a9 ^^^ d4) 20
  let b7 := rotateLeft (s.a10 ^^^ d0) 3
  let b17 := rotateLeft (s.a11 ^^^ d1) 10
  let b2 := rotateLeft (s.a12 ^^^ d2) 43
  let b12 := rotateLeft (s.a13 ^^^ d3) 25
  let b22 := rotateLeft (s.a14 ^^^ d4) 39
  let b23 := rotateLeft (s.a15 ^^^ d0) 41
  let b8 := rotateLeft (s.a16 ^^^ d1) 45
  let b18 := rotateLeft (s.a17 ^^^ d2) 15
  let b3 := rotateLeft (s.a18 ^^^ d3) 21
  let b13 := rotateLeft (s.a19 ^^^ d4) 8
  let b14 := rotateLeft (s.a20 ^^^ d0) 18
  let b24 := rotateLeft (s.a21 ^^^ d1) 2
  let b9 := rotateLeft (s.a22 ^^^ d2) 61
  let b19 := rotateLeft (s.a23 ^^^ d3) 56
  let b4 := rotateLeft (s.a24 ^^^ d4) 14
  ⟨b0 ^^^ ((~~~b1) &&& b2) ^^^ c,
   b1 ^^^ ((~~~b2) &&& b3),
   b2 ^^^ ((~~~b3) &&& b4),
   b3 ^^^ ((~~~b4) &&& b0),
   b4 ^^^ ((~~~b0) &&& b1),
   b5 ^^^ ((~~~b6) &&& b7),
   b6 ^^^ ((~~~b7) &&& b8),
   b7 ^^^ ((~~~b8) &&& b9),
   b8 ^^^ ((~~~b9) &&& b5),
   b9 ^^^ ((~~~b5) &&& b6),
   b10 ^^^ ((~~~b11) &&& b12),
   b11 ^^^ ((~~~b12) &&& b13),
   b12 ^^^ ((~~~b13) &&& b14),
   b13 ^^^ ((~~~b14) &&& b10),
   b14 ^^^ ((~~~b10) &&& b11),
   b15 ^^^ ((~~~b16) &&& b17),
   b16 ^^^ ((~~~b17) &&& b18),
   b17 ^^^ ((~~~b18) &&& b19),
   b18 ^^^ ((~~~b19) &&& b15),
   b19 ^^^ ((~~~b15) &&& b16),
   b20 ^^^ ((~~~b21) &&& b22),
   b21 ^^^ ((~~~b22) &&& b23),
   b22 ^^^ ((~~~b23) &&& b24),
   b23 ^^^ ((~~~b24) &&& b20),
   b24 ^^^ ((~~~b20) &&& b21)⟩

/-- Both sides are definitionally equal. Submit the ordinary reflexivity
term directly to the kernel so the elaborator need not unfold the oracle's
nested vector update loops. -/
private theorem round_eq (s : Lanes) (c : UInt64) :
    round (vector s) c = vector (roundLanes s c) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, lhs, _) := (← goal.getType).eq? | failure
    goal.assign (← Lean.Meta.mkEqRefl lhs)

private noncomputable abbrev constants := roundConstants.toList

private theorem permute_eq (s : Lanes) :
    permute (vector s) = vector (constants.foldl roundLanes s) := by
  have aux (cs : List UInt64) (t : Lanes) :
      cs.foldl round (vector t) = vector (cs.foldl roundLanes t) := by
    induction cs generalizing t with
    | nil => rfl
    | cons c cs ih => rw [List.foldl_cons, List.foldl_cons, round_eq, ih]
  exact aux constants s

private noncomputable def padded (input : ByteArray) : Lanes :=
  let w := fun i => (0 : UInt64) ^^^ decodeLane (finalBlock input 0) i
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12,
    w 13, w 14, w 15, w 16, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem singleBlock (input : ByteArray) (small : input.size < rateBytes) :
    absorb input = permute (vector (padded input)) := by
  unfold absorb
  rw [Nat.div_eq_of_lt small]
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, lhs, _) := (← goal.getType).eq? | failure
    goal.assign (← Lean.Meta.mkEqRefl lhs)

/-- Reduce a single-block signature to lane operations under the pinned
Keccak definition. Padding, constants and byte order come from EVMLean. -/
theorem check {input expected : ByteArray} (small : input.size < rateBytes)
    (result : (encodeDigest (vector (constants.foldl roundLanes (padded input)))).extract 0 4 = expected) :
    (Ethereum.KEC input).extract 0 4 = expected := by
  unfold Ethereum.KEC Ethereum.Keccak256.hash
  rw [singleBlock input small, permute_eq, result]

end SteleBridge.Selector
