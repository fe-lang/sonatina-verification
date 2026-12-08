import Sonatina.Wiring

/-!
# Target Machine Cost Models for Layer 2 (`WiringDiagram S`)

Explicit, constructive, axiom-free cost accounts over Layer 2 `WiringDiagram S` realizations
(`NOTES.md` Observation N5: each cost account names its machine model):

1. **Register-machine cost model** (`RegStaticCost`, `RegPathCost`):
   Reproduces Lawrence (2007) Figures 5.2, 5.6, and 5.7 tables — static box/test/non-test/move
   counts, peak live values, explicit multi-case `Para_×` bypass tag counts, and dynamic
   per-trajectory call/test/op/move/tag-dispatch counts.

2. **Parameterized EVM stack-machine cost model** (`EvmOpCost`, `EvmStaticCost`, `EvmPathCost`):
   Accounts for operation deployment bytes & execution gas, `JUMPI`/`JUMPDEST` branch sites,
   `DUP`/`POP`/`SWAP` operand-stack wire adaptation per `WireRoute`, `PUSH1`/`JUMP`/`JUMPDEST`
   stored-continuation tag overhead for multi-case `Para_×` bypasses, peak operand-stack depth,
   and `DUP16` reachability (`≤ 16` live stack slots).
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### 1. Register-machine cost model (Lawrence 2007, Figs. 5.2, 5.6, 5.7) -/

/-- Static register-machine metrics of a Layer 2 `WiringDiagram`. -/
structure RegStaticCost where
  staticBoxes      : Nat
  staticTests      : Nat
  staticNonTestOps : Nat
  staticMoves      : Nat
  peakLiveValues   : Nat
  bypassTagBoxes   : Nat
  maxBypassCases   : Nat
  deriving DecidableEq, Repr

/-- Dynamic register-machine metrics along one Layer 2 trajectory `log`. -/
structure RegPathCost where
  dynCalls         : Nat
  dynTests         : Nat
  dynNonTestOps    : Nat
  dynMoves         : Nat
  dynTagDispatches : Nat
  deriving DecidableEq, Repr

private def maxNat (a b : Nat) : Nat :=
  if a > b then a else b

/-- Compute static register-machine metrics for a `WiringDiagram` (axiom-free). -/
def regStaticCost (isMove : S.Op → Bool) (w : WiringDiagram S) : RegStaticCost :=
  let init : RegStaticCost :=
    { staticBoxes      := w.boxes.length
      staticTests      := 0
      staticNonTestOps := 0
      staticMoves      := 0
      peakLiveValues   := w.peakLivePorts
      bypassTagBoxes   := 0
      maxBypassCases   := 0 }
  w.boxes.foldl (fun acc b =>
    let isTest :=
      match b.kind with
      | .op _ => false
      | .branch _ => true
    let isMv :=
      match b.kind with
      | .op o => isMove o
      | .branch _ => false
    let hasTag := b.bypass.length > 1
    { staticBoxes      := acc.staticBoxes
      staticTests      := acc.staticTests + (if isTest then 1 else 0)
      staticNonTestOps := acc.staticNonTestOps + (if isTest then 0 else 1)
      staticMoves      := acc.staticMoves + (if isMv then 1 else 0)
      peakLiveValues   := acc.peakLiveValues
      bypassTagBoxes   := acc.bypassTagBoxes + (if hasTag then 1 else 0)
      maxBypassCases   := maxNat acc.maxBypassCases b.bypass.length }) init

/-- Compute dynamic register-machine metrics along a trajectory `log` (axiom-free). -/
def regPathCost (isMove : S.Op → Bool) (w : WiringDiagram S) (log : List Nat) : RegPathCost :=
  log.foldl (fun acc i =>
    match nth? w.boxes i with
    | none => acc
    | some b =>
        let isTest :=
          match b.kind with
          | .op _ => false
          | .branch _ => true
        let isMv :=
          match b.kind with
          | .op o => isMove o
          | .branch _ => false
        let hasTag := b.bypass.length > 1
        { dynCalls         := acc.dynCalls + 1
          dynTests         := acc.dynTests + (if isTest then 1 else 0)
          dynNonTestOps    := acc.dynNonTestOps + (if isTest then 0 else 1)
          dynMoves         := acc.dynMoves + (if isMv then 1 else 0)
          dynTagDispatches := acc.dynTagDispatches + (if hasTag then 1 else 0) })
    { dynCalls := 0, dynTests := 0, dynNonTestOps := 0, dynMoves := 0, dynTagDispatches := 0 }

/-! ### 2. Parameterized EVM stack-machine cost model -/

/-- Standard EVM bytecode-size and gas constants for stack wiring and control flow. -/
def evmDupBytes      : Nat := 1
def evmDupGas        : Nat := 3
def evmSwapBytes     : Nat := 1
def evmSwapGas       : Nat := 3
def evmPopBytes      : Nat := 1
def evmPopGas        : Nat := 2
def evmPush1Bytes    : Nat := 2
def evmPush1Gas      : Nat := 3
def evmJumpBytes     : Nat := 1
def evmJumpGas       : Nat := 8
def evmJumpiBytes    : Nat := 1
def evmJumpiGas      : Nat := 10
def evmJumpdestBytes : Nat := 1
def evmJumpdestGas   : Nat := 1

/-- Static bytecode size of a conditional branch site (`PUSH1 target; JUMPI; JUMPDEST`). -/
def evmBranchBytes : Nat :=
  evmPush1Bytes + evmJumpiBytes + evmJumpdestBytes

/-- Dynamic gas of a conditional branch test (`PUSH1 target; JUMPI; JUMPDEST`). -/
def evmBranchGas : Nat :=
  evmPush1Gas + evmJumpiGas + evmJumpdestGas

/-- Static bytecode overhead of a `k`-case `Para_×` stored-continuation bypass (`k > 1`):
each caller pushes a return PC (`k * PUSH1`), the shared block exits via `JUMP`,
and each return target has a `JUMPDEST` (`k * JUMPDEST`). -/
def evmBypassTagStaticBytes (k : Nat) : Nat :=
  if k > 1 then k * evmPush1Bytes + evmJumpBytes + k * evmJumpdestBytes else 0

/-- Dynamic gas overhead of one traversal through a multi-case `Para_×` stored-continuation
bypass: caller pushes return PC (`PUSH1`), shared block returns via `JUMP` to `JUMPDEST`. -/
def evmTagDispatchGas : Nat :=
  evmPush1Gas + evmJumpGas + evmJumpdestGas

/-- Parameterized EVM operation costs (bytes + execution gas per primitive operation). -/
structure EvmOpCost {Ty Eff : Type} (S : Signature Ty Eff) where
  opBytes : S.Op → Nat
  opGas   : S.Op → Nat

/-- Static EVM stack-machine cost summary of a `WiringDiagram`. -/
structure EvmStaticCost where
  opBytes          : Nat
  branchBytes      : Nat
  tagBytes         : Nat
  wireBytes        : Nat
  deployBytes      : Nat
  peakStackDepth   : Nat
  withinDup16Reach : Bool
  bypassTagBoxes   : Nat
  deriving DecidableEq, Repr

/-- Dynamic EVM stack-machine gas breakdown along one trajectory `log`. -/
structure EvmPathCost where
  opGas          : Nat
  branchGas      : Nat
  tagDispatchGas : Nat
  wireGas        : Nat
  totalGas       : Nat
  deriving DecidableEq, Repr

private def countNat (target : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == target then 1 else 0) + countNat target xs

private def countGreaterThan (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if x > y then 1 else 0) + countGreaterThan x ys

private def countInversions : List Nat → Nat
  | [] => 0
  | x :: xs => countGreaterThan x xs + countInversions xs

private def wireAdaptAux (portSrc : List Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      let (dups, pops) := wireAdaptAux portSrc n
      match countNat n portSrc with
      | 0 => (dups, pops + 1)
      | 1 => (dups, pops)
      | k + 2 => (dups + (k + 1), pops)

/-- Stack wire-adaptation counts `(dups, pops, swaps)` to realize backward port map `portSrc`
from a source operand stack of `srcLen` items (axiom-free). -/
def wireAdaptOps (srcLen : Nat) (portSrc : List Nat) : Nat × Nat × Nat :=
  let (dups, pops) := wireAdaptAux portSrc srcLen
  (dups, pops, countInversions portSrc)

/-- Bytecode size of stack wire adaptation for `portSrc` from `srcLen` items. -/
def wireAdaptBytes (srcLen : Nat) (portSrc : List Nat) : Nat :=
  let (dups, pops, swaps) := wireAdaptOps srcLen portSrc
  dups * evmDupBytes + pops * evmPopBytes + swaps * evmSwapBytes

/-- Execution gas of stack wire adaptation for `portSrc` from `srcLen` items. -/
def wireAdaptGas (srcLen : Nat) (portSrc : List Nat) : Nat :=
  let (dups, pops, swaps) := wireAdaptOps srcLen portSrc
  dups * evmDupGas + pops * evmPopGas + swaps * evmSwapGas

private def sumRouteBytesAux (srcBoundary : Boundary Ty) : Nat → List (Option WireRoute) → Nat
  | _, [] => 0
  | idx, r? :: rest =>
      let here :=
        match r? with
        | none => 0
        | some r => wireAdaptBytes (srcBoundary.portCount idx) r.portSrc
      here + sumRouteBytesAux srcBoundary (idx + 1) rest

private def sumAfterBoxWireBytes (boxes : List (BoxSpec S)) :
    Nat → List (List (Option WireRoute)) → Nat
  | _, [] => 0
  | i, routes :: rest =>
      let here :=
        match nth? boxes i with
        | none => 0
        | some b => sumRouteBytesAux (b.bypass.prod b.kind.outBoundary) 0 routes
      here + sumAfterBoxWireBytes boxes (i + 1) rest

/-- Compute static EVM stack-machine metrics for a `WiringDiagram` (axiom-free). -/
def evmStaticCost (cost : EvmOpCost S) (w : WiringDiagram S) : EvmStaticCost :=
  let entryWireBytes := sumRouteBytesAux w.outerIn 0 w.entry
  let afterWireBytes := sumAfterBoxWireBytes w.boxes 0 w.afterBox
  let wireBytes := entryWireBytes + afterWireBytes
  let initPeak := maxNat w.outerIn.maxPorts w.outerOut.maxPorts
  let (opB, brB, tagB, peak, tagBoxes) :=
    w.boxes.foldl (fun (acc : Nat × Nat × Nat × Nat × Nat) b =>
      let (ob, bb, tb, pk, tcnt) := acc
      let ob' := ob + match b.kind with | .op o => cost.opBytes o | .branch _ => 0
      let bb' := bb + match b.kind with | .op _ => 0 | .branch _ => evmBranchBytes
      let tb' := tb + evmBypassTagStaticBytes b.bypass.length
      let tagSlot := if b.bypass.length > 1 then 1 else 0
      let inDepth := (b.bypass.prod b.kind.inBoundary).maxPorts + tagSlot
      let outDepth := (b.bypass.prod b.kind.outBoundary).maxPorts + tagSlot
      let pk' := maxNat pk (maxNat inDepth outDepth)
      let tcnt' := tcnt + tagSlot
      (ob', bb', tb', pk', tcnt')) (0, 0, 0, initPeak, 0)
  { opBytes          := opB
    branchBytes      := brB
    tagBytes         := tagB
    wireBytes        := wireBytes
    deployBytes      := opB + brB + tagB + wireBytes
    peakStackDepth   := peak
    withinDup16Reach := decide (peak ≤ 16)
    bypassTagBoxes   := tagBoxes }

private def destMatchesNext (nextOpt : Option Nat) (d : Dest) : Bool :=
  match nextOpt with
  | none =>
      match d with
      | .exit _ => true
      | .box _ _ _ => false
  | some j =>
      match d with
      | .exit _ => false
      | .box j' _ _ => j' == j

private def findMatchingRouteGas (srcBoundary : Boundary Ty) (nextOpt : Option Nat) :
    Nat → List (Option WireRoute) → Nat
  | _, [] => 0
  | idx, r? :: rest =>
      match r? with
      | none => findMatchingRouteGas srcBoundary nextOpt (idx + 1) rest
      | some r =>
          if destMatchesNext nextOpt r.dest then
            wireAdaptGas (srcBoundary.portCount idx) r.portSrc
          else
            findMatchingRouteGas srcBoundary nextOpt (idx + 1) rest

private def evmPathLoop (cost : EvmOpCost S) (w : WiringDiagram S) :
    List Nat → Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0)
  | i :: rest =>
      let (ogR, bgR, tgR, wgR) := evmPathLoop cost w rest
      let nextOpt : Option Nat :=
        match rest with
        | [] => none
        | j :: _ => some j
      match nth? w.boxes i with
      | none => (ogR, bgR, tgR, wgR)
      | some b =>
          let og := match b.kind with | .op o => cost.opGas o | .branch _ => 0
          let bg := match b.kind with | .op _ => 0 | .branch _ => evmBranchGas
          let tg := if b.bypass.length > 1 then evmTagDispatchGas else 0
          let wg :=
            match nth? w.afterBox i with
            | none => 0
            | some routes =>
                findMatchingRouteGas (b.bypass.prod b.kind.outBoundary) nextOpt 0 routes
          (og + ogR, bg + bgR, tg + tgR, wg + wgR)

/-- Compute dynamic EVM execution gas along a trajectory `log` (axiom-free). -/
def evmPathCost (cost : EvmOpCost S) (w : WiringDiagram S) (log : List Nat) : EvmPathCost :=
  let entryWg :=
    match nth? w.entry 0 with
    | none => 0
    | some none => 0
    | some (some r) => wireAdaptGas (w.outerIn.portCount 0) r.portSrc
  let (og, bg, tg, wg) := evmPathLoop cost w log
  let totalWg := entryWg + wg
  { opGas          := og
    branchGas      := bg
    tagDispatchGas := tg
    wireGas        := totalWg
    totalGas       := og + bg + tg + totalWg }

end WiringDiagram

end Sonatina
