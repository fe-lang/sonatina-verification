import Sonatina.MiniSteleLower

/-!
# Checks of MiniStele

1. A conditional expression with a division by zero in one arm: the region has a `gamma`, the
   run that does not take the arm has the result `5`, and the run that takes it stops. Both
   are instances of `lower_runs` and `lower_stops` on each storage.
2. The regions, the diagrams, and the runs of statements with a pure conditional, a storage
   read under a conditional, a loop, storage slots with a test of the call value, an array
   with its bound, and a sum that wraps.
3. Runs of the statements with a bound on the rounds of each loop (`runSStmt`): each run of a
   diagram with no result is a revert of its statement, and a revert gives a stop of the
   diagram by `runSStmt_sound` and `lower_stops`.
4. Commutation of the operations of arrays on each storage: a write and a read, two reads,
   and two writes commute when they are on two arrays, or at two indices of one array. An
   operation at an index outside its array stops the run in both orders.
5. Axiom audit of the executable definitions of `Sonatina.Word`, `Sonatina.EvmOps`,
   `Sonatina.MiniStele`, `Sonatina.MiniSteleCompile`, `Sonatina.MiniSteleSound`,
   `Sonatina.MiniSteleLower`, and `Sonatina.Scoped`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.MiniStele

open Sonatina.Region Sonatina.MiniStele

/-! ### Regions and runs -/

/-- The kind of a node. -/
inductive Kind where
  | op (o : EvmOp)
  | select
  | gamma
  | theta
  deriving DecidableEq, Repr

/-- The kinds of the nodes of a region. -/
def kinds (r : Region evmSig) : List Kind :=
  r.nodes.map fun
    | .op o _ _ => .op o
    | .select .. => .select
    | .gamma .. => .gamma
    | .theta .. => .theta

/-- The number of the boxes of the diagram of a statement. -/
def boxes (n : Nat) (s : SStmt) : Option Nat :=
  (lower n s).map (·.boxes.length)

/-- The storage with the word `0` at each slot and each index. -/
def zeroStore : Store := ⟨fun _ => 0, fun _ _ _ => 0⟩

/-- A run of the diagram of a statement on `zeroStore` in a call with the value `cv`: the
local variables after the run, and the words that `read` takes from the state. -/
def run (cv : Nat) (s : SStmt) (env : List Nat) (read : State EvmPart → List Nat) :
    Option (List Nat × List Nat) :=
  match lower env.length s with
  | none => none
  | some w =>
      match w.exec (evmOpSem cv) evmAsBool 400 0 (env.map word) (stateOf zeroStore) with
      | none => none
      | some (_, outs, st, _) => some (outs.map wordOf, read st)

def noRead : State EvmPart → List Nat := fun _ => []

/-- The words of the slots `ks`. -/
def slots (ks : List Nat) : State EvmPart → List Nat :=
  fun st => ks.map fun k => st (.slot k)

/-- The words at the indices `is` of the array of `len` slots from `base`. -/
def cells (base len : Nat) (is : List Nat) : State EvmPart → List Nat :=
  fun st => is.map fun i => st (.array base len) i

/-! ### 1. A division by zero in one arm of a conditional -/

/-- `x₀ := c ? 1 / 0 : 5`. -/
def iteDiv (c : Nat) : SStmt :=
  .assign 0 (.ite (.lit c) (.bin .div (.lit 1) (.lit 0)) (.lit 5))

/-- The conditional is a `gamma`: the division is in a branch region. -/
example : kinds (compile 1 (iteDiv 0)) = [.op (.const 0), .gamma] := rfl

example : boxes 1 (iteDiv 0) = some 7 := rfl

/-- The condition `0`: the result `5`. -/
example : run 0 (iteDiv 0) [9] noRead = some ([5], []) := rfl

/-- The condition `1`: no result. -/
example : run 0 (iteDiv 1) [9] noRead = none := rfl

theorem iteDiv_zero (σ : Store) (x : Nat) : ExecSStmt 0 (iteDiv 0) [x] σ (some ([5], σ)) :=
  .assign_ok (x := 5) rfl

theorem iteDiv_one (σ : Store) (x : Nat) : ExecSStmt 0 (iteDiv 1) [x] σ none :=
  .assign_revert rfl

/-- With the condition `0`, the diagram runs to exit `0` with the result `5` on each
storage. -/
example {w : WiringDiagram evmSig} (hw : lower 1 (iteDiv 0) = some w) (σ : Store) (x : Nat) :
    w.Runs (evmOpSem 0) evmAsBool 0 [word x] (stateOf σ) 0 [word 5] (stateOf σ) :=
  lower_runs (iteDiv_zero σ x) hw

/-- With the condition `1`, the diagram stops on each storage. -/
example {w : WiringDiagram evmSig} (hw : lower 1 (iteDiv 1) = some w) (σ : Store) (x : Nat) :
    w.Stops (evmOpSem 0) evmAsBool 0 [word x] (stateOf σ) :=
  lower_stops (iteDiv_one σ x) hw

/-! ### 2. Regions, diagrams, and runs -/

/-- `x₀ := x₀ ? 1 : 2`. -/
def choose : SStmt := .assign 0 (.ite (.var 0) (.lit 1) (.lit 2))

/-- A conditional with two pure arms is a `select`. -/
example : kinds (compile 1 choose) = [.op (.const 1), .op (.const 2), .select] := rfl
example : run 0 choose [3] noRead = some ([1], []) := rfl
example : run 0 choose [0] noRead = some ([2], []) := rfl

/-- `x₀ := x₀ ? sload 3 : 7`. -/
def lazyLoad : SStmt := .assign 0 (.ite (.var 0) (.sload 3) (.lit 7))

/-- A storage read in an arm is in a branch region. -/
example : kinds (compile 1 lazyLoad) = [.gamma] := rfl
example : run 0 lazyLoad [1] noRead = some ([0], []) := rfl
example : run 0 lazyLoad [0] noRead = some ([7], []) := rfl

/-- `x₁ := 0; while x₀ { x₁ := x₁ + x₀; x₀ := x₀ - 1 }`. -/
def sumLoop : SStmt :=
  .seq (.assign 1 (.lit 0))
    (.whileLoop (.var 0)
      (.seq (.assign 1 (.bin .add (.var 1) (.var 0))) (.assign 0 (.bin .sub (.var 0) (.lit 1)))))

/-- A loop is a `gamma` on the first test, with the `theta` in its branch. -/
example : kinds (compile 2 sumLoop) = [.op (.const 0), .gamma] := rfl
example : boxes 2 sumLoop = some 6 := rfl
example : run 0 sumLoop [4, 0] noRead = some ([0, 10], []) := rfl
example : run 0 sumLoop [0, 7] noRead = some ([0, 0], []) := rfl

/-- `require (callvalue == 0); sstore 0 (sload 0 + x₀)`. -/
def deposit : SStmt :=
  .seq (.require (.bin .eq .callvalue (.lit 0))) (.sstore 0 (.bin .add (.sload 0) (.var 0)))

example : kinds (compile 1 deposit) =
    [.op .callvalue, .op (.const 0), .op .eq, .op .assertNonZero, .op (.sload 0), .op .add,
      .op (.sstore 0)] := rfl
example : boxes 1 deposit = some 7 := rfl

/-- A call with the value `0` writes the slot `0`; a call with the value `1` has no result. -/
example : run 0 deposit [42] (slots [0, 1]) = some ([42], [42, 0]) := rfl
example : run 1 deposit [42] (slots [0, 1]) = none := rfl

/-- `a[x₀] := x₁; x₁ := a[x₀]` on the array `a` of `4` slots from `10`. -/
def put : SStmt := .seq (.astore 10 4 (.var 0) (.var 1)) (.assign 1 (.aload 10 4 (.var 0)))

example : kinds (compile 2 put) = [.op (.astore 10 4), .op (.aload 10 4)] := rfl

/-- The index `3` is in the array; the index `4` has no result. -/
example : run 0 put [3, 8] (cells 10 4 [0, 1, 2, 3]) = some ([3, 8], [0, 0, 0, 8]) := rfl
example : run 0 put [4, 8] (cells 10 4 [0, 1, 2, 3]) = none := rfl

/-- `while x₀ < x₁ { a[x₀] := x₀ * x₀; x₀ := x₀ + 1 }` on the array `a` of `4` slots
from `10`. -/
def fill : SStmt :=
  .whileLoop (.bin .lt (.var 0) (.var 1))
    (.seq (.astore 10 4 (.var 0) (.bin .mul (.var 0) (.var 0)))
      (.assign 0 (.bin .add (.var 0) (.lit 1))))

example : kinds (compile 2 fill) = [.op .lt, .gamma] := rfl
example : boxes 2 fill = some 8 := rfl

/-- Four rounds write the array; a fifth round has the index `4` and no result; no round
keeps the array. -/
example : run 0 fill [0, 4] (cells 10 4 [0, 1, 2, 3]) = some ([4, 4], [0, 1, 4, 9]) := rfl
example : run 0 fill [0, 5] (cells 10 4 [0, 1, 2, 3]) = none := rfl
example : run 0 fill [2, 2] (cells 10 4 [0, 1, 2, 3]) = some ([2, 2], [0, 0, 0, 0]) := rfl

/-- `x₀ := x₀ + 1`. -/
def incr : SStmt := .assign 0 (.bin .add (.var 0) (.lit 1))

/-- The sum wraps at `2 ^ 256`. -/
example : run 0 incr [2 ^ 256 - 1] noRead = some ([0], []) := rfl

/-! ### 3. Runs of the statements -/

/-- The local variables after a run of a statement on `zeroStore` with at most `16` rounds of
each loop: `some none` is a revert, and `none` is a loop with more rounds. -/
def source (cv : Nat) (s : SStmt) (env : List Nat) : Option (Option (List Nat)) :=
  (runSStmt cv 16 s env zeroStore).map fun r => r.map (·.1)

example : source 0 (iteDiv 0) [9] = some (some [5]) := rfl
example : source 0 sumLoop [4, 0] = some (some [0, 10]) := rfl
example : source 0 fill [0, 4] = some (some [4, 4]) := rfl

/-- Each run of a diagram above with no result is a revert of its statement. -/
example : source 0 (iteDiv 1) [9] = some none := rfl
example : source 1 deposit [42] = some none := rfl
example : source 0 put [4, 8] = some none := rfl
example : source 0 fill [0, 5] = some none := rfl

/-- A loop with seventeen rounds is over the bound of the run. -/
example : source 0 sumLoop [17, 0] = none := rfl

/-- A revert of the run of a statement is a stop of its diagram: the fifth write of `fill` is
out of the bound of the array. -/
example {w : WiringDiagram evmSig} (hw : lower 2 fill = some w) :
    w.Stops (evmOpSem 0) evmAsBool 0 [word 0, word 5] (stateOf zeroStore) :=
  lower_stops (s := fill) (env := [0, 5]) (runSStmt_sound (n := 16) _ _ _ _ rfl) hw

/-! ### 4. Commutation of the operations of arrays -/

/-- Run two total-state step functions in sequence, keeping both results. -/
private def seqOutcome {St α β : Type}
    (c₁ : St → Outcome (α × St)) (c₂ : St → Outcome (β × St)) (s : St) :
    Outcome ((α × β) × St) :=
  match c₁ s with
  | .ok (a, s₁) =>
    match c₂ s₁ with
    | .ok (b, s₂) => .ok ((a, b), s₂)
    | .stop => .stop
    | .fault => .fault
  | .stop => .stop
  | .fault => .fault

/-- Two step functions commute at a state: the two orders have the same outcome, with the same
results and the same final state. -/
def Commute {St α β : Type}
    (c₁ : St → Outcome (α × St)) (c₂ : St → Outcome (β × St)) (s : St) : Prop :=
  seqOutcome c₁ c₂ s = (seqOutcome c₂ c₁ s).map fun r => (r.1.swap, r.2)

/-- The write of the word `v` at the index `i` of an array. -/
abbrev write (cv base len i v : Nat) :
    State EvmPart → Outcome (List (Tagged EvmVal) × State EvmPart) :=
  (evmOpSem cv).stepOutcome (EvmOp.astore base len) [word i, word v]

/-- The read at the index `j` of an array. -/
abbrev read (cv base len j : Nat) :
    State EvmPart → Outcome (List (Tagged EvmVal) × State EvmPart) :=
  (evmOpSem cv).stepOutcome (EvmOp.aload base len) [word j]

theorem write_eq (cv base len i v : Nat) (σ : Store) :
    write cv base len i v (stateOf σ) =
      if i < len then .ok ([], stateOf (σ.setArr base len i v)) else .stop := by
  by_cases hi : i < len
  · rw [if_pos hi]
    exact ((evmOpSem cv).stepGlobal_eq_some_iff _ _ _ _).mp (step_astore hi v σ)
  · rw [if_neg hi]
    exact step_astore_stop hi v _

theorem read_eq (cv base len j : Nat) (σ : Store) :
    read cv base len j (stateOf σ) =
      if j < len then .ok ([word (σ.arr base len j)], stateOf σ) else .stop := by
  by_cases hj : j < len
  · rw [if_pos hj]
    exact ((evmOpSem cv).stepGlobal_eq_some_iff _ _ _ _).mp (step_aload hj _)
  · rw [if_neg hj]
    exact step_aload_stop hj _

/-- A write and a read commute when the read has the same word before and after the write. A
write or a read at an index outside its array stops the run in both orders. -/
theorem write_read_commute (cv b₁ l₁ i v b₂ l₂ j : Nat) (σ : Store)
    (h : (σ.setArr b₁ l₁ i v).arr b₂ l₂ j = σ.arr b₂ l₂ j) :
    Commute (write cv b₁ l₁ i v) (read cv b₂ l₂ j) (stateOf σ) := by
  unfold Commute seqOutcome
  rw [write_eq, read_eq]
  by_cases hi : i < l₁ <;> by_cases hj : j < l₂ <;>
    simp only [hi, hj, if_true, if_false, write_eq, read_eq, Outcome.map, Prod.swap, h]

/-- Two writes commute when the two orders give the same storage. -/
theorem write_write_commute (cv b₁ l₁ i v b₂ l₂ j w : Nat) (σ : Store)
    (h : (σ.setArr b₁ l₁ i v).setArr b₂ l₂ j w = (σ.setArr b₂ l₂ j w).setArr b₁ l₁ i v) :
    Commute (write cv b₁ l₁ i v) (write cv b₂ l₂ j w) (stateOf σ) := by
  unfold Commute seqOutcome
  rw [write_eq, write_eq]
  by_cases hi : i < l₁ <;> by_cases hj : j < l₂ <;>
    simp only [hi, hj, if_true, if_false, write_eq, Outcome.map, Prod.swap, h]

/-- The words of an array after a write. -/
theorem arr_setArr (σ : Store) (base len i v b n : Nat) :
    (σ.setArr base len i v).arr b n =
      if b = base ∧ n = len then fun k => if k = i then v else σ.arr base len k
      else σ.arr b n := rfl

/-- Two storages with the same slots and the same words of each array are equal. -/
theorem store_ext {σ τ : Store} (hs : σ.slot = τ.slot)
    (ha : ∀ b n k, σ.arr b n k = τ.arr b n k) : σ = τ := by
  cases σ
  cases τ
  simp only [Store.mk.injEq]
  exact ⟨hs, funext fun b => funext fun n => funext (ha b n)⟩

/-- A write of an array commutes with a read of another array. -/
example (cv b₁ l₁ i v b₂ l₂ j : Nat) (hne : ¬ (b₂ = b₁ ∧ l₂ = l₁)) (σ : Store) :
    Commute (write cv b₁ l₁ i v) (read cv b₂ l₂ j) (stateOf σ) :=
  write_read_commute cv b₁ l₁ i v b₂ l₂ j σ (by rw [arr_setArr, if_neg hne])

/-- A write at an index of an array commutes with a read at another index of the array. -/
example (cv b l i v j : Nat) (hij : j ≠ i) (σ : Store) :
    Commute (write cv b l i v) (read cv b l j) (stateOf σ) :=
  write_read_commute cv b l i v b l j σ (by
    rw [arr_setArr, if_pos ⟨rfl, rfl⟩]
    exact if_neg hij)

/-- Two reads commute. -/
example (cv b₁ l₁ i b₂ l₂ j : Nat) (σ : Store) :
    Commute (read cv b₁ l₁ i) (read cv b₂ l₂ j) (stateOf σ) := by
  unfold Commute seqOutcome
  rw [read_eq, read_eq]
  by_cases hi : i < l₁ <;> by_cases hj : j < l₂ <;>
    simp only [hi, hj, if_true, if_false, read_eq, Outcome.map, Prod.swap]

/-- A write of an array commutes with a write of another array. -/
example (cv b₁ l₁ i v b₂ l₂ j w : Nat) (hne : ¬ (b₂ = b₁ ∧ l₂ = l₁)) (σ : Store) :
    Commute (write cv b₁ l₁ i v) (write cv b₂ l₂ j w) (stateOf σ) := by
  have hne' : ¬ (b₁ = b₂ ∧ l₁ = l₂) := fun h => hne ⟨h.1.symm, h.2.symm⟩
  refine write_write_commute cv b₁ l₁ i v b₂ l₂ j w σ (store_ext rfl fun b n k => ?_)
  by_cases h₁ : b = b₁ ∧ n = l₁
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [arr_setArr, hne']
  · by_cases h₂ : b = b₂ ∧ n = l₂
    · obtain ⟨rfl, rfl⟩ := h₂
      simp [arr_setArr, hne]
    · simp [arr_setArr, h₁, h₂]

/-- A write at an index of an array commutes with a write at another index of the array. -/
example (cv b l i v j w : Nat) (hij : j ≠ i) (σ : Store) :
    Commute (write cv b l i v) (write cv b l j w) (stateOf σ) := by
  refine write_write_commute cv b l i v b l j w σ (store_ext rfl fun b' n k => ?_)
  by_cases h : b' = b ∧ n = l
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k = j
    · subst hk
      simp [arr_setArr, hij]
    · by_cases hk' : k = i
      · subst hk'
        simp [arr_setArr, hk]
      · simp [arr_setArr, hk, hk']
  · simp [arr_setArr, h]

/-! ### 5. Axiom audit -/

/-! #### `Sonatina.Word` -/

/-- info: 'Sonatina.wordMod' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.wordMod

/-- info: 'Sonatina.wrap256' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.wrap256

/-! #### `Sonatina.EvmOps` -/

/-- info: 'Sonatina.instDecidableEqEvmTy' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqEvmTy

/-- info: 'Sonatina.instDecidableEqEvmEff' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqEvmEff

/-- info: 'Sonatina.instDecidableEqEvmOp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqEvmOp

/-- info: 'Sonatina.evmSig' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmSig

/-- info: 'Sonatina.word' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.word

/-- info: 'Sonatina.evmAsBool' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmAsBool

/-- info: 'Sonatina.wordOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.wordOf

/-- info: 'Sonatina.args0' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.args0

/-- info: 'Sonatina.args1' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.args1

/-- info: 'Sonatina.args2' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.args2

/-- info: 'Sonatina.slotPart' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.slotPart

/-- info: 'Sonatina.arrayPart' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.arrayPart

/-- info: 'Sonatina.fpSlot' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.fpSlot

/-- info: 'Sonatina.fpArray' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.fpArray

/-- info: 'Sonatina.pureResult' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pureResult

/-- info: 'Sonatina.nullary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.nullary

/-- info: 'Sonatina.unary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.unary

/-- info: 'Sonatina.binary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.binary

/-- info: 'Sonatina.setIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.setIndex

/-- info: 'Sonatina.evmOpSem' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmOpSem

/-! #### `Sonatina.MiniStele` -/

/-- info: 'Sonatina.MiniStele.instDecidableEqSBinOp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.instDecidableEqSBinOp

/-- info: 'Sonatina.MiniStele.instDecidableEqSExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.instDecidableEqSExpr

/-- info: 'Sonatina.MiniStele.instDecidableEqSStmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.instDecidableEqSStmt

/-- info: 'Sonatina.MiniStele.Store.setSlot' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Store.setSlot

/-- info: 'Sonatina.MiniStele.Store.setArr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Store.setArr

/-- info: 'Sonatina.MiniStele.lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.lookup

/-- info: 'Sonatina.MiniStele.update' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.update

/-- info: 'Sonatina.MiniStele.evalSBinOp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.evalSBinOp

/-- info: 'Sonatina.MiniStele.evalSExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.evalSExpr

/-- info: 'Sonatina.MiniStele.runLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.runLoop

/-- info: 'Sonatina.MiniStele.runSStmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.runSStmt

/-- info: 'Sonatina.MiniStele.instDecidableEqSFun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.instDecidableEqSFun

/-- info: 'Sonatina.MiniStele.SFun.vars' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SFun.vars

/-- info: 'Sonatina.MiniStele.SFun.entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SFun.entry

/-- info: 'Sonatina.MiniStele.SFun.returned' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SFun.returned

/-- info: 'Sonatina.MiniStele.SFun.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SFun.run

/-! #### `Sonatina.MiniSteleCompile` -/

/-- info: 'Sonatina.MiniStele.addEff' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.addEff

/-- info: 'Sonatina.MiniStele.unionEffs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.unionEffs

/-- info: 'Sonatina.MiniStele.SBinOp.isTotal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SBinOp.isTotal

/-- info: 'Sonatina.MiniStele.SBinOp.op' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SBinOp.op

/-- info: 'Sonatina.MiniStele.SBinOp.effs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SBinOp.effs

/-- info: 'Sonatina.MiniStele.SExpr.effs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SExpr.effs

/-- info: 'Sonatina.MiniStele.SExpr.isPure' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SExpr.isPure

/-- info: 'Sonatina.MiniStele.SStmt.effs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SStmt.effs

/-- info: 'Sonatina.MiniStele.argRefs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.argRefs

/-- info: 'Sonatina.MiniStele.resRefs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.resRefs

/-- info: 'Sonatina.MiniStele.effRef' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.effRef

/-- info: 'Sonatina.MiniStele.setEff' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.setEff

/-- info: 'Sonatina.MiniStele.Builder.init' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.init

/-- info: 'Sonatina.MiniStele.Builder.emit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.emit

/-- info: 'Sonatina.MiniStele.Builder.op' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.op

/-- info: 'Sonatina.MiniStele.Builder.select' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.select

/-- info: 'Sonatina.MiniStele.Builder.gamma' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.gamma

/-- info: 'Sonatina.MiniStele.Builder.next' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.next

/-- info: 'Sonatina.MiniStele.Builder.withVars' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.withVars

/-- info: 'Sonatina.MiniStele.Builder.region' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.Builder.region

/-- info: 'Sonatina.MiniStele.loopRegion' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.loopRegion

/-- info: 'Sonatina.MiniStele.skipRegion' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.skipRegion

/-- info: 'Sonatina.MiniStele.binNodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.binNodes

/-- info: 'Sonatina.MiniStele.compileSExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.compileSExpr

/-- info: 'Sonatina.MiniStele.compileSStmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.compileSStmt

/-- info: 'Sonatina.MiniStele.compile' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.compile

/-- info: 'Sonatina.MiniStele.SExpr.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SExpr.depth

/-- info: 'Sonatina.MiniStele.SStmt.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SStmt.depth

/-! #### `Sonatina.MiniSteleSound` -/

/-- info: 'Sonatina.MiniStele.stateOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.stateOf

/-- info: 'Sonatina.MiniStele.outcomeOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.outcomeOf

/-- info: 'Sonatina.MiniStele.valueOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.valueOutcome

/-- info: 'Sonatina.MiniStele.SBinOp.val' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.SBinOp.val

/-- info: 'Sonatina.MiniStele.roundOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.roundOutcome

/-! #### `Sonatina.MiniSteleLower` -/

/-- info: 'Sonatina.MiniStele.lower' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MiniStele.lower

/-! #### `Sonatina.Scoped` -/

/-- info: 'Sonatina.Node.arity' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Node.arity

end Sonatina.Checks.MiniStele
