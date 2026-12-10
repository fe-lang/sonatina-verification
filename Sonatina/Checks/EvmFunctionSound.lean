import Sonatina.EvmFunctionSound
import Sonatina.Checks.EvmFunction

/-!
# Checks of the semantic preservation of the compilation of a function

The functions are those of `Sonatina.Checks.EvmFunction`.

- The layout with the slot `0` and the array of `4` slots from `10` is a checked layout that
  covers the functions with storage, and a layout without the array does not cover a function
  that reads the array.
- The keys that the layout owns (`Layout.Owns`): the key `0` and the keys from `10` to `13`.
- The argument words of the data of a call (`CallData.args`).
- Instances of `compileFunction_returns`, `compileFunction_reverts`, and
  `compileFunction_short` for the machine code of `deposit`. The kernel computes the code, the
  check of the layout, and the coverage of the function. A call of `deposit` with a result
  keeps the word of the storage at the key `5`.
- An instance of `compileDiagram_returns` for the machine code of the diagram `addWords`, with
  the layout of no slot and no array: the storage at the end has the word of the storage
  before the call at each key.
- The axioms of the definitions and of the theorems.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmFunctionSound

open Sonatina.MiniStele
open Sonatina.Checks.EvmFunction (deposit put fill addWords call callData)

/-- The layout with the slot `0` and the array of `4` slots from `10`. -/
def layout : Layout := ⟨[0], [(10, 4)]⟩

/-- The layout is a checked layout that covers `deposit`, `put`, and `fill`. -/
example : layout.ok = true ∧ layout.coversFunction deposit = true
    ∧ layout.coversFunction put = true ∧ layout.coversFunction fill = true := by
  decide +kernel

/-- The layout owns the key of its slot and the four keys of its array, and no key next to
them. -/
example : layout.Owns 0 ∧ layout.Owns 10 ∧ layout.Owns 13 ∧ ¬ layout.Owns 1 ∧ ¬ layout.Owns 9
    ∧ ¬ layout.Owns 14 := by
  unfold Layout.Owns
  decide

/-- A layout without the array does not cover `put`. -/
example : (⟨[0], []⟩ : Layout).coversFunction put = false := by
  decide +kernel

/-- The argument words of the data of a call with two arguments. -/
example : (callData (call 0 [3, 8])).args 2 = [3, 8] := by
  decide +kernel

/-- The machine code of `deposit`. -/
def depositCode : List Opcode :=
  (compileFunction deposit).getD []

/-- `depositCode` is the machine code of `deposit`. -/
theorem depositCode_eq : compileFunction deposit = some depositCode := by
  decide +kernel

/-- A call of `deposit` with a result, with the data of the selector and one argument, is a
run of `depositCode` that returns the words of the result, and the storage keeps its word at
each key that the layout does not own. -/
example {cd : CallData} {σ : Nat → Nat} {store store' : Store} {out : List Nat}
    (hlong : ¬ wrap256 cd.size < 36)
    (hexec : deposit.Exec cd.callvalue (cd.args 1) store (some (out, store')))
    (hrel : layout.Rel (stateOf store) σ) :
    ∃ σ' g, layout.Rel (stateOf store') σ' ∧ (∀ k, ¬ layout.Owns k → σ' k = σ k) ∧
      Machine.Ends cd depositCode ⟨0, [], [], 0, σ⟩ g (some (out, σ')) :=
  compileFunction_returns depositCode_eq (by decide +kernel) (by decide +kernel) hlong hexec
    hrel

/-- A call of `deposit` with a result keeps the word of the storage at the key `5`. -/
example {cd : CallData} {σ : Nat → Nat} {store store' : Store} {out : List Nat}
    (hlong : ¬ wrap256 cd.size < 36)
    (hexec : deposit.Exec cd.callvalue (cd.args 1) store (some (out, store')))
    (hrel : layout.Rel (stateOf store) σ) :
    ∃ σ' g, σ' 5 = σ 5 ∧ Machine.Ends cd depositCode ⟨0, [], [], 0, σ⟩ g (some (out, σ')) := by
  obtain ⟨σ', g, _, hframe, hg⟩ := compileFunction_returns depositCode_eq
    (L := layout) (by decide +kernel) (by decide +kernel) hlong hexec hrel
  exact ⟨σ', g, hframe 5 (by unfold Layout.Owns; decide), hg⟩

/-- A call of `deposit` that reverts is a run of `depositCode` that ends with a revert. -/
example {cd : CallData} {σ : Nat → Nat} {store : Store}
    (hlong : ¬ wrap256 cd.size < 36)
    (hexec : deposit.Exec cd.callvalue (cd.args 1) store none)
    (hrel : layout.Rel (stateOf store) σ) :
    ∃ g, Machine.Ends cd depositCode ⟨0, [], [], 0, σ⟩ g none :=
  compileFunction_reverts depositCode_eq (by decide +kernel) (by decide +kernel) hlong hexec
    hrel

/-- A call of `depositCode` with less than 36 bytes of data reverts. -/
example {cd : CallData} (hshort : wrap256 cd.size < 36) (σ : Nat → Nat) :
    ∃ g, Machine.Ends cd depositCode ⟨0, [], [], 0, σ⟩ g none :=
  compileFunction_short depositCode_eq hshort σ

/-- The machine code of the call with two arguments around `addWords`, which returns the
output word. -/
def addWordsCode : List Opcode :=
  (compileDiagram evmOpCode 2 0 [0] addWords).getD []

/-- `addWordsCode` is the machine code of `addWords`. -/
theorem addWordsCode_eq : compileDiagram evmOpCode 2 0 [0] addWords = some addWordsCode := by
  decide +kernel

/-- A run of `addWords` to its exit, on the two argument words of the data, is a run of
`addWordsCode` that returns the output word. With the layout of no slot and no array, the
storage at the end has the word of the storage before the call at each key. -/
example {cd : CallData} {σ : Nat → Nat} {inVals outVals : List (Tagged EvmVal)}
    {st st' : State EvmPart} (hlong : ¬ wrap256 cd.size < 68)
    (hin : inVals.map wordOf = cd.args 2) (hout : outVals.length = 1)
    (hruns : addWords.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals st 0 outVals st') :
    ∃ σ' g, (∀ k, σ' k = σ k) ∧ Machine.Ends cd addWordsCode ⟨0, [], [], 0, σ⟩ g
      (some ([nthD (outVals.map wordOf) 0 0], σ')) := by
  obtain ⟨σ', g, _, hframe, hg⟩ := compileDiagram_returns (L := ⟨[], []⟩) (σ := σ)
    addWordsCode_eq (by decide +kernel) (by decide +kernel) hlong
    (hin.trans (List.append_nil _).symm) hout hruns
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  exact ⟨σ', g, fun k => hframe k (fun h => h.elim (fun h => absurd h List.not_mem_nil)
    (fun ⟨_, hp, _⟩ => absurd hp List.not_mem_nil)), hg⟩

/-! ### Axioms -/

/-- info: 'Sonatina.CallData.args' does not depend on any axioms -/
#guard_msgs in
#print axioms CallData.args

/-- info: 'Sonatina.Layout.coversFunction' does not depend on any axioms -/
#guard_msgs in
#print axioms Layout.coversFunction

/--
info: 'Sonatina.compileFunction_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms compileFunction_returns

/--
info: 'Sonatina.compileFunction_reverts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms compileFunction_reverts

/-- info: 'Sonatina.compileFunction_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compileFunction_short

/-- info: 'Sonatina.compileDiagram_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compileDiagram_returns

/-- info: 'Sonatina.compileDiagram_reverts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compileDiagram_reverts

/-- info: 'Sonatina.compileDiagram_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compileDiagram_short

/-- info: 'Sonatina.Checks.EvmFunctionSound.addWordsCode' does not depend on any axioms -/
#guard_msgs in
#print axioms addWordsCode

/-- info: 'Sonatina.Checks.EvmFunctionSound.layout' does not depend on any axioms -/
#guard_msgs in
#print axioms layout

/-- info: 'Sonatina.Checks.EvmFunctionSound.depositCode' does not depend on any axioms -/
#guard_msgs in
#print axioms depositCode

end Sonatina.Checks.EvmFunctionSound
