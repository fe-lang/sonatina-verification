import Sonatina.EvmFallthroughSound
import Sonatina.Checks.EvmLower

/-!
# Checks of the fallthrough in a listing of EVM code

1. The listing with fallthrough (`fallthrough`) of four small listings: a jump to the label of
   the next binder with no other reference to the label, the same jump with one more reference
   to the label, a binder with no reference to its label and no jump before it, and a jump
   before the binder of another label.
2. The pass on the listings of three diagrams of `Sonatina.Checks.EvmLower` (the increment, the
   loop, and the shared addition): the numbers of the points, of the binders, and of the jumps
   before and after the pass, the sizes of the two listings, and the bytes of the code after
   the pass.
3. Runs of the machine (`Machine.run`) on the code of the loop, of the shared addition, and of
   the storage update before and after the pass, with a `RETURN` of the output word after it:
   the same end of the two runs, a return or a revert, and the two bounds of the gas.
4. The theorem `fallthrough_ends` at the loop and at the shared addition, with each condition
   by computation.
5. Axiom audit of the definitions of `Sonatina.EvmFallthrough` and
   `Sonatina.EvmFallthroughSound`, and of the theorems `Elides.ends` and `fallthrough_ends`.

The kernel compares the two sides of each equality.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmFallthrough

open Sonatina.Checks.EvmLower (listing addOne sumLoop sharedAdd storeUpdate storage)

/-! ### Small listings -/

/-- The numbers of the opcodes, of the binders, of the jumps, of the jumps on a flag, and of
the pushes of an address of a listing. -/
def kinds {L : Type} : List (Point evmTarget L) → Nat × Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0, 0)
  | .plain _ :: l => let k := kinds l; (k.1 + 1, k.2)
  | .ret _ _ :: l => let k := kinds l; (k.1 + 1, k.2)
  | .label _ :: l => let k := kinds l; (k.1, k.2.1 + 1, k.2.2)
  | .jump .goto _ :: l => let k := kinds l; (k.1, k.2.1, k.2.2.1 + 1, k.2.2.2)
  | .jump .iftrue _ :: l => let k := kinds l; (k.1, k.2.1, k.2.2.1, k.2.2.2.1 + 1, k.2.2.2.2)
  | .jump .pushLabel _ :: l =>
      let k := kinds l; (k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2 + 1)

/-- A jump to the label of the next binder, with no other reference to the label. -/
def soleJump : List (Point evmTarget Nat) :=
  [.plain .push0, .jump .goto 1, .label 1, .plain .pop, .plain .stop]

/-- The pass removes the jump and the binder. -/
example : fallthrough soleJump = [.plain .push0, .plain .pop, .plain .stop] := rfl

example : (assemble soleJump : List Opcode) =
    [.push0, pushAddress 5, .jump, .jumpdest, .pop, .stop] := by decide +kernel
example : (assemble (fallthrough soleJump) : List Opcode) = [.push0, .pop, .stop] := by
  decide +kernel

/-- A jump to the label of the next binder, with a jump on a flag to the same label. -/
def sharedLabel : List (Point evmTarget Nat) :=
  [.plain .push0, .jump .iftrue 1, .jump .goto 1, .label 1, .plain .stop]

/-- The pass removes the jump and keeps the binder. -/
example : fallthrough sharedLabel =
    [.plain .push0, .jump .iftrue 1, .label 1, .plain .stop] := rfl

example : (assemble (fallthrough sharedLabel) : List Opcode) =
    [.push0, pushAddress 5, .jumpi, .jumpdest, .stop] := by decide +kernel

/-- A block with no reference to its label and no jump before its binder. -/
def unreached : List (Point evmTarget Nat) :=
  [.plain .push0, .plain .stop, .label 1, .plain .push0, .plain .stop]

/-- The pass keeps the binder. -/
example : fallthrough unreached = unreached := rfl

example : binders (fallthrough unreached) = [1] := by decide +kernel
example : references (fallthrough unreached) = [] := by decide +kernel

/-- A jump before the binder of another label. -/
def otherLabel : List (Point evmTarget Nat) :=
  [.jump .goto 2, .label 1, .plain .stop, .label 2, .plain .stop]

/-- The pass keeps the jump and the two binders. -/
example : fallthrough otherLabel = otherLabel := rfl

example : kinds (fallthrough otherLabel) = (2, 2, 1, 0, 0) := by decide +kernel
example : (assemble (fallthrough otherLabel) : List Opcode) =
    [pushAddress 6, .jump, .jumpdest, .stop, .jumpdest, .stop] := by decide +kernel

/-- Each of the four listings after the pass has a type from the empty stack, for labels with
the empty stack. -/
example : [soleJump, sharedLabel, unreached, otherLabel].all
    (fun l => wellShaped (fun _ => []) [] [] (fallthrough l)) = true := by decide +kernel

/-! ### The listings of three diagrams -/

/-- The code of the increment after the pass: the two opcodes of its boxes. -/
example : (assemble (fallthrough (listing addOne)) : List Opcode) =
    [.push ⟨0, by decide⟩ 1, .add] := by decide +kernel

example : kinds (listing addOne) = (2, 3, 3, 0, 0) := by decide +kernel
example : kinds (fallthrough (listing addOne)) = (2, 0, 0, 0, 0) := by decide +kernel
example : listingSize (listing addOne) = 18 := by decide +kernel
example : listingSize (fallthrough (listing addOne)) = 3 := by decide +kernel

/-- The loop: the pass removes five jumps and four binders. The binder of the branch box, the
head of the loop, has the reference of the back edge, and the pass keeps it. -/
example : kinds (listing sumLoop) = (45, 7, 7, 1, 0) := by decide +kernel
example : kinds (fallthrough (listing sumLoop)) = (45, 3, 2, 1, 0) := by decide +kernel
example : (listing sumLoop).length = 60 := by decide +kernel
example : (fallthrough (listing sumLoop)).length = 51 := by decide +kernel
example : listingSize (listing sumLoop) = 85 := by decide +kernel
example : listingSize (fallthrough (listing sumLoop)) = 61 := by decide +kernel

/-- The bytes of the loop after the pass. The head of the loop is the `JUMPDEST` at `0x08`,
the jump on the flag goes to the body at `0x16`, the code of the flag zero has the jump to the
exit at `0x3c`, and the back edge is the jump to `0x08`. -/
example : encode (assemble (fallthrough (listing sumLoop))) =
    [ 0x5f, 0x81, 0x81, 0x83, 0x92, 0x50, 0x92, 0x50,
      0x5b, 0x61, 0x00, 0x16, 0x57,
      0x81, 0x90, 0x50, 0x90, 0x50, 0x61, 0x00, 0x3c, 0x56,
      0x5b, 0x81, 0x81, 0x82, 0x92, 0x50, 0x92, 0x50, 0x01,
      0x80, 0x82, 0x91, 0x50, 0x91, 0x50, 0x60, 0x01,
      0x82, 0x81, 0x83, 0x92, 0x50, 0x92, 0x50, 0x92, 0x50, 0x03,
      0x80, 0x82, 0x82, 0x92, 0x50, 0x92, 0x50, 0x61, 0x00, 0x08, 0x56,
      0x5b ] := by decide +kernel

/-- The shared addition: the pass removes three jumps and one binder. -/
example : kinds (listing sharedAdd) = (17, 8, 7, 1, 2) := by decide +kernel
example : kinds (fallthrough (listing sharedAdd)) = (17, 7, 4, 1, 2) := by decide +kernel
example : (listing sharedAdd).length = 35 := by decide +kernel
example : (fallthrough (listing sharedAdd)).length = 31 := by decide +kernel
example : listingSize (listing sharedAdd) = 63 := by decide +kernel
example : listingSize (fallthrough (listing sharedAdd)) = 50 := by decide +kernel

/-- The bytes of the shared addition after the pass. The arm of the branch at `0x11` has no
jump to the shared code at `0x1b`: its last opcode is before the `JUMPDEST` of the shared
code. The subtraction at `0x30` has no jump to the exit at `0x31`. -/
example : encode (assemble (fallthrough (listing sharedAdd))) =
    [ 0x61, 0x00, 0x11, 0x57,
      0x80, 0x81, 0x82, 0x92, 0x50, 0x61, 0x00, 0x24, 0x91, 0x61, 0x00, 0x1b, 0x56,
      0x5b, 0x80, 0x81, 0x82, 0x92, 0x50, 0x61, 0x00, 0x1f, 0x91,
      0x5b, 0x01, 0x90, 0x56,
      0x5b, 0x61, 0x00, 0x29, 0x56,
      0x5b, 0x61, 0x00, 0x2f, 0x56,
      0x5b, 0x02, 0x61, 0x00, 0x31, 0x56,
      0x5b, 0x03,
      0x5b ] := by decide +kernel

/-! ### Runs of the machine before and after the pass -/

/-- The `RETURN` of the word on top of the stack. -/
def epilogue : List (Point evmTarget EvmLabel) :=
  Sonatina.EvmLower.plainPoints [.push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret]

/-- The code of a diagram with the `RETURN` of its output word. -/
def before (w : WiringDiagram evmSig) : List Opcode :=
  assemble (listing w ++ epilogue)

/-- The code of a diagram after the pass, with the `RETURN` of its output word. -/
def after (w : WiringDiagram evmSig) : List Opcode :=
  assemble (fallthrough (listing w) ++ epilogue)

/-- The run of the machine on a program from the argument words as the stack: the bound of the
gas, and the returned words or `none` for a revert. -/
def runOf (code : List Opcode) (fuel : Nat) (args : List Nat) (σ : Nat → Nat) :
    Option (Nat × Option (List Nat)) :=
  (Machine.run ⟨0, 0, fun _ => 0⟩ code fuel ⟨0, args, [], σ⟩).map fun p => (p.1, p.2.map (·.1))

example : before sumLoop = Sonatina.Checks.EvmLower.program sumLoop := rfl

example : codeSize (before sumLoop) = 91 := by decide +kernel
example : codeSize (after sumLoop) = 67 := by decide +kernel

example : runOf (before sumLoop) 400 [4] (fun _ => 0) = some (692, some [10]) := by
  decide +kernel
example : runOf (after sumLoop) 400 [4] (fun _ => 0) = some (525, some [10]) := by
  decide +kernel

example : runOf (before sumLoop) 400 [0] (fun _ => 0) = some (96, some [0]) := by
  decide +kernel
example : runOf (after sumLoop) 400 [0] (fun _ => 0) = some (73, some [0]) := by
  decide +kernel

example : runOf (before sharedAdd) 400 [1, 5] (fun _ => 0) = some (115, some [50]) := by
  decide +kernel
example : runOf (after sharedAdd) 400 [1, 5] (fun _ => 0) = some (92, some [50]) := by
  decide +kernel

example : runOf (before sharedAdd) 400 [0, 5] (fun _ => 0) = some (112, some [5]) := by
  decide +kernel
example : runOf (after sharedAdd) 400 [0, 5] (fun _ => 0) = some (89, some [5]) := by
  decide +kernel

/-- The storage update with the slot `5` and the array `[1, 2, 3]`: a run that returns, and a
run with an index outside the array that ends with a revert. -/
example : runOf (before storeUpdate) 400 [1, 7] (storage 5 [1, 2, 3]) =
    some (48633, some [12]) := by decide +kernel
example : runOf (after storeUpdate) 400 [1, 7] (storage 5 [1, 2, 3]) =
    some (48549, some [12]) := by decide +kernel

example : runOf (before storeUpdate) 400 [3, 7] (storage 5 [1, 2, 3]) = some (57, none) := by
  decide +kernel
example : runOf (after storeUpdate) 400 [3, 7] (storage 5 [1, 2, 3]) = some (45, none) := by
  decide +kernel

/-! ### The theorem of the pass -/

/-- A run of the code of the loop that ends is a run of its code after the pass with the same
end and a bound of the gas that is not larger. -/
example {cd : CallData} {n : Nat} {mem : List Nat} {σ : Nat → Nat} {g : Nat}
    {r : Option (List Nat × (Nat → Nat))}
    (h : Machine.Ends cd (before sumLoop) ⟨0, [n], mem, σ⟩ g r) :
    ∃ g', g' ≤ g ∧ Machine.Ends cd (after sumLoop) ⟨0, [n], mem, σ⟩ g' r :=
  have hshape : wellShaped (T := evmTarget) Prod.snd (Entry.words 1) []
      ([] ++ fallthrough (listing sumLoop) ++ epilogue) = true := by decide +kernel
  fallthrough_ends (pre := []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hshape h

/-- A run of the code of the shared addition that ends is a run of its code after the pass
with the same end and a bound of the gas that is not larger. -/
example {cd : CallData} {c n : Nat} {mem : List Nat} {σ : Nat → Nat} {g : Nat}
    {r : Option (List Nat × (Nat → Nat))}
    (h : Machine.Ends cd (before sharedAdd) ⟨0, [c, n], mem, σ⟩ g r) :
    ∃ g', g' ≤ g ∧ Machine.Ends cd (after sharedAdd) ⟨0, [c, n], mem, σ⟩ g' r :=
  have hshape : wellShaped (T := evmTarget) Prod.snd (Entry.words 2) []
      ([] ++ fallthrough (listing sharedAdd) ++ epilogue) = true := by decide +kernel
  fallthrough_ends (pre := []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hshape h

/-! ### Axiom audit -/

/-- info: 'Sonatina.Elides' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides

/-- info: 'Sonatina.bindsFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.bindsFirst

/-- info: 'Sonatina.elideWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.elideWith

/-- info: 'Sonatina.fallthrough' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.fallthrough

/-- info: 'Sonatina.Elides.EntryRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.EntryRel

/-- info: 'Sonatina.Elides.StackRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.StackRel

/-- info: 'Sonatina.Elides.StepRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.StepRel

/-- info: 'Sonatina.Elides.Addressed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.Addressed

/-- info: 'Sonatina.Elides.RetRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.RetRel

/-- info: 'Sonatina.Elides.Sim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.Sim

/-- info: 'Sonatina.Elides.Follows' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.Follows

/-- info: 'Sonatina.Elides.Elision' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Elides.Elision

/-- info: 'Sonatina.Checks.EvmFallthrough.kinds' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmFallthrough.kinds

/-- info: 'Sonatina.Elides.ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.Elides.ends

/-- info: 'Sonatina.fallthrough_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.fallthrough_ends

end Sonatina.Checks.EvmFallthrough
