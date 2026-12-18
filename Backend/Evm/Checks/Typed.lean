import Backend.Evm.Lower
import Backend.Evm.Driver
import Backend.Evm.Storage

/-!
# Label binding and checked EVM layout

The complete programs start with an empty stack and memory. They consume the actual
assembly result, with an explicit step budget. Bounds are accumulated by
`Machine.run` along the path taken.
-/

set_option autoImplicit false
namespace Sonatina.Checks.Typed

open Sonatina.Binding Sonatina.Typed

/-! ## Kernel reduction under wrappers -/

private def difference (args : Nat × Nat) : Nat :=
  wrap256 (wordMod + wrap256 args.1 - wrap256 args.2)

private def conditionalWord : Bool → Nat → Nat
  | true, x => x
  | false, _ => 0

/-- Both a simple wrapper and the compiler's word layout reduce by conversion
with open operands. No arithmetic rewriting is needed. -/
theorem subWrappers (args : Nat × Nat) (P : Nat → Prop)
    (h : P (wrap256 (wordMod + wrap256 args.1 - wrap256 args.2))) :
    P (conditionalWord true (difference args)) ∧
    P ((Lower.enc (S := Unit) (.base ()) (difference args)).headD 0) :=
  ⟨h, h⟩

theorem encodedSub (args : Nat × Nat) (cd : CallData) (s : List Nat) :
    Runs (.sub (h := s.length)) cd (args.1 :: args.2 :: s)
      (Lower.enc (S := Unit) (.base ()) (difference args) ++ s) 3 :=
  Runs.sub (x := args.1) (y := args.2) rfl

private abbrev w : Fin 32 := ⟨0, by decide⟩
private abbrev Closed := Fragment 0 none ⟨[], []⟩
private abbrev Result := Option (Nat × Outcome)

def runAt (p : Closed) (cd : CallData) (fuel : Nat) (m : Machine) : Result :=
  (assemble p).bind fun code => Machine.run cd code fuel m

private def charge (g : Nat) (r : Result) := r.map fun p => (g + p.1, p.2)

private def charges : List Nat → Result → Result
  | [], r => r
  | g :: gs, r => charge g (charges gs r)

private def returnWord : Fragment 1 none ⟨[], []⟩ :=
  .next .push0 (.next .mstore (.next (.push w 32) (.next .push0 .ret)))

private def dispatch : Fragment 0 (some 0) ⟨[], [0]⟩ :=
  .before .push0 (.before .calldataload (.jumpi w))

/-- Add the second calldata word to the arm's result, then return the sum. -/
private def suffix : Fragment 1 none ⟨[], []⟩ :=
  .next (.push w 32) (.next .calldataload (.next .add returnWord))

private def arm (n : Nat) : Fragment 0 none ⟨[], [1]⟩ :=
  .before (.push w n) (.jump w)

/-- The test imports the other arm. Both arms import a height-one continuation. -/
def shared : Closed :=
  let first : Fragment 0 none ⟨[], [0, 1]⟩ :=
    .seq dispatch (.parallel .nil (.left (.right .nil))) (arm 1)
  let arms : Fragment 0 none ⟨[], [1]⟩ :=
    .block first (.link (.right (.left .nil)) (.both .nil)) (arm 2)
  .block arms .forward suffix

def duplicated : Closed :=
  .block (.next dispatch (.next (.push w 1) suffix)) .forward (.next (.push w 2) suffix)

theorem sizes : (assemble shared).map codeSize = some 27 ∧
    (assemble duplicated).map codeSize = some 30 := ⟨rfl, rfl⟩

/-- Byte 10 starts the second arm. Byte 16 starts the single shared continuation. -/
theorem targets : (assemble shared).map (fun code =>
    (nth? code 2, nth? code 5, nth? code 9, jumpTarget code 10, jumpTarget code 16)) =
      some (some (.push w 10), some (.push w 16), some (.push w 16), some 7, some 11) := rfl

private def layout (share : Bool) := if share then shared else duplicated

def outcome (cd : CallData) (st : Nat → Nat) (n : Nat) :=
  Outcome.returned (beBytes 32 (wrap256 (wrap256 (cd.word 32) + n))) st []

private def tailPC (share nz : Bool) := if share then 12 else if nz then 15 else 5

private theorem runTail (share nz : Bool) (cd : CallData) (st : Nat → Nat) (fuel : Nat) :
    runAt (layout share) cd (fuel + 8) ⟨tailPC share nz, [if nz then 2 else 1], World.entry st⟩ =
      some (22, outcome cd st (if nz then 2 else 1)) := by
  cases share <;> cases nz <;> with_unfolding_all rfl

def gas (flag : Nat) := if flag = 0 then 43 else 44

private theorem fromFlag (share : Bool) (cd : CallData) (st : Nat → Nat) (flag : Nat) :
    charges [2, 3] (runAt (layout share) cd 15 ⟨2, [flag], World.entry st⟩) =
      some (gas flag + (if share then 12 else 0), outcome cd st (if flag = 0 then 1 else 2)) := by
  with_unfolding_all
    cases share <;> cases flag
    · exact congrArg (charges [2, 3, 3, 10, 3]) (runTail false false cd st 4)
    · exact congrArg (charges [2, 3, 3, 10, 1, 3]) (runTail false true cd st 3)
    · exact congrArg (charges [2, 3, 3, 10, 3, 3, 8, 1]) (runTail true false cd st 1)
    · exact congrArg (charges [2, 3, 3, 10, 1, 3, 3, 8, 1]) (runTail true true cd st 0)

/-- Both layouts return the same 256-bit sum and preserve storage. Sharing
saves three bytes and adds twelve units of gas on either path. -/
theorem sameResult (cd : CallData) (st : Nat → Nat) :
    let flag := wrap256 (cd.word 0)
    let answer := outcome cd st (if flag = 0 then 1 else 2)
    runAt shared cd 17 ⟨0, [], World.entry st⟩ = some (gas flag + 12, answer) ∧
    runAt duplicated cd 17 ⟨0, [], World.entry st⟩ = some (gas flag, answer) := by
  with_unfolding_all
    exact ⟨fromFlag true cd st (wrap256 (cd.word 0)), fromFlag false cd st (wrap256 (cd.word 0))⟩

/-! ## Re-entering a block -/

private def decrement : Fragment 1 (some 1) ⟨[], [1]⟩ :=
  .before (.push w 1) (.before (.swap ⟨0, by decide⟩ (by decide))
    (.before .sub (.before (.dup ⟨0, by decide⟩ (by decide)) (.jumpi w))))

def countdown : Closed :=
  .next (.push w 2) (.next (.seq .jumpdest .backward decrement) returnWord)

theorem backEdge : (assemble countdown).map (fun code =>
    (nth? code 6, jumpTarget code 2)) = some (some (.push w 2), some 1) := rfl

private theorem finish (cd : CallData) (st : Nat → Nat) :
    runAt countdown cd 5 ⟨8, [0], World.entry st⟩ = some (13, .returned (beBytes 32 0) st []) := by
  with_unfolding_all rfl

private theorem lastIteration (cd : CallData) (st : Nat → Nat) :
    runAt countdown cd 12 ⟨1, [1], World.entry st⟩ = some (39, .returned (beBytes 32 0) st []) := by
  with_unfolding_all exact congrArg (charges [1, 3, 3, 3, 3, 3, 10]) (finish cd st)

/-- The first JUMPI takes the backward edge with one word. The second falls through. -/
theorem twoIterations (cd : CallData) (st : Nat → Nat) :
    runAt countdown cd 20 ⟨0, [], World.entry st⟩ = some (68, .returned (beBytes 32 0) st []) := by
  with_unfolding_all exact congrArg (charges [3, 1, 3, 3, 3, 3, 3, 10]) (lastIteration cd st)

/-! ## Byte and stack boundaries -/

private def pad : Nat → Fragment 0 (some 0) ⟨[], []⟩
  | 0 => .next (.push ⟨12, by decide⟩ 0) .pop
  | n + 1 => .next (.push ⟨31, by decide⟩ 0) (.next .pop (pad n))

private def edge (height : Nat) (width : Fin 32) : Fragment height none ⟨[], []⟩ :=
  .block (.jump width) .forward .stop

private def far (width : Fin 32) : Closed := .next (pad 7) (edge 0 width)

/-- Seven PUSH32/POP pairs plus PUSH13/POP occupy 253 bytes. PUSH1/JUMP then
places its own destination exactly at the first unrepresentable address. -/
theorem tooFar : (pad 7).byteSize = 253 ∧ (far w).byteSize = 258 ∧
    assemble (far w) = none := ⟨rfl, rfl, rfl⟩

theorem widened : (assemble (far ⟨1, by decide⟩)).map (fun code =>
    (nth? code 16, jumpTarget code 257)) =
      some (some (.push ⟨1, by decide⟩ 257), some 18) := rfl

/-- The driver must reject a program that lowers but fails relocation.
Widening the PUSH makes its encoded length available to the cost function. -/
private def relocation : Sonatina.Typed.Driver.Target (Fin 32) Unit where
  Lowered _ := Closed
  lower w := .ok (far w)
  fragment x := x
  gas _ := ()

theorem priceAfterAssembly :
    relocation.prepare w = .error ⟨[], .jumpWidthOverflow⟩ ∧
    (relocation.prepare ⟨1, by decide⟩).toOption.map (fun x => x.val.bytes) = some 259 :=
  ⟨Sonatina.Driver.rejected (by decide +kernel), by decide +kernel⟩

/-- The caller's ten retained words count towards the callee's peak. -/
theorem stackRejected :
    assembleExcept (Fragment.block (.callJump w 1 10 1015) .forward .stop) =
      .error ⟨[], .stackLimit⟩ :=
  Sonatina.Driver.rejected (by decide +kernel)

/-- A store-only provider grants no implicit read on a writable balance.
Its key is taken from the normalized SSTORE operand. -/
theorem writeOnly :
    let allows := WordStorage.permits False (· = 7)
    allows (.sstore (wrap256 (wordMod + 7))) ∧ ¬ allows (.sstore 8) ∧
      ¬ allows (.sload 7) ∧ ¬ allows .log :=
  ⟨rfl, show (8 : Nat) ≠ 7 by decide, fun h => h.1, fun h => h⟩

theorem transientHeight :
    (edge 1023 w).maxStack = 1024 ∧
    assemble (edge 1023 w) = some [.push w 3, .jump, .jumpdest, .stop] ∧
    (edge 1024 w).maxStack = 1025 ∧ assemble (edge 1024 w) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The residual stack of DIV is the input to MOD, whose result is
compared with the next word. The three environment reads grow the stack. -/
private def plainCode : Fragment 4 (some 4) ⟨[], []⟩ :=
  .before (.plain (h := 2) .div) (.before (.plain (h := 1) .mod)
    (.before (.plain (h := 0) .gt) (.before (.plain (h := 1) .caller)
      (.before (.plain (h := 2) .callvalue) (.plain (h := 3) .calldatasize)))))

theorem plainTable (cd : CallData) :
    (assemble plainCode).map encode = some [0x04, 0x06, 0x11, 0x33, 0x34, 0x36] ∧
    Runs plainCode cd [20, 3, 4, 1]
      [wrap256 cd.size, wrap256 cd.callvalue, wrap256 cd.caller, 1] 19 := by
  refine ⟨rfl, ?_⟩
  exact Runs.then (Runs.plain .div (h := 2) (t := [6, 4, 1]) rfl rfl rfl) <|
    Runs.then (Runs.plain .mod (h := 1) (t := [2, 1]) rfl rfl rfl) <|
    Runs.then (Runs.plain .gt (h := 0) (t := [1]) rfl rfl rfl) <|
    Runs.then (Runs.plain .caller (h := 1) (t := [wrap256 cd.caller, 1]) rfl rfl rfl) <|
    Runs.then (Runs.plain .callvalue (h := 2)
      (t := [wrap256 cd.callvalue, wrap256 cd.caller, 1]) rfl rfl rfl)
      (Runs.plain .calldatasize (h := 3) rfl rfl rfl)

/-- The unaligned load reads back exactly the low 256 bits, including
when the displaced last byte occupies a newly allocated second word. -/
theorem unalignedLoad (cd : CallData) (base : World) (x : Nat) :
    let after := { base.expand 1 32 with memory := memWriteWord base.memory 1 x }
    RunsWith (.before (.mstore (h := 0)) (.before (.push w 1) .mload))
      cd (fun _ => False) [1, x] base [wrap256 x] (after.expand 1 32) (some 21) := by
  intro after
  rw [← memReadWord_writeWord base.memory 1 x]
  exact RunsWith.then (RunsWith.mstore (s := []) (x := 1) (y := x) rfl base)
    (RunsWith.then (Runs.withWorld (Runs.push w 1 (s := []) rfl) after)
      (RunsWith.mload (s := []) (x := 1) rfl after))

/-- A source grows the stack. KECCAK256 and LOG3 peak at their
entry heights, including all three topics. -/
theorem operationHeights :
    assemble (.plain (h := 1024) .caller) = none ∧
    assemble (.plain (h := 1023) .caller) = some [.plain .caller] ∧
    (assemble (.keccak256 (h := 1022))).map encode = some [0x20] ∧
    (assemble (.log (h := 1019) ⟨3, by decide⟩)).map encode = some [0xa3] ∧
    assemble (.log (h := 1020) ⟨3, by decide⟩) = none := by decide +kernel

/-- Hash a 64-byte range without any event or storage permission. -/
theorem hashScratch (cd : CallData) (base : World) :
    RunsWith (.keccak256 (h := 0)) cd (fun _ => False) [0, 64] base
      [wrap256 (cd.hash (memReadBytes base.memory 0 64))] (base.expand 0 64) (some 48) :=
  RunsWith.keccak256 (allowed := fun _ => False) (cd := cd) (x := 0) (y := 64) (s := []) rfl base

/-- LOG3 appends one event after the caller's existing log, with topics
in stack order. Only logging is admitted. -/
theorem threeTopics (cd : CallData) (base : World) (a b c : Nat) :
    RunsWith (.log (h := 0) ⟨3, by decide⟩) cd (· = .log) [1, 32, a, b, c] base []
      { base.expand 1 32 with logs := base.logs ++ [⟨[a, b, c], memReadBytes base.memory 1 32⟩] }
      (some 1762) :=
  RunsWith.log ⟨3, by decide⟩ (x := 1) (y := 32) (cd := cd) (allowed := (· = .log))
    (topics := [a,b,c]) (s := []) rfl rfl base rfl

/-- Identical slices and expansion costs have distinct commit semantics. -/
theorem sliceOutcomes (cd : CallData) (base : World) :
    let data := memReadBytes base.memory 1 32
    let cost := expansion base.activeWords 1 32
    Machine.EndsIn cd [.ret] (fun _ => False) ⟨0, [1, 32], base⟩ cost
      (.returned data base.storage base.logs base.transient base.snapshot) ∧
    Machine.EndsIn cd [.revert] (fun _ => False) ⟨0, [1, 32], base⟩ cost (.reverted data) :=
  ⟨runReturnSlice (assemble_placed (f := .ret (h := 0)) rfl) (s := []) rfl cd base 1 32,
   runRevertSlice (assemble_placed (f := .revert (h := 0)) rfl) (s := []) rfl cd base 1 32⟩

/-! ## Equal label types and unequal behavior -/

/-- Only the binding changes. The test and the unconditional jump request
distinct height-zero entries, and both bodies return a single word. -/
private def route (s : Split [0] [0] [0, 0]) : Closed :=
  let test : Fragment 0 none ⟨[], [0, 0]⟩ :=
    .seq dispatch (.parallel .nil (.left (.right .nil))) (.jump w)
  let first : Fragment 0 none ⟨[], [0]⟩ :=
    .block test (.link s (.left .nil)) (.next (.push w 7) returnWord)
  .block first .forward (.next (.push w 42) returnWord)

def intended := route (.left (.right .nil))
def redirected := route (.right (.left .nil))

theorem bothAssemble :
    (assemble intended).map (fun code => (nth? code 2, nth? code 4)) =
      some (some (.push w 17), some (.push w 8)) ∧
    (assemble redirected).map (fun code => (nth? code 2, nth? code 4)) =
      some (some (.push w 8), some (.push w 17)) := ⟨rfl, rfl⟩

private def zeroCall : CallData := .ofWords 0 0 [0]

private theorem runReturns (st : Nat → Nat) :
    runAt intended zeroCall 5 ⟨8, [7], World.entry st⟩ = some (13, .returned (beBytes 32 7) st []) ∧
    runAt redirected zeroCall 5 ⟨15, [42], World.entry st⟩ = some (13, .returned (beBytes 32 42) st []) := by
  constructor <;> with_unfolding_all rfl

theorem differentWords (st : Nat → Nat) :
    runAt intended zeroCall 13 ⟨0, [], World.entry st⟩ = some (46, .returned (beBytes 32 7) st []) ∧
    runAt redirected zeroCall 13 ⟨0, [], World.entry st⟩ = some (46, .returned (beBytes 32 42) st []) := by
  let prefixGas := charges [2, 3, 3, 10, 3, 8, 1, 3]
  with_unfolding_all exact ⟨congrArg prefixGas (runReturns st).1, congrArg prefixGas (runReturns st).2⟩

set_option backward.match.sparseCases false in
theorem notEquivalent :
    ¬ ∀ cd st, (runAt intended cd 13 ⟨0, [], World.entry st⟩).map Prod.snd =
        (runAt redirected cd 13 ⟨0, [], World.entry st⟩).map Prod.snd := by
  intro same
  let st := fun _ : Nat => 0
  have h := same zeroCall st
  rw [(differentWords st).1, (differentWords st).2] at h
  have impossible : (7 : Nat) = 42 :=
    congrArg (fun r => match r with
      | some (.returned bytes _ _ _ _) => readBE 32 bytes
      | _ => 0) h
  exact absurd impossible (by decide)

/-! ## Two references to different destinations of height zero -/

private def gates : Fragment 0 (some 0) ⟨[], [0, 0]⟩ :=
  .seq dispatch (.parallel .nil (.left (.right .nil))) (.before (.push w 1) (.jumpi w))

private def writeSeven : Fragment 0 (some 0) ⟨[0], []⟩ :=
  .next .jumpdest (.next (.push w 7) (.next .push0 .mstore))

private def readWord : Fragment 0 none ⟨[0], []⟩ :=
  .next .jumpdest (.next (.push w 32) (.next .push0 .ret))

/-- The first conditional skips the store, the second enters it. The order
of their references is the reverse of the two entry points in the layout. -/
theorem reassociatedTargets :
    let link : Comp ⟨[], [0, 0]⟩ ⟨[0], []⟩ ⟨[], [0]⟩ :=
      .link (.left (.right .nil)) (.left .nil)
    let expected : List Opcode :=
      [.push0, .calldataload, .push w 15, .jumpi, .push w 1, .push w 10, .jumpi,
       .jumpdest, .push w 7, .push0, .mstore, .jumpdest, .push w 32, .push0, .ret]
    assemble ((gates.seq link writeSeven).seq .forward readWord) = some expected ∧
    assemble (gates.seqAssoc link writeSeven .forward readWord) = some expected ∧
    jumpTarget expected 15 = some 11 ∧ jumpTarget expected 10 = some 7 := by
  dsimp only
  rw [← assemble_seqAssoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Open and mismatched interfaces -/

private def unbound : Fragment 2 none ⟨[], [2]⟩ := .jump w

#guard_msgs (drop info) in
#check_failure assemble unbound

theorem dangling : ¬ ∃ p : Fragment 2 none ⟨[], []⟩,
    (⟨⟨[], [2]⟩, unbound⟩ : (K : LabelIntf Nat) × Fragment 2 none K) = ⟨⟨[], []⟩, p⟩ := by
  rintro ⟨_, h⟩
  have impossible := congrArg (fun x => x.fst.imp.length) h
  cases impossible

/-- Every import would have to receive an address of height one. -/
theorem mismatch : Comp ⟨[], [2]⟩ ⟨[1], []⟩ ⟨[], []⟩ → False := by
  intro c
  have h := c.imports_ok (F := fun _ => Unit) (fun n _ => n = 1)
    ⟨⟩ ((), ⟨⟩) ⟨⟩ True.intro ⟨rfl, True.intro⟩ True.intro
  have impossible : (2 : Nat) = 1 := h.1.1
  exact absurd impossible (by decide)

theorem mismatchedBinding (b : Binds [1] [2] [] []) : False :=
  mismatch (.ordered .pass b .nil .nil)

/-! ## Routing repeated word occurrences -/

private def deepest : (n : Nat) → Cover [0] (List.replicate n 0) (List.replicate (n + 1) 0)
  | 0 => .left .nil
  | n + 1 => .right (deepest n)

/-- SWAP2 alone would leave the other two words reversed. The generated
rotation preserves their order, for every assignment of the three slots. -/
theorem pickThird (cd : CallData) (st : Nat → Nat) (a b c : Nat) :
    let ops : List Opcode := [.swap ⟨0, by decide⟩, .swap ⟨1, by decide⟩]
    (pick (y := 0) (deepest 1)).bind (fun p => assemble p.code) = some ops ∧
    Machine.ReachesIn cd ops (fun _ => False) ⟨0, [a, b, c], World.entry st⟩ 6 ⟨2, [c, a, b], World.entry st⟩ := by
  let p := (pick (y := 0) (deepest 1)).get rfl
  refine ⟨rfl, ?_⟩
  exact p.sound cd (a, b, c, ⟨⟩) (World.entry st) (assemble_placed (f := p.code) rfl)

/-- SWAP16 can reach the seventeenth word. One position deeper requires
a different allocation. -/
theorem pickLimit :
    (pick (y := 0) (deepest 15)).bind (fun p =>
      (assemble p.code).map (fun ops => (codeSize ops, p.code.maxStack, p.gas))) =
        some (16, 17, 48) ∧
    pick (y := 0) (deepest 16) = none := ⟨rfl, rfl⟩

private def sharedAt : (n : Nat) →
    Cover [0] (List.replicate (n + 1) 0) (List.replicate (n + 1) 0)
  | 0 => .both .nil
  | n + 1 => .right (sharedAt n)

/-- DUP16 reaches the sixteenth word. Sharing the seventeenth word
requires a different allocation even though its last use could use SWAP16. -/
theorem dupLimit :
    (pick (y := 0) (sharedAt 14)).bind (fun p => assemble p.code) =
      some [.dup ⟨15, by decide⟩] ∧
    pick (y := 0) (sharedAt 15) = none := ⟨rfl, rfl⟩

/-- Address four is the second of two destinations at the same height.
Transport its precise entry invariant to the importing fragment. -/
theorem intendedEntry :
    let ops : List Opcode := [.push w 4, .jump, .jumpdest, .jumpdest, .stop]
    let inv := fun m : Machine => m.pc = 3 ∧ m.stack.length = 1
    let bind : Comp ⟨[], [1]⟩ ⟨[1], []⟩ ⟨[], []⟩ := .forward
    Entry ops inv 1 (bind.imports (F := fun _ => Nat) ⟨⟩ (4, ⟨⟩) ⟨⟩).1.1 := by
  intro ops inv bind
  have target : Entry ops inv 1 4 :=
    ⟨3, rfl, by decide, fun _ pc height => ⟨pc, height⟩⟩
  exact (Entry.route (b := bind) (code := ops) (Inv := inv) (l := ⟨⟩)
    (r := (4, ⟨⟩)) (i := ⟨⟩) rfl True.intro ⟨target, True.intro⟩ True.intro).2.1.1

/-- The two arms jump to physical frames {0, 6} and {2, 6}. Crossing
unused frames changes the displacement but adds no import. The last
destination must have the same entry height on both paths. -/
theorem compactImports :
    let a : Lower.Imports := [⟨0,3⟩, ⟨5,2⟩]
    let b : Lower.Imports := [⟨2,1⟩, ⟨3,2⟩]
    (Lower.unite a b).map (·.live) = some [⟨0,3⟩, ⟨1,1⟩, ⟨3,2⟩] ∧
    (Lower.unite b a).map (·.live) = some [⟨0,3⟩, ⟨1,1⟩, ⟨3,2⟩] ∧
    (Lower.unite a [⟨6,3⟩]).isSome = false := ⟨rfl,rfl,rfl⟩

namespace Modular

open Sonatina.Sequent

private abbrev T : Ty Unit := .base ()

private inductive Op : Ty Unit → Ty Unit → Type where
  | isz : Op T T
  | flagZero : Op (.sum .one .one) T

private abbrev L : Sig := ⟨Unit, Op, fun _ _ => Empty⟩

private def semantics : PureOp L Lower.V
  | _, _, .isz, x => if wrap256 x = 0 then (1 : Nat) else (0 : Nat)
  | _, _, .flagZero, x => Sum.elim (fun _ => (1 : Nat)) (fun _ => (0 : Nat)) x

private def testZero (h : Nat) : Lower.PureCode (L := L) semantics .isz h :=
  ⟨.iszero, 3, fun _ _ _ hs => Runs.iszero hs⟩

theorem wordModZero (cd : CallData) (st : Nat → Nat) :
    Machine.ReachesIn cd [.iszero] (fun _ => False) ⟨0, [wordMod], World.entry st⟩ 3 ⟨1, [1], World.entry st⟩ :=
  (testZero 0).sound cd wordMod [] rfl (World.entry st) (assemble_placed (code := [.iszero]) (f := (testZero 0).code) rfl)

private def compiler : Lower.PureCompiler (L := L) semantics
  | _, _, .isz, h => some (testZero h)
  | _, _, .flagZero, _ => some ⟨.iszero, 3, by
      intro cd v t ht code pc stop st placed
      cases v <;> exact Runs.iszero ht st placed⟩

/-- A single reference to an adjacent handler needs neither a jump nor
a destination marker. The unused calldata flag is consumed explicitly. -/
private def adjacent : Command L [T, .sum .one .one] [T] :=
  .join (.cut .var (.right (.left .nil))
      (.drop (.cut .var (.left .nil) .covar)))
    (.left (.left .nil)) (.right .nil) (.muTilde (.cut (.prim .isz .var) (.left .nil) .covar))

theorem straightLine :
    (Lower.compile (L := L) (ops := semantics) compiler w adjacent ⟨trivial, trivial⟩).bind
      (fun p => assemble p.fragment) =
    some [.push w 32, .calldataload, .iszero, .iszero, .push0, .calldataload,
      .swap ⟨0, by decide⟩, .pop, .iszero, .push0, .mstore, .push w 32, .push0, .ret] := rfl

/-- At depth one a shared word takes exactly DUP2, including when the
two stack entries have the same type and different values. -/
theorem sharedDepth (cd : CallData) (st : Nat → Nat) (x y : Nat) :
    let code : List Opcode := [.dup ⟨1, by decide⟩]
    let ref : Cover [T] [T] [T] := .both .nil
    (pick (y := T) ref).bind (fun p =>
      (assemble p.code).map fun ops => (ops, codeSize ops, p.gas)) = some (code, 1, 3) ∧
    Machine.ReachesIn cd code (fun _ => False) ⟨0, [x, y], World.entry st⟩ 3 ⟨1, [y, x, y], World.entry st⟩ := by
  let p := (pick (y := T) (.both .nil : Cover [T] [T] [T])).get rfl
  refine ⟨rfl, ?_⟩
  exact p.sound cd (x, y, ⟨⟩) (World.entry st) (assemble_placed (f := p.code) rfl)

/-- The flag is both the discriminant and the right arm's argument.
Only the left arm needs the word. -/
private def select : Command L [T, .sum .one .one] [T] :=
  .cut .var (.right (.both .nil))
    (.caseSum (.drop (.cut .var (.left .nil) .covar)) (.left (.right .nil)) (.both .nil)
      (.drop (.cut (.prim .flagZero .var) (.left .nil) .covar)))

private def generated :=
  Lower.compile (L := L) (ops := semantics) compiler w select ⟨trivial, trivial⟩

private def emitted : List Opcode :=
  [.push w 32, .calldataload, .iszero, .iszero, .push0, .calldataload,
    .dup ⟨1, by decide⟩, .push w 19, .jumpi,
    .swap ⟨0, by decide⟩, .pop, .push0, .mstore, .push w 32, .push0, .ret,
    .jumpdest, .pop, .iszero, .push0, .mstore, .push w 32, .push0, .ret]

/-- The left projection removes the deeper tag with SWAP1 and POP.
The right projection removes just the word with POP. -/
theorem asymmetric : (generated.bind fun p => assemble p.fragment) = some emitted := rfl

/-- Even a discarded storage read would violate the pure compilation
certificate. The prefix may end in either branch of the emitted code. -/
theorem asymmetricNoStorage {cd : CallData} {st : Nat → Nat} {g : Nat} {m : Machine}
    (path : Machine.Reaches cd emitted ⟨0, [], World.entry st⟩ g m) :
    m.access emitted = none := by
  have asm := asymmetric
  cases e : generated with
  | none => rw [e] at asm; cases asm
  | some p =>
    rw [e] at asm
    obtain ⟨_, _, run⟩ := p.confined (code := emitted) asm cd st
    cases next : m.access emitted with
    | none => rfl
    | some _ => exact (run.atReach path next).elim

theorem asymmetricResult (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ 52 ∧ Machine.Ends cd emitted ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (if wrap256 (cd.word 32) = 0 then wrap256 (cd.word 0) else 0)) st []) := by
  have run := Lower.compileWith_sound (L := L) (ops := semantics) compiler w Lower.wordFlag
    select ⟨trivial, trivial⟩ asymmetric cd st
  change ∃ g, g ≤ 52 ∧ Machine.Ends cd emitted _ g
    (.returned (beBytes 32 (ExitVal.get (select.runPure Lower.V semantics _ (Lower.inputs cd)))) st []) at run
  unfold Lower.inputs at run
  by_cases h : wrap256 (cd.word 32) = 0
  · rw [if_pos h] at run ⊢
    exact run
  · rw [if_neg h] at run ⊢
    exact run

set_option backward.match.sparseCases false in
private def runFlag (x flag : Nat) : Option (Nat × Bytes) := do
  let (gas, .returned bytes _ [] _ _) ← Machine.run (.ofWords 0 0 [x, flag])
    emitted 20 ⟨0, [], World.entry (fun _ => 0)⟩ | none
  return (gas, bytes)

theorem asymmetricGas :
    runFlag 41 0 = some (51, beBytes 32 41) ∧
    runFlag 0 1 = some (52, beBytes 32 0) := by decide +kernel

end Modular

namespace Binary

open Sonatina.Sequent

private abbrev T : Ty Unit := .base ()

private inductive Op : Ty Unit → Ty Unit → Type where
  | add : Op (.tensor T T) T

private abbrev L : Sig := ⟨Unit, Op, fun _ _ => Empty⟩

private def ops : PureOp L Lower.V
  | _, _, .add, (x, y) => wrap256 (Nat.add x y)

private def compiler : Lower.PureCompiler (L := L) ops
  | _, _, .add, _ => some ⟨.add, 3, fun cd x _ hs => Runs.add (cd := cd) (x := x.1) (y := x.2) hs⟩

private def input : Lower.Input [T] :=
  ⟨fun cd => (wrap256 (cd.word 0), ⟨⟩), .before .push0 .calldataload, 5,
    fun cd => Runs.then (Runs.push0 (s := []) (cd := cd) rfl) (Runs.calldataload rfl)⟩

/-- One word supplies both arguments to the first ADD and remains live
in its continuation. The second ADD consumes both remaining words. -/
private def triple : Command L [T] [T] :=
  .cut (.prim .add (.pair .var (.both .nil) .var)) (.both .nil)
    (.muTilde (.cut (.prim .add (.pair .var (.right (.left .nil)) .var))
      (.left (.left .nil)) .covar))

private def program :=
  Lower.compileWith (L := L) (ops := ops) compiler w input triple trivial

private def code : List Opcode :=
  [.push0, .calldataload, .dup ⟨0, by decide⟩, .dup ⟨1, by decide⟩, .add,
    .swap ⟨0, by decide⟩, .add, .push0, .mstore, .push w 32, .push0, .ret]

theorem sharedOperands : (program.bind fun p => assemble p.fragment) = some code := rfl

theorem tripleResult (cd : CallData) (st : Nat → Nat) :
    let x := wrap256 (cd.word 0)
    ∃ g, g ≤ 33 ∧ Machine.Ends cd code ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (wrap256 (x + wrap256 (x + x)))) st []) :=
  (program.get (by decide +kernel)).sound (code := code) (by rfl) cd st

end Binary

namespace Payload

open Prelude Prelude.Container Sonatina.Sequent
private abbrev Word : Ty Unit := .base ()
private abbrev Payload : Ty Unit := .sum Word .one
private inductive Event : Ty Unit → Ty Unit → Type where
 | read : Event Word Payload
private abbrev L : Sig := ⟨Unit, fun _ _ => Empty, Event⟩
private abbrev V (_ : Unit) := Nat
private def ops : PureOp L V := fun op => nomatch op
private def machine : Container.Machine (Eff L.Base L.Eff V) Unit Unit
  | (⟨.read, x⟩, _) => .inr (.inl x, ())
private def rt : Lower.Runtime L Unit Unit where
  machine := machine
  spec := DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines _ _ _ := True
  Change _ _ a b := b = a
  Reverts _ _ := False
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := rfl
  trans ab bc := bc.trans ab

/-- The incoming word stays on the stack below a fresh left tag. -/
private def read (n : Nat) : Lower.EffectCode rt Event.read n where
  reply := .returning .push0 (some 2) (by
    intro cd x sent y sent' w _ step _
    change Sum.inr (Sum.inl x, ()) = (Sum.inr (y,sent') : Unit ⊕ (Val V Payload × Unit)) at step
    cases step
    exact ⟨w, trivial, rfl, fun s hs =>
      Runs.withWorld (Runs.push0 (s := x :: s) (congrArg Nat.succ hs)) w⟩)
    (fun _ _ _ _ _ bad => bad.elim)

private def effects : Lower.EffectCompiler rt
  | _, _, .read, h => some (read h)
private def test : Command L [Word] [Word] :=
  .perform .read .var (.both .nil)
    (.muTilde (.cut .var (.left (.right .nil))
      (.drop (.cut .var (.left .nil) .covar))))
private def input : Lower.Input [Word] where
  read cd := (wrap256 (cd.word 0),⟨⟩)
  code := .before .push0 .calldataload
  gas := 5
  sound _ := Runs.then (Runs.push0 (s := []) rfl) (Runs.calldataload rfl)

/-- Both the tag and the payload are dropped before the original word
is returned. A missing request implementation still fails closed. -/
theorem dropped :
    ((Lower.compileRel.{_,_,_,_,_,0} (L := L) (ops := ops) (fun u => nomatch u) effects
      w input test).bind fun p => assemble p.fragment) =
      some [.push0, .calldataload, .dup ⟨0,by decide⟩, .push0, .pop, .pop,
        .push0, .mstore, .push w 32, .push0, .ret] := by decide +kernel

theorem rejected :
    Lower.compileRel.{_,_,_,_,_,0} (L := L) (ops := ops) (rt := rt) (fun u => nomatch u)
      (fun _ _ => none) w input test = none := (rfl)

end Payload

namespace Terminal

open Sonatina.Sequent

private inductive Op : Ty Unit → Ty Unit → Type where
  | fail : Op .one .zero

private abbrev L : Sig := ⟨Unit, fun _ _ => Empty, Op⟩
private def ops : PureOp L Lower.V := fun op => nomatch op

/-- The source owns the first byte of scratch memory as its diagnostic. -/
private def diagnostic : Lower.Runtime L UInt8 Bytes where
  machine q := .inl [q.2]
  spec := Prelude.Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines byte _ world := world.memory 0 = byte
  Change _ _ a b := b = a
  Reverts := Eq
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := rfl
  trans ab bc := bc.trans ab

private def effect : Lower.EffectCompiler diagnostic
  | _, _, .fail, _ =>
    some ⟨.abort (.before (.push w 1) (.before .push0 .revert)) (some 8) (by
      intro cd _ byte e data world _ failed payload ref s hs code pc stop p
      have out : [byte] = data := (Sum.inl.inj failed).trans payload
      obtain ⟨_,size,p⟩ := p.before
      obtain ⟨_,off,rev⟩ := p.before
      have len := Runs.push (cd := cd) w 1 hs world size
      have zero := Runs.push0 (cd := cd) (s := 1 :: s) (congrArg Nat.succ hs) world off
      have endRun := runRevertSlice (allowed := fun _ => False) rev hs cd world 0 1
      rw [← out, ← ref]
      exact ⟨_, Nat.add_le_add_left (memoryGasCap world.activeWords 1) 5,
        (len.trans zero).ends endRun⟩)⟩

private def emit {Δ} (ι : Thin Δ [.one]) (d : Command L [] Δ) :=
  (Lower.compileToExceptIn.{_,_,_,_,_,0} (ops := ops) (fun op => nomatch op) effect w .empty ι d .unit).toOption.bind
    fun p => assemble p.fragment

theorem emptyResult : emit (.keep .nil) (.cut .unit .nil .covar) = some [.stop] := by decide +kernel

theorem abortByte (cd : CallData) (st : Storage) (byte : UInt8) :
    let entry : Machine := ⟨0, [], { World.entry st with memory := fun i => if i = 0 then byte else 0, activeWords := 1 }⟩
    (emit (.skip .nil) (.perform .fail .unit .nil .absurd)).bind (fun code => Machine.run cd code 3 entry) =
      some (5, .reverted [byte]) := by
  have assembled : emit (.skip .nil) (.perform .fail .unit .nil .absurd) =
      some [.push w 1, .push0, .revert] := by decide +kernel
  rw [assembled]
  with_unfolding_all rfl

end Terminal

/-- A one-byte excess rejects even if the extra byte is an immediate. -/
theorem runtimeBoundary {p q : List Opcode} (hp : (encode p).length = 24576)
    (hq : (encode q).length = 24577) :
    Typed.Driver.admitRuntime p = .ok p ∧
    Typed.Driver.admitRuntime q = .error ⟨[],.runtimeSize⟩ := by
  refine ⟨Typed.Driver.admitRuntime_iff.mpr ⟨hp ▸ Nat.le_refl _,rfl⟩,?_⟩
  rw [Typed.Driver.admitRuntime, if_neg]
  intro ok
  have bound := (runtimeFits_iff q).mp ok
  rw [hq] at bound
  exact Nat.not_succ_le_self _ bound

end Sonatina.Checks.Typed
