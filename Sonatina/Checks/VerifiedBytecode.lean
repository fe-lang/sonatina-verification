import Sonatina.VerifiedBytecode
import Sonatina.KernelCompare

/-!
# Checks of verified bytecode and of the link of fragments

A loop moves the words of a source stack onto a destination stack: the binder of its head, the
move of one word, and a jump to the head when the source has a word. The condition of the head
is that the source has a word and that the reverse of the source on the destination is a fixed
list.

1. The verified loop has three forms: the binder joined to the body at the composition that
   binds the reference (`IStar.append`), with the body as one code point before a fragment
   (`IStar.cons'`); the sequence of the three code points at the compositions that the
   decision finds (`Links.find`); and the body alone, an open fragment with the reference.
2. The code points of each form are a bytecode with the listing of the loop.
3. The evidence of the condition of the end, at the run that the search finds from a source of
   two and of three arbitrary words. A jump to the head is one more round of the link, and the
   evidence is the reflexivity at each of its parts.
4. The open body exits at its reference with the condition of the label, and the loop with its
   head as an export has an entry at the binder.
5. A code point with a condition that its step does not give has no verification, a reference
   with no binder stays in the interface, a run with too few rounds has no result, and a run
   from a state with no condition of the head is a state with no step.
6. Axiom audit.

The kernel compares the two sides of each identity. A check of a run gives its term to the
kernel with `kernel_rfl` or `kernel_exact`, and the elaborator does not run the search. A check
where the elaborator compares two terms has `smartUnfolding false`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.VerifiedBytecode

open Prelude
open scoped Prelude

/-! ### A target with a move and a jump -/

inductive Op where
  /-- The first word of the source goes to the destination. -/
  | move

inductive Jmp where
  /-- A jump when the source has a word. -/
  | ifMore

/-- A target with one instruction with no label and one jump. -/
def target : Target where
  Entry := Unit
  Plain := Op
  Jump := Jmp
  Out := Unit
  plainPost := fun _ ψ => some (some ψ)
  jumpPost := fun _ _ ψ => some (some ψ)
  retPost := fun _ _ _ => none
  plainSize := fun _ => 1
  jumpSize := fun _ => 1
  labelSize := 1
  plainOut := fun _ => [()]
  jumpOut := fun _ _ => [()]
  labelOut := [()]

/-- The state: a source stack and a destination stack. -/
abbrev St : Type := List Nat × List Nat

def move : St → Unit ⊕ (Option Nat × St)
  | (x :: xs, ys) => .inr (none, (xs, x :: ys))
  | ([], _) => .inl ()

def ifMore : St → Unit ⊕ (Bool × St)
  | ([], ys) => .inr (false, ([], ys))
  | (x :: xs, ys) => .inr (true, (x :: xs, ys))

/-- The move has no step on an empty source. -/
def sem : target.Semantics St Unit where
  plain := fun _ => move
  jump := fun _ _ => ifMore
  stuck := ()

/-! ### The conditions -/

def revApp : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => revApp xs (x :: ys)

def NonEmpty : List Nat → Type
  | [] => Empty
  | _ :: _ => Unit

/-- The conditions: the head of the loop, the point after the move, and the end. -/
inductive Assn where
  | loop
  | mid
  | done

/-- The label of the head of the loop. -/
inductive Lbl where
  | head
  deriving DecidableEq

section

variable (t : List Nat)

def holds : Assn → St → Type
  | .loop, s => NonEmpty s.1 × (revApp s.1 s.2 ≡ t)
  | .mid, s => revApp s.1 s.2 ≡ t
  | .done, s => (s.1 ≡ []) × (s.2 ≡ t)

end

abbrev specOf : Lbl → Assn := fun _ => .loop

/-- No stop has a condition: a verified run has no state with no step. -/
abbrev Stop : Unit → Type := fun _ => Empty

abbrev shape : Lbl → List target.Entry := fun _ => []

abbrev addr : Lbl → Nat := fun _ => 0

/-! ### The bytecode -/

theorem moveTyped : target.PlainTyped Op.move [] [] := rfl

theorem ifMoreTyped (ℓ : Lbl) : target.JumpTyped Jmp.ifMore (shape ℓ) [] [] := rfl

/-- The body: the move, and then the jump with its reference. -/
def bodyCode {K : Intf Lbl} (r : Import (Own [Lbl.head]) K) : Bytecode target shape [] [] K :=
  IStar.cons'
    { px := Code.instr (Import.imports (.plain Op.move moveTyped .refl))
      sep := PRSA.idLeft K
      qx := Bytecode.jump Jmp.ifMore (ifMoreTyped _) r }

/-- The closed loop: the binder of the head binds the reference of the body. -/
def loopCode : Bytecode target shape [] [] ⟨[], []⟩ :=
  IStar.append ((freshLabel Lbl.head).map Bytecode.bind bodyCode)

/-- The listing of the loop. -/
def loopListing : List (Point target Lbl) :=
  [.label .head, .plain .move, .jump .ifMore .head]

example : loopCode.listing = loopListing := rfl

/-! ### 1. The verified loop -/

section

variable (t : List Nat)

abbrev VP : List Unit × Assn → List Unit × Assn → Intf Lbl → Type :=
  VerifiedPoint shape addr sem (holds t) specOf Stop

abbrev VB : List Unit × Assn → List Unit × Assn → Intf Lbl → Type :=
  VerifiedBytecode shape addr sem (holds t) specOf Stop

def moveOk : (s : St) → holds t .loop s →
    VerifiedPoint.PlainPost (holds t) Stop () .mid (move s)
  | (_ :: _, _), h => h.2
  | ([], _), h => h.1.elim

def ifMoreOk : (s : St) → holds t .mid s →
    VerifiedPoint.JumpPost (holds t) specOf Stop .done Lbl.head (ifMore s)
  | ([], _), h => (.refl, h)
  | (_ :: _, _), h => ((), h)

def vMove : VP t ([], .loop) ([], .mid) ⟨[], []⟩ :=
  VerifiedPoint.plain Op.move moveTyped (moveOk t)

def vJump {K : Intf Lbl} (r : Import (Own [Lbl.head]) K) : VP t ([], .mid) ([], .done) K :=
  VerifiedPoint.jump Jmp.ifMore Lbl.head (ifMoreTyped _) r (ifMoreOk t)

def vBind {K : Intf Lbl} (e : Export (Own [Lbl.head]) K) : VP t ([], .loop) ([], .loop) K :=
  VerifiedPoint.label Lbl.head e (fun _ h => h) (fun _ h => h)

/-- The open fragment of the body, with the reference to the head of the loop: one code point
before a fragment (`IStar.cons'`). -/
def vBody {K : Intf Lbl} (r : Import (Own [Lbl.head]) K) : VB t ([], .loop) ([], .done) K :=
  IStar.cons' { px := vMove t, sep := PRSA.idLeft K, qx := IStar.single (vJump t r) }

/-- The closed loop: the join of the binder and the body (`IStar.append`) at the composition
where the binder binds the reference. -/
def vLoop : VB t ([], .loop) ([], .done) ⟨[], []⟩ :=
  IStar.append
    ((freshLabel Lbl.head).map (fun e => IStar.single (vBind t e)) (fun r => vBody t r))

/-- The three code points of the loop, with no composition. -/
def unlinked : Unlinked (VP t) ([], .loop) ([], .done) :=
  .cons (vBind t (Export.exports .refl)) <|
  .cons (vMove t) <|
  .cons (vJump t (Import.imports .refl)) <|
  .nil

/-- The compositions of the interfaces of the three code points, from the decision. -/
def links : (K : Intf Lbl) × Links [⟨[Lbl.head], []⟩, ⟨[], []⟩, ⟨[], [Lbl.head]⟩] K :=
  (Links.find [] _).get rfl

/-- The decision finds the closed interface. -/
example : links.1 ≡ ⟨[], []⟩ := .refl

/-- The loop at the compositions of the decision. -/
def vLinked : VB t ([], .loop) ([], .done) links.1 :=
  (unlinked t).chain links.2

/-! ### 2. The code points are the bytecode -/

set_option smartUnfolding false in
example : VerifiedBytecode.plain (vLoop t) ≡ loopCode := .refl

set_option smartUnfolding false in
example {K : Intf Lbl} (r : Import (Own [Lbl.head]) K) :
    VerifiedBytecode.plain (vBody t r) ≡ bodyCode r := .refl

example : (VerifiedBytecode.plain (vLinked t)).listing = loopListing := rfl

end

/-! ### 3. The evidence at the run that the search finds -/

section

variable (x y z : Nat) (d : List Nat)

/-- The run of the loop from a source of two words has two rounds of the body, and its end has
the two words on the destination. -/
example :
    (VerifiedBytecode.runner 5 (vLoop (y :: x :: d)) (none, ([x, y], d))).map (fun r => r.1) ≡
      some (.inr (none, ([], y :: x :: d))) := by
  kernel_rfl

/-- The evidence of the condition of the end, at the run of two rounds. -/
def loopEvidence : (([] : List Nat) ≡ []) × (y :: x :: d ≡ y :: x :: d) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (vLoop (y :: x :: d)))
    (VerifiedBytecode.runner 5 (vLoop (y :: x :: d))) (none, ([x, y], d)) ((), .refl)

example : (loopEvidence x y d).1 ≡ .refl := by kernel_rfl

example : (loopEvidence x y d).2 ≡ .refl := by kernel_rfl

/-- Three words: three rounds of the body. -/
def loopEvidence3 : (([] : List Nat) ≡ []) × (z :: y :: x :: d ≡ z :: y :: x :: d) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (vLoop (z :: y :: x :: d)))
    (VerifiedBytecode.runner 7 (vLoop (z :: y :: x :: d))) (none, ([x, y, z], d)) ((), .refl)

example : (loopEvidence3 x y z d).2 ≡ .refl := by kernel_rfl

/-- The loop at the compositions of the decision has the same evidence. -/
def linkedEvidence : (([] : List Nat) ≡ []) × (y :: x :: d ≡ y :: x :: d) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (vLinked (y :: x :: d)))
    (VerifiedBytecode.runner 5 (vLinked (y :: x :: d))) (none, ([x, y], d)) ((), .refl)

example : (linkedEvidence x y d).2 ≡ .refl := by kernel_rfl

set_option smartUnfolding false in
/-- The runs of the code points of the verified loop are its runs. The statement has `.refl` at
an identity of two fragments, and the elaborator compares them. -/
example : VerifiedBytecode.runsPlain (vLoop (y :: x :: d)) ≡ .refl := by kernel_rfl

/-! ### 4. The open body, and an entry at a binder -/

/-- The body with its reference to the head of the loop. -/
abbrev openBody (t : List Nat) : VB t ([], .loop) ([], .done) ⟨[], [Lbl.head]⟩ :=
  vBody t (Import.imports .refl)

/-- From a source of two words, the body exits at its reference. -/
example :
    (VerifiedBytecode.runner 3 (openBody (y :: x :: d)) (none, ([x, y], d))).map
        (fun r => r.1) ≡
      some (.inr (some ⟨Lbl.head, .here⟩, ([y], x :: d))) := by
  kernel_rfl

/-- The evidence of the condition of the label at the exit. -/
def openEvidence : NonEmpty [y] × (revApp [y] (x :: d) ≡ y :: x :: d) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (openBody (y :: x :: d)))
    (VerifiedBytecode.runner 3 (openBody (y :: x :: d))) (none, ([x, y], d)) ((), .refl)

example : (openEvidence x y d).2 ≡ .refl := by kernel_rfl

/-- From a source of one word, the body goes to its end. -/
example :
    (VerifiedBytecode.runner 3 (openBody (x :: d)) (none, ([x], d))).map (fun r => r.1) ≡
      some (.inr (none, ([], x :: d))) := by
  kernel_rfl

/-- The binder with the body after it, where the label stays an export: the composition binds
the reference of the body. -/
def bound : Comp (⟨[Lbl.head], []⟩ : Intf Lbl) ⟨[], [Lbl.head]⟩ ⟨[Lbl.head], []⟩ :=
  { b₁ := { imp := Split.idLeft [Lbl.head]
            exp := .cons rfl (.ins .here) (.ins .here) .here .nil }
    b₂ := { imp := .nil, exp := .nil }
    exp := Split.idRight [Lbl.head]
    imp := .nil }

/-- The loop with its head as an export. -/
def exported (t : List Nat) : VB t ([], .loop) ([], .done) ⟨[Lbl.head], []⟩ :=
  IStar.concat (IStar.single (vBind t (Export.exports .refl))) bound (openBody t)

/-- The run from the entry at the binder, with a source of two words. -/
def exportedEvidence : (([] : List Nat) ≡ []) × (y :: x :: d ≡ y :: x :: d) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (exported (y :: x :: d)))
    (VerifiedBytecode.runner 5 (exported (y :: x :: d)))
    (some ⟨Lbl.head, .here⟩, ([x, y], d)) ((), .refl)

example : (exportedEvidence x y d).2 ≡ .refl := by kernel_rfl

/-! ### 5. Negative checks -/

/-- A run with too few rounds of the link has no result. -/
example :
    (VerifiedBytecode.runner 2 (vLoop (y :: x :: d)) (none, ([x, y], d))).map (fun r => r.1) ≡
      none := by
  kernel_rfl

/-- A reference with no binder stays in the interface: the decision finds an interface with
the import. -/
example :
    (Links.find [] [(⟨[], []⟩ : Intf Lbl), ⟨[], [Lbl.head]⟩]).map (fun r => r.1) ≡
      some ⟨[], [Lbl.head]⟩ := .refl

/-- The move has no verification from the condition after the move: its step on an empty
source has no condition. -/
example : True := by
  fail_if_success
    have : (s : St) → holds d .mid s →
        VerifiedPoint.PlainPost (holds d) Stop () .mid (move s) :=
      fun s h => match s, h with
        | (_ :: _, _), h => h
        | ([], _), h => h
  trivial

/-- A run from a state with no condition of the head, an empty source, is a state with no
step. -/
example :
    (VerifiedBytecode.runner 5 (vLoop d) (none, ([], d))).map (fun r => r.1) ≡
      some (.inl ()) := by
  kernel_rfl

end

end Sonatina.Checks.VerifiedBytecode

/-! ### 6. Axiom audit -/

/-- info: 'Sonatina.Fragment.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Fragment.link

/-- info: 'Sonatina.Fragment.Sound.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Fragment.Sound.link

/-- info: 'Sonatina.Fragment.Sound.chain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Fragment.Sound.chain

/-- info: 'Sonatina.Fragment.chainMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Fragment.chainMap

/-- info: 'Sonatina.Fragment.found' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Fragment.found

/-- info: 'Sonatina.Runner.chain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Runner.chain

/-- info: 'Sonatina.Comp.entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.entry

/-- info: 'Sonatina.Comp.exitLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.exitLeft

/-- info: 'Sonatina.Comp.exitRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.exitRight

/-- info: 'Sonatina.Code.response' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.response

/-- info: 'Sonatina.Bytecode.runs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.runs

/-- info: 'Sonatina.Bytecode.runner' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.runner

/-- info: 'Sonatina.Bytecode.binderOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.binderOf

/-- info: 'Sonatina.Bytecode.referenceRoute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.referenceRoute

/-- info: 'Sonatina.VerifiedBytecode.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.sound

/-- info: 'Sonatina.VerifiedBytecode.runner' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.runner

/-- info: 'Sonatina.VerifiedBytecode.plain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.plain

/-- info: 'Sonatina.VerifiedBytecode.runsPlain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.runsPlain

/-- info: 'Sonatina.VerifiedPoint.plain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.plain

/-- info: 'Sonatina.VerifiedPoint.jump' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.jump

/-- info: 'Sonatina.VerifiedPoint.ret' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.ret

/-- info: 'Sonatina.VerifiedPoint.label' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.label

/-- info: 'Sonatina.Links.find' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Links.find

/-- info: 'Sonatina.Unlinked.chain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Unlinked.chain

/-- info: 'Sonatina.Checks.VerifiedBytecode.vLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.vLoop

/-- info: 'Sonatina.Checks.VerifiedBytecode.vLinked' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.vLinked

/-- info: 'Sonatina.Checks.VerifiedBytecode.loopEvidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.loopEvidence

/-- info: 'Sonatina.Checks.VerifiedBytecode.loopEvidence3' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.loopEvidence3

/-- info: 'Sonatina.Checks.VerifiedBytecode.linkedEvidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.linkedEvidence

/-- info: 'Sonatina.Checks.VerifiedBytecode.openEvidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.openEvidence

/-- info: 'Sonatina.Checks.VerifiedBytecode.exportedEvidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.VerifiedBytecode.exportedEvidence
