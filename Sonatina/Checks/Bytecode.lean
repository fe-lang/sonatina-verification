import Sonatina.Bytecode

/-!
# Checks of the typed bytecode

The target of the checks has two types of entries of the stack, five instructions with no
label, and two instructions with a reference to a label. An instruction with no label has the
size 1, an instruction with a reference has the size 3, and a binder has the size 1.

1. Two listings through `Bytecode.ofListing`: the template of a conditional, and a loop. The
   interface is empty, and the machine code of the closed bytecode with no names is `assemble`
   of the listing and an explicit list with the addresses.
2. The loop from `freshLabel` and the laws of the algebra, with no decision on a label: its
   machine code at arbitrary labels of an arbitrary type, with the stack shapes as the labels,
   and with names.
3. Erasure: two labels with one stack shape and two names. The two binders of the bytecode
   with no names have one label, and each reference has the address of its own binder.
4. A closed typed form of a listing between two bytecodes: the bytecode after it binds a label
   of `freshLabel`, and the bytecode before it has the reference.
5. Listings with no closed typed form, and bytecodes with no serialization.
6. The interfaces of open listings.
7. Axiom audit of the definitions and the types of `Sonatina.Listing` and
   `Sonatina.Bytecode`, and of the target and the bytecodes of this module.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, Fig. 1 for the template of a conditional, §4.4 for
`freshLabel`, and §5 for the typed bytecode.
-/

set_option autoImplicit false

namespace Sonatina.Checks.Bytecode

open Prelude

/-! ### The target -/

/-- The types of the entries of the stack. -/
inductive Ty where
  /-- A number. -/
  | num
  /-- A truth value. -/
  | flag
  deriving DecidableEq

/-- The instructions with no label. -/
inductive Op where
  /-- A number at the top of the stack. -/
  | push
  /-- The entry at the top goes away. -/
  | pop
  /-- The truth value of the test of the number at the top for zero. -/
  | isZero
  /-- No effect. -/
  | nop
  /-- The end of the run: control does not go to the next code point. -/
  | stop

/-- The instructions with a reference to a label. -/
inductive Jmp where
  /-- A jump: control does not go to the next code point. -/
  | goto
  /-- A jump when the truth value at the top holds. -/
  | iftrue

/-- The machine code. -/
inductive Byte where
  /-- An instruction with no label. -/
  | op (o : Op)
  /-- The destination of a jump. -/
  | dest
  /-- An address, of the size 2. -/
  | addr (a : Nat)
  /-- A jump to the address before it. -/
  | jump
  /-- A jump to the address before it when the truth value at the top holds. -/
  | jumpIf

/-- The stack shape after an instruction with no label. -/
def plainPost : Op → List Ty → Option (Option (List Ty))
  | .push, ψ => some (some (.num :: ψ))
  | .pop, [] => none
  | .pop, _ :: ψ => some (some ψ)
  | .isZero, [] => none
  | .isZero, .num :: ψ => some (some (.flag :: ψ))
  | .isZero, .flag :: _ => none
  | .nop, ψ => some (some ψ)
  | .stop, _ => some none

/-- The stack shape after an instruction with a reference to a label of the shape `target`:
the shape at a jump is the shape of the label. -/
def jumpPost : Jmp → (target : List Ty) → List Ty → Option (Option (List Ty))
  | .goto, target, ψ =>
    match decEq ψ target with
    | isTrue _ => some none
    | isFalse _ => none
  | .iftrue, _, [] => none
  | .iftrue, _, .num :: _ => none
  | .iftrue, target, .flag :: ψ =>
    match decEq ψ target with
    | isTrue _ => some (some ψ)
    | isFalse _ => none

/-- The machine code of an instruction with a reference: the address and the jump. -/
def jumpOut : Jmp → Nat → List Byte
  | .goto, a => [.addr a, .jump]
  | .iftrue, a => [.addr a, .jumpIf]

/-- The target of the checks. -/
abbrev machine : Target where
  Entry := Ty
  Plain := Op
  Jump := Jmp
  Out := Byte
  plainPost := plainPost
  jumpPost := jumpPost
  retPost := fun _ _ _ => none
  plainSize := fun _ => 1
  jumpSize := fun _ => 3
  labelSize := 1
  plainOut := fun o => [.op o]
  jumpOut := jumpOut
  labelOut := [.dest]

/-- The type of `push`. -/
theorem push_typed (ψ : List Ty) : machine.PlainTyped .push ψ (.num :: ψ) :=
  rfl

/-- The type of `isZero`. -/
theorem isZero_typed (ψ : List Ty) : machine.PlainTyped .isZero (.num :: ψ) (.flag :: ψ) :=
  rfl

/-- The type of `nop`. -/
theorem nop_typed (ψ : List Ty) : machine.PlainTyped .nop ψ ψ :=
  rfl

/-- The types of `stop`: each shape after it. -/
theorem stop_typed (ψ ψ' : List Ty) : machine.PlainTyped .stop ψ ψ' :=
  trivial

/-- The types of `goto` at the shape of its label: each shape after it. -/
theorem goto_typed (ψ ψ' : List Ty) : machine.JumpTyped .goto ψ ψ ψ' := by
  show Target.PostIs (jumpPost .goto ψ ψ) ψ'
  rw [jumpPost]
  split
  · trivial
  · next h _ => exact h rfl

/-- The type of `iftrue` with a truth value over the shape of its label. -/
theorem iftrue_typed (ψ : List Ty) : machine.JumpTyped .iftrue ψ (.flag :: ψ) ψ := by
  show Target.PostIs (jumpPost .iftrue ψ (.flag :: ψ)) ψ
  rw [jumpPost]
  split
  · rfl
  · next h _ => exact h rfl

/-! ### Labels with names -/

/-- A label with a name: a number and a stack shape. -/
abbrev Name : Type :=
  Nat × List Ty

/-- The stack shape of a label with a name. -/
abbrev shapeOf : Name → List Ty :=
  Prod.snd

/-- The label of the first branch of the conditional, of the empty shape. -/
def thenLabel : Name :=
  (0, [])

/-- The label of the end of the conditional, of the shape with one number. -/
def endLabel : Name :=
  (1, [.num])

/-- The label of the start of the loop, of the empty shape. -/
def head : Name :=
  (2, [])

/-- The label of the end of the loop, of the empty shape. -/
def exit : Name :=
  (3, [])

/-- A label of the empty shape after the loop. -/
def done : Name :=
  (4, [])

set_option smartUnfolding false

/-! ### 1. Listings through the typed form -/

/-- The template of a conditional: the test, the jump to the first branch, the second branch,
the jump to the end, the first branch at its label, and the end at its label. -/
def conditional : List (Point machine Name) :=
  [.plain .push, .plain .isZero, .jump .iftrue thenLabel, .plain .push, .jump .goto endLabel,
    .label thenLabel, .plain .nop, .plain .push, .label endLabel, .plain .nop]

/-- The machine code of the conditional: the first branch is at the address 9, and the end is
at the address 12. -/
def conditionalCode : List Byte :=
  [.op .push, .op .isZero, .addr 9, .jumpIf, .op .push, .addr 12, .jump, .dest, .op .nop,
    .op .push, .dest, .op .nop]

/-- The typed form of the conditional has the empty interface. -/
example : (Bytecode.ofListing shapeOf [] [Ty.num] conditional).map (·.1) = some ⟨[], []⟩ :=
  (rfl : _ = _)

/-- The machine code of the closed bytecode with no names of the conditional. -/
example : (typedOf shapeOf [] [Ty.num] conditional).map Bytecode.resolve = some conditionalCode :=
  (rfl : _ = _)

/-- `assemble` of the conditional. -/
example : assemble conditional = conditionalCode :=
  (rfl : _ = _)

/-- The machine code of the conditional through its typed form. -/
example : assembleTyped shapeOf [] [Ty.num] conditional = some conditionalCode :=
  (rfl : _ = _)

/-- The conditional has the type from the empty shape to the shape with one number. -/
example : wellShaped shapeOf [] [Ty.num] conditional = true :=
  (rfl : _ = _)

/-- A loop: the binder of the start, the test, the jump to the end, the jump to the start,
and the binder of the end. -/
def loop : List (Point machine Name) :=
  [.label head, .plain .push, .plain .isZero, .jump .iftrue exit, .jump .goto head, .label exit]

/-- The machine code of the loop: the start is at the address 0, and the end is at the
address 9. -/
def loopCode : List Byte :=
  [.dest, .op .push, .op .isZero, .addr 9, .jumpIf, .addr 0, .jump, .dest]

/-- The typed form of the loop has the empty interface. -/
example : (Bytecode.ofListing shapeOf [] [] loop).map (·.1) = some ⟨[], []⟩ :=
  (rfl : _ = _)

/-- The machine code of the closed bytecode with no names of the loop. -/
example : (typedOf shapeOf [] [] loop).map Bytecode.resolve = some loopCode :=
  (rfl : _ = _)

/-- `assemble` of the loop. -/
example : assemble loop = loopCode :=
  (rfl : _ = _)

/-- The machine code of the loop through its typed form. -/
example : assembleTyped shapeOf [] [] loop = some loopCode :=
  (rfl : _ = _)

/-- The closed typed form of the loop has the listing of the loop. -/
example : (Bytecode.closedOf shapeOf [] [] loop).map Bytecode.listing = some loop :=
  (rfl : _ = _)

/-! ### 2. The loop from `freshLabel` and the laws of the algebra -/

section Algebra

variable {L : Type} (stackOf : L → List Ty)

/-- The end of the loop from the reference to `b`, the reference to `a`, and the binder of
`b`: the two jumps and the binder. -/
def loopEnd (a b : L) (h : stackOf a = stackOf b) {K : Intf L}
    (s : PRSA.Star (Import (Own [b])) (PRSA.Star (Import (Own [a])) (Export (Own [b]))) K) :
    Bytecode machine stackOf (.flag :: stackOf a) (stackOf b) K :=
  Bytecode.append <| s.map (Bytecode.jump Jmp.iftrue (h ▸ iftrue_typed (stackOf a)))
    fun t => Bytecode.append <|
      t.map (Bytecode.jump Jmp.goto (goto_typed (stackOf a) (stackOf b))) Bytecode.bind

/-- The loop with the labels `a` and `b` of one stack shape. The two parts of `freshLabel a`
are the binder of the start and the reference of the jump to the start. The reference to `a`
and the two parts of `freshLabel b` go to their places by the unit law, the commutativity,
and the associativity of the separating conjunction. -/
def loopOf (a b : L) (h : stackOf a = stackOf b) :
    Bytecode machine stackOf (stackOf a) (stackOf b) ⟨[], []⟩ :=
  Bytecode.append <| (freshLabel a).map Bytecode.bind fun {K} (ra : Import (Own [a]) K) =>
    (Bytecode.plain Op.push (push_typed (stackOf a))).closedThen <|
    (Bytecode.plain Op.isZero (isZero_typed (stackOf a))).closedThen <|
    loopEnd stackOf a b h <| PRSA.Star.map id PRSA.Star.comm <| PRSA.Star.assoc <|
      PRSA.Star.comm
        ({ px := ra, sep := PRSA.idRight K, qx := (freshLabel b).comm } :
          PRSA.Star (Import (Own [a])) (PRSA.Star (Import (Own [b])) (Export (Own [b]))) K)

/-- The machine code of the loop at arbitrary labels of an arbitrary type. -/
example (a b : L) (h : stackOf a = stackOf b) : (loopOf stackOf a b h).resolve = loopCode :=
  (rfl : _ = _)

end Algebra

/-- The machine code of the loop with the stack shapes as the labels: the two labels are the
empty shape. -/
example : (loopOf (id : List Ty → List Ty) [] [] rfl).resolve = loopCode :=
  (rfl : _ = _)

/-- The listing of the loop with the stack shapes as the labels. -/
example : (loopOf (id : List Ty → List Ty) [] [] rfl).listing =
    [.label [], .plain .push, .plain .isZero, .jump .iftrue [], .jump .goto [], .label []] :=
  (rfl : _ = _)

/-- The listing of the loop with names. -/
example : (loopOf shapeOf head exit rfl).listing = loop :=
  (rfl : _ = _)

/-- The serialization of the loop with names. -/
example : (loopOf shapeOf head exit rfl).serialize = some loopCode :=
  (rfl : _ = _)

/-! ### 3. Erasure -/

/-- The listing of the closed bytecode with no names of the loop: the two binders have one
label, the empty shape. -/
example : (typedOf shapeOf [] [] loop).map Bytecode.listing =
    some [.label [], .plain .push, .plain .isZero, .jump .iftrue [], .jump .goto [],
      .label []] :=
  (rfl : _ = _)

/-- The machine code of the closed bytecode with no names: each reference has the address of
its own binder, 9 and 0. -/
example : (typedOf shapeOf [] [] loop).map Bytecode.resolve =
    some [.dest, .op .push, .op .isZero, .addr 9, .jumpIf, .addr 0, .jump, .dest] :=
  (rfl : _ = _)

/-- The addresses are in the witnesses of the compositions and not in the labels: `assemble`
of the listing with no names gives the two references the address of the first binder. -/
example : (typedOf shapeOf [] [] loop).map (fun n => assemble n.listing) =
    some [.dest, .op .push, .op .isZero, .addr 0, .jumpIf, .addr 0, .jump, .dest] :=
  (rfl : _ = _)

/-! ### 4. A closed typed form between two bytecodes -/

/-- The closed typed form of the loop between two bytecodes. The first one is straight-line
code and the jump with the reference of `freshLabel done`; the second one is the binder of
`freshLabel done` and `stop`. -/
def framed : Option (Bytecode machine shapeOf [] [] ⟨[], []⟩) :=
  (Bytecode.straight? (T := machine) [] [.flag] [.push, .isZero]).bind fun before =>
    (Bytecode.closedOf shapeOf [] [] loop).map fun body =>
      Bytecode.append <| (freshLabel done).comm.map
        (fun r => before.closedThen (Bytecode.jump Jmp.iftrue (iftrue_typed []) r))
        (fun e => body.closedThen <|
          (Bytecode.bind e).thenClosed (Bytecode.plain Op.stop (stop_typed [] [])))

/-- The listing of the whole: the listing of the loop between the two bytecodes. -/
example : framed.map Bytecode.listing =
    some ([.plain .push, .plain .isZero, .jump .iftrue done] ++ loop ++
      [.label done, .plain .stop]) :=
  (rfl : _ = _)

/-- The serialization of the whole: the loop is at the address 5, its end is at the address
14, and the label `done` is at the address 15. -/
example : framed.bind Bytecode.serialize =
    some [.op .push, .op .isZero, .addr 15, .jumpIf, .dest, .op .push, .op .isZero, .addr 14,
      .jumpIf, .addr 5, .jump, .dest, .dest, .op .stop] :=
  (rfl : _ = _)

/-! ### 5. No closed typed form, and no serialization -/

/-- A reference with no binder. -/
def noBinder : List (Point machine Name) :=
  [.jump .goto head]

/-- The interface of a reference with no binder has the import. -/
example : (Bytecode.ofListing shapeOf [] [] noBinder).map (·.1) = some ⟨[], [head]⟩ :=
  (rfl : _ = _)

/-- A reference with no binder has no machine code through the typed form. -/
example : assembleTyped shapeOf [] [] noBinder = none :=
  (rfl : _ = _)

/-- A binder with no reference. -/
def noReference : List (Point machine Name) :=
  [.label head]

/-- The interface of a binder with no reference has the export. -/
example : (Bytecode.ofListing shapeOf [] [] noReference).map (·.1) = some ⟨[head], []⟩ :=
  (rfl : _ = _)

/-- A binder with no reference has no machine code through the typed form. -/
example : assembleTyped shapeOf [] [] noReference = none :=
  (rfl : _ = _)

/-- A name with two binders after a reference. -/
def twoBinders : List (Point machine Name) :=
  [.jump .goto head, .label head, .label head]

/-- A name with two binders has no typed form: the composition of two exports of one name has
no witness. -/
example : (Bytecode.ofListing shapeOf [] [] twoBinders).isNone = true :=
  (rfl : _ = _)

/-- A name with two binders, each with a reference after it. -/
def twoBound : List (Point machine Name) :=
  [.label head, .jump .goto head, .label head, .jump .goto head]

/-- The second binder is hidden with its reference, and the first binder stays an export. -/
example : (Bytecode.ofListing shapeOf [] [] twoBound).map (·.1) = some ⟨[head], []⟩ :=
  (rfl : _ = _)

/-- The listing has no machine code through the typed form. -/
example : assembleTyped shapeOf [] [] twoBound = none :=
  (rfl : _ = _)

/-- The binder of a label and a jump to it, from `freshLabel`. -/
def spin (ℓ : Name) : Bytecode machine shapeOf (shapeOf ℓ) (shapeOf ℓ) ⟨[], []⟩ :=
  Bytecode.append <| (freshLabel ℓ).map Bytecode.bind
    (Bytecode.jump Jmp.goto (goto_typed (shapeOf ℓ) (shapeOf ℓ)))

/-- `IStar.uncons` gives the first code point and the rest, and `IStar.cons'` gives the
bytecode of the two. -/
example : (match (spin head).uncons with
    | .inl _ => none
    | .inr s =>
      some (s.2.px.point, Bytecode.listing s.2.qx, Bytecode.listing (IStar.cons' s.2))) =
    some ((.label head : Point machine Name), [.jump .goto head],
      [.label head, .jump .goto head]) :=
  (rfl : _ = _)

/-- Two bytecodes with one name each have a closed composition with the listing
`twoBound`. -/
example : ((spin head).closedThen (spin head)).listing = twoBound :=
  (rfl : _ = _)

/-- The composition has no serialization: the name has two binders. -/
example : ((spin head).closedThen (spin head)).serialize = none :=
  (rfl : _ = _)

/-- Its machine code has the address of its own binder at each reference, 0 and 4. -/
example : ((spin head).closedThen (spin head)).resolve =
    [.dest, .addr 0, .jump, .dest, .addr 4, .jump] :=
  (rfl : _ = _)

/-- With two names the composition has that machine code as its serialization. -/
example : ((spin head).closedThen (spin exit)).serialize =
    some [.dest, .addr 0, .jump, .dest, .addr 4, .jump] :=
  (rfl : _ = _)

/-- A jump from the empty shape to a label of the shape with one number. -/
def otherShape : List (Point machine Name) :=
  [.jump .goto endLabel, .label endLabel]

/-- A jump to a label of another shape has no type. -/
example : (Bytecode.ofListing shapeOf [] [Ty.num] otherShape).isNone = true :=
  (rfl : _ = _)

/-- An instruction after an instruction that does not continue. -/
def afterStop : List (Point machine Name) :=
  [.plain .stop, .plain .nop]

/-- An instruction after an instruction that does not continue has no typed form. -/
example : (Bytecode.ofListing shapeOf [] [] afterStop).isNone = true :=
  (rfl : _ = _)

/-- The bytecode of `stop` and then `nop`: `stop` has each shape after it. -/
def dead : Bytecode machine shapeOf [] [] ⟨[], []⟩ :=
  (Bytecode.plain Op.stop (stop_typed [] [])).closedThen (Bytecode.plain Op.nop (nop_typed []))

/-- The listing of the bytecode of `stop` and then `nop`. -/
example : dead.listing = afterStop :=
  (rfl : _ = _)

/-- The listing of that bytecode does not have the type of the bytecode: `nop` has no type in
the listing. -/
example : wellShaped shapeOf [] [] dead.listing = false :=
  (rfl : _ = _)

/-- A binder after an instruction that does not continue. -/
def afterStopBinder : List (Point machine Name) :=
  [.plain .stop, .label head, .jump .goto head]

/-- A binder after an instruction that does not continue has a typed form. -/
example : (Bytecode.ofListing shapeOf [] [] afterStopBinder).map (·.1) = some ⟨[], []⟩ :=
  (rfl : _ = _)

/-- A listing with `nop` only. -/
def onlyNop : List (Point machine Name) :=
  [.plain .nop]

/-- Control comes to the end with the empty shape, and the type has another shape. -/
example : (Bytecode.ofListing shapeOf [] [Ty.num] onlyNop).isNone = true :=
  (rfl : _ = _)

/-- A listing with `stop` only. -/
def onlyStop : List (Point machine Name) :=
  [.plain .stop]

/-- Control does not come to the end, and the listing has a typed form to each shape. -/
example : (Bytecode.ofListing shapeOf [] [Ty.num] onlyStop).map (·.1) = some ⟨[], []⟩ :=
  (rfl : _ = _)

/-! ### 6. The interfaces of open listings -/

/-- The loop with no binder of its end: a reference before its binder. -/
def loopStart : List (Point machine Name) :=
  [.label head, .plain .push, .plain .isZero, .jump .iftrue exit, .jump .goto head]

/-- The label of the start is bound and hidden, and the label of the end is an import. -/
example : (Bytecode.ofListing shapeOf [] [] loopStart).map (·.1) = some ⟨[], [exit]⟩ :=
  (rfl : _ = _)

/-- The loop with no binder of its start: a reference after its binder. -/
def loopRest : List (Point machine Name) :=
  [.plain .push, .plain .isZero, .jump .iftrue exit, .jump .goto head, .label exit]

/-- The label of the end is bound and hidden, and the label of the start is an import. -/
example : (Bytecode.ofListing shapeOf [] [] loopRest).map (·.1) = some ⟨[], [head]⟩ :=
  (rfl : _ = _)

/-- The jump to the start and the binder of the end. -/
def loopTail : List (Point machine Name) :=
  [.jump .goto head, .label exit]

/-- The binder of the end with no reference is an export, and the label of the start is an
import. -/
example : (Bytecode.ofListing shapeOf [] [] loopTail).map (·.1) = some ⟨[exit], [head]⟩ :=
  (rfl : _ = _)

/-- The machine code of the loop with no binder of its end, with the address 77 of its
import. -/
example : (Bytecode.ofListing shapeOf [] [] loopStart).map (fun r => r.2.emit 0 [77]) =
    some [.dest, .op .push, .op .isZero, .addr 77, .jumpIf, .addr 0, .jump] :=
  (rfl : _ = _)

/-- The address of the export of `loopTail` at the address 100, after the jump of the
size 3. -/
example : (Bytecode.ofListing shapeOf [] [] loopTail).map (fun r => r.2.exportOffsets 100) =
    some [103] :=
  (rfl : _ = _)

/-- The size of `loopTail`. -/
example : (Bytecode.ofListing shapeOf [] [] loopTail).map (fun r => r.2.size) = some 4 :=
  (rfl : _ = _)

/-- Two references to one label and a reference to another label. -/
def twoReferences : List (Point machine Name) :=
  [.jump .goto head, .label exit, .jump .goto head, .label done, .jump .goto exit]

/-- The two references to one label are one import, and the binder with a reference after it
is hidden. -/
example : (Bytecode.ofListing shapeOf [] [] twoReferences).map (·.1) =
    some ⟨[done], [head]⟩ :=
  (rfl : _ = _)

/-! ### 7. Axiom audit -/

/-- info: 'Sonatina.Target' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Target

/-- info: 'Sonatina.Point' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Point

/-- info: 'Sonatina.Point.size' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Point.size

/-- info: 'Sonatina.Point.out' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Point.out

/-- info: 'Sonatina.listingSize' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.listingSize

/-- info: 'Sonatina.assembleAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.assembleAt

/-- info: 'Sonatina.labelOffset' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.labelOffset

/-- info: 'Sonatina.binders' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.binders

/-- info: 'Sonatina.references' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.references

/-- info: 'Sonatina.Point.post' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Point.post

/-- info: 'Sonatina.listingPost' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.listingPost

/-- info: 'Sonatina.wellShaped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.wellShaped

/-- info: 'Sonatina.assemble' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.assemble

/-- info: 'Sonatina.Target.PostIs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Target.PostIs

/-- info: 'Sonatina.Target.PlainTyped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Target.PlainTyped

/-- info: 'Sonatina.Target.JumpTyped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Target.JumpTyped

/-- info: 'Sonatina.Target.typed?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Target.typed?

/-- info: 'Sonatina.Own' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Own

/-- info: 'Sonatina.Export' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Export

/-- info: 'Sonatina.Import' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Import

/-- info: 'Sonatina.Export.exports' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Export.exports

/-- info: 'Sonatina.Import.imports' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Import.imports

/-- info: 'Sonatina.Export.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Export.map

/-- info: 'Sonatina.Import.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Import.map

/-- info: 'Sonatina.Instr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Instr

/-- info: 'Sonatina.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code

/-- info: 'Sonatina.IStar' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar

/-- info: 'Sonatina.IStar.cons'' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.cons'

/-- info: 'Sonatina.IStar.uncons' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.uncons

/-- info: 'Sonatina.IStar.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.empty

/-- info: 'Sonatina.IStar.empty?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.empty?

/-- info: 'Sonatina.IStar.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.single

/-- info: 'Sonatina.IStar.resp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.resp

/-- info: 'Sonatina.IStar.concat' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.concat

/-- info: 'Sonatina.IStar.append' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.IStar.append

/-- info: 'Sonatina.Bytecode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode

/-- info: 'Sonatina.Comp.fresh' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.fresh

/-- info: 'Sonatina.freshLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.freshLabel

/-- info: 'Sonatina.Bytecode.instr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.instr

/-- info: 'Sonatina.Bytecode.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.bind

/-- info: 'Sonatina.Bytecode.plain' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.plain

/-- info: 'Sonatina.Bytecode.jump' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.jump

/-- info: 'Sonatina.Bytecode.append' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.append

/-- info: 'Sonatina.Bytecode.closedThen' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.closedThen

/-- info: 'Sonatina.Bytecode.thenClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.thenClosed

/-- info: 'Sonatina.Instr.point' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Instr.point

/-- info: 'Sonatina.Code.point' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.point

/-- info: 'Sonatina.Bytecode.listing' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.listing

/-- info: 'Sonatina.Point.intf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Point.intf

/-- info: 'Sonatina.listingEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.listingEntry

/-- info: 'Sonatina.Bytecode.closed?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.closed?

/-- info: 'Sonatina.Code.ofPoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.ofPoint

/-- info: 'Sonatina.Bytecode.ofListingFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.ofListingFrom

/-- info: 'Sonatina.Bytecode.ofListing' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.ofListing

/-- info: 'Sonatina.Bytecode.closedOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.closedOf

/-- info: 'Sonatina.Bytecode.straight?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.straight?

/-- info: 'Sonatina.Perm.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm.map

/-- info: 'Sonatina.Intf.Eqv.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.Eqv.map

/-- info: 'Sonatina.Instr.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Instr.erase

/-- info: 'Sonatina.Code.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.erase

/-- info: 'Sonatina.Bytecode.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.erase

/-- info: 'Sonatina.Instr.emit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Instr.emit

/-- info: 'Sonatina.Code.size' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.size

/-- info: 'Sonatina.Code.exportOffsets' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.exportOffsets

/-- info: 'Sonatina.Code.emit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.emit

/-- info: 'Sonatina.Bytecode.size' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.size

/-- info: 'Sonatina.Bytecode.exportOffsets' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.exportOffsets

/-- info: 'Sonatina.Bytecode.emit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.emit

/-- info: 'Sonatina.Bytecode.resolve' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.resolve

/-- info: 'Sonatina.BindersAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BindersAt

/-- info: 'Sonatina.Bytecode.nameless?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.nameless?

/-- info: 'Sonatina.Bytecode.serialize' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.serialize

/-- info: 'Sonatina.typedOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.typedOf

/-- info: 'Sonatina.assembleTyped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.assembleTyped

/-- info: 'Sonatina.Checks.Bytecode.machine' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.Bytecode.machine

/-- info: 'Sonatina.Checks.Bytecode.loopEnd' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.Bytecode.loopEnd

/-- info: 'Sonatina.Checks.Bytecode.loopOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.Bytecode.loopOf

/-- info: 'Sonatina.Checks.Bytecode.framed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.Bytecode.framed

/-- info: 'Sonatina.Checks.Bytecode.spin' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.Bytecode.spin

/-- info: 'Sonatina.Checks.Bytecode.dead' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.Bytecode.dead

end Sonatina.Checks.Bytecode
