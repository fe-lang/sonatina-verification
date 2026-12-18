import SonatinaExamples.Sharing
import SonatinaExamples.Triangle

/-!
# Occurrences, explicit use and failed assembly

These programs enter through the same sequent compiler and calldata
convention as the sharing benchmark. The machine sees only the emitted
instructions.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Sonatina.Examples.Checks.Lower

open Prelude Sonatina.Sequent Sonatina.Binding Sonatina.Typed Sonatina.Examples.Sharing

private def applyAt {D : Ctx Unit} (op : Ops T T) : Consumer L T (T :: D) [] :=
  .muTilde (.cut (.prim op .var) (.left .nil) (.covar .here))

private def jumpTo (i : Elem T [T, T, T]) : Consumer L .one [T, T, T] [T] :=
  .drop (.cut .var (.left .nil) (.covar i))

/-- On the right, bypass the inner addition and jump straight to the
outer multiplication. Both handlers have an entry height of one. -/
def nested : Term :=
  let body : Command L [T, T, T] [T, Flag] :=
    .cut .var (.right (.left .nil)) (.caseSum (jumpTo .here) (.both .nil) (jumpTo (.there .here)))
  ⟨.join (.join body (.left (.left .nil)) (applyAt .g)) (.left (.left .nil)) (applyAt .g'),
    ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

set_option backward.match.sparseCases false in
private def result (d : Term) (flag : Nat) : Option Bytes := do
  let code ← (emit d).toOption
  let cd : CallData := .ofWords 0 0 [2, flag]
  let (_, result) ← Machine.run cd code 80 ⟨0, [], World.entry (fun _ => 0)⟩
  let .returned data _ [] _ _ := result | none
  return data

theorem bypass : result nested 0 = some (beBytes 32 77) ∧ result nested 1 = some (beBytes 32 14) := by decide +kernel

/-- Both injected alternatives use the same input. Exactly one arm runs,
so the case cover shares the slot without any stack duplication. -/
def inject (tag : Producer L Flag []) : Term :=
  let arm (op : Ops T T) : Consumer L .one [T] [T] :=
    .drop (.cut (.prim op .var) (.left .nil) (.covar .here))
  ⟨.cut .var (.right (.left .nil)) (.drop
    (.cut tag (.right .nil) (.caseSum (arm .g) (.both .nil) (arm .g')))), trivial, trivial⟩

theorem injected :
    result (inject (.inl .unit)) 1 = some (beBytes 32 11) ∧
    result (inject (.inr .unit)) 0 = some (beBytes 32 14) := by decide +kernel

private def chain : Nat → Producer L T [T]
  | 0 => .var
  | n+1 => .prim .f (chain n)

/-- The first arm alone contains 260 bytes of arithmetic. -/
def far : Term :=
  let first : Consumer L .one [T] [T] :=
    .drop (.cut (chain 20) (.left .nil) (.covar .here))
  ⟨.cut .var (.right (.left .nil)) (.caseSum first (.both .nil) (.drop (.cut .var (.left .nil) (.covar .here)))),
    trivial, trivial⟩

private def wider (d : Term) := do
  let p ← Typed.Lower.compile (L := L) (ops := ops) compilePure ⟨1, by decide⟩ d.val
    (d.val.straightOf noEff d.property)
  assemble p.fragment

private theorem distance :
    (lower far).toOption.map (fun p => p.fragment.maxStack) = some 3 ∧
    Sonatina.Driver.rejection (emit far) = some ⟨[], .jumpWidthOverflow⟩ ∧
    Sonatina.Driver.rejection (prepare far) = some ⟨[], .jumpWidthOverflow⟩ ∧
    (wider far).isSome = true := by decide +kernel

theorem fitsStack : (lower far).toOption.map (fun p => p.fragment.maxStack) = some 3 := distance.1
theorem widthFailure : emit far = .error ⟨[], .jumpWidthOverflow⟩ :=
  Sonatina.Driver.rejected distance.2.1
theorem widthUnpriced : prepare far = .error ⟨[], .jumpWidthOverflow⟩ :=
  Sonatina.Driver.rejected distance.2.2.1
theorem wideEnough : (wider far).isSome = true := distance.2.2.2

theorem overflowExcluded (cost : Artifact → Nat) : (select cost).winner.term.source ≠ far :=
  failedUnselectable cost far widthFailure

set_option backward.match.sparseCases false in
/-- The restricted compiler accepts the left expression but cannot encode
the right expression, even when the source always selects the left arm. -/
private def limitedPure : Lower.PureCompiler (L := L) ops
  | _, _, .g', _ => none
  | _, _, op, h => compilePure op h

private def limited : Typed.Driver.Target Term Nat :=
  { target with
    lower d := Lower.compileWithExcept (L := L) (ops := ops) limitedPure
      ⟨0,by decide⟩ Lower.wordFlag d.val (d.val.straightOf noEff d.property) }

private def left : Term :=
  ⟨.cut .var (.right (.left .nil)) (.drop
    (.cut (.prim .g .var) (.left .nil) (.covar .here))), trivial⟩

private def fallback := (limited.prepare left).toOption.get (by decide +kernel)

private def leftOnly : Candidate tests left :=
  ⟨inject (.inl .unit), fun _ => rfl⟩

private def missing : Diagnostic :=
  ⟨[.cut, .drop, .cut, .caseRight, .drop], .unsupportedPureOp⟩

theorem unsupportedPath : limited.emit leftOnly.term = .error missing ∧
    limited.admit tests fallback.property leftOnly = .error missing :=
  ⟨Sonatina.Driver.rejected (by decide +kernel), Sonatina.Driver.rejected (by decide +kernel)⟩

theorem unsupportedExcluded (cost : Typed.Driver.Artifact limited → Nat)
    (pool : List (Typed.Driver.Eligible tests fallback.val)) :
    (Candidate.choose cost pool).winner.term.source ≠ leftOnly.term :=
  Sonatina.Driver.failedUnselectable pool cost leftOnly.term unsupportedPath.1

/-- A handler with no predecessor requires no target implementation,
even when its primitive is missing from the target. -/
theorem unsupportedDeadHandler :
    let bypassed : Term :=
      ⟨.join (left.val.route (fun A i => ⟨A, .var, .there i⟩))
          (.left (.left .nil)) (applyAt .g'), trivial, trivial⟩
    (limited.emit bypassed).toOption = some fallback.val.code :=
  by decide +kernel

end Sonatina.Examples.Checks.Lower

namespace Sonatina.Examples.Checks.Lower.Payloads

open Prelude Sonatina.Sequent Sonatina.Binding Sonatina.Typed Sonatina.Examples.Triangle

private def initial : Producer L State [Word] :=
  .pair .var (.left .nil) (.prim .zero .unit)

private def operands : Producer L State [Word, Word] :=
  .pair .var (.left (.right .nil)) .var

private def guard (body : Command L [Word] [Word]) : Term :=
  .cut .var (.right (.left .nil)) (.caseSum (.drop body)
    (.left .nil) (.drop (.perform .revert .unit .nil .absurd)))

/-- A peeled step passes both returned words through a join and a binder. -/
private def peeled : Command L [Word] [Word] :=
  .join (.cut initial (.left .nil) step) (.left .nil)
    (.muTilde (.loop .var (.left .nil) step))

theorem peel (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel ((Command.loop initial (.left .nil) step).eval M.toElgotModel ρ)
      (peeled.eval M.toElgotModel ρ) :=
  Command.loopUnfold M initial (.left .nil) step ρ

/-- Square the input by repeated addition, pinning the input below
the two-word state until the loop exits. -/
private def accumulate : Consumer L State [State, Word] [Word] :=
  .splitBoth (.cut (.prim .test .var) (.both (.right (.right .nil)))
    (.caseSum (.drop (.cut .var (.left .nil) (.covar (.there .here))))
      (.right (.both (.right .nil)))
      (.drop (.cut (.pair (.prim .dec .var) (.left (.right (.right .nil))) (.prim .add operands))
        (.left (.left (.left .nil))) (.covar .here)))))

private def square := Command.loop initial (.both .nil) accumulate

/-- The same input is also captured by the handler after the loop. -/
private def captured : Command L [Word] [Word] :=
  let body := accumulate.route ((Route.head (L := L) Word [Word]).lift State)
  .join (.loop initial (.both .nil) body) (.both .nil)
    (.muTilde (.cut (.prim .add operands) (.left (.left .nil)) (.covar .here)))

private abbrev Triple := Ty.tensor Word State

/-- The step receives the accumulator, addend and counter in that order
after splitting the inner pair. All three travel over the back edge. -/
private def next : Producer L Triple [Word, Word, Word] :=
  .pair (.prim .dec .var) (.right (.right (.left .nil)))
    (.pair (.prim .add operands) (.left (.both .nil)) .var)

private def triple : Command L [Word] [Word] :=
  let body : Consumer L Triple [Triple, Word] [] :=
    .splitBoth (.cut .var (.right (.left .nil)) (.splitBoth
      (.cut (.prim .test .var) (.right (.right (.both .nil)))
        (.caseSum (.drop (.cut .var (.left .nil) (.covar (.there .here))))
          (.both (.right (.right .nil)))
          (.drop (.cut next (.left (.left (.left .nil))) (.covar .here)))))))
  .loop (.pair .var (.both .nil) (.pair (.prim .zero .unit) (.right .nil) .var))
    (.left .nil) body

/-- Both uses need a full copy of the pair, including its second word. -/
private def sharedPair : Command L [Word] [Word] :=
  .cut (.pair .var (.both .nil) (.prim .dec .var)) (.left .nil)
    (.muTilde (.cut (.prim .add (.pair (.prim .add .var) (.both .nil) (.prim .add .var)))
      (.left .nil) (.covar .here)))

private def five : Command L [Word] [Word] :=
  let pair : Producer L State [Word] := .pair .var (.both .nil) (.prim .dec .var)
  let arg : Producer L (.tensor State (.tensor State Word)) [Word] :=
    .pair pair (.both .nil) (.pair pair (.both .nil) .var)
  let total : Producer L Word [State, Word, State] :=
    .prim .add (.pair (.prim .add .var) (.left (.right (.right .nil)))
      (.prim .add (.pair .var (.left (.right .nil)) (.prim .add .var))))
  .cut arg (.left .nil) (.splitBoth (.cut .var (.right (.left .nil)) (.splitBoth
    (.cut total (.left (.left (.left .nil))) (.covar .here)))))

/-- Two distinct two-word fields over the same input. The projected
field is consumed by a binary primitive, so both words matter. -/
private def project (k : Consumer L (.tensor State State) [Word] []) : Term :=
  let left : Producer L State [Word] := .pair .var (.both .nil) (.prim .dec .var)
  let right : Producer L State [Word] := .pair (.prim .dec .var) (.left .nil) (.prim .zero .unit)
  guard (.cut (.pair left (.both .nil) right) (.left .nil) k)

private def addField : Command L [Word] [State] :=
  .cut (.prim .add .var) (.left .nil) (.covar .here)

private def addBoth : Command L [Word] [State, State] :=
  .cut (.prim .add (.pair (.prim .add .var) (.left (.right .nil)) (.prim .add .var)))
    (.left (.left .nil)) (.covar .here)

private def neither : Command L [Word] [] :=
  .cut (.prim .zero .unit) .nil (.covar .here)

/-- The tag selects a one-word or a two-word payload. On the shorter
path the case must remove padding without discarding the value. -/
private def payload : Term :=
  let send : Command L [.sum Word State, Word] [Word, Flag] :=
    .cut .var (.right (.left .nil)) (.caseSum
      (.drop (.cut (.inl (.prim .dec .var)) (.left .nil) (.covar .here)))
      (.both .nil)
      (.drop (.cut (.inr (.pair .var (.both .nil) .var)) (.left .nil) (.covar .here))))
  .join send (.left (.left .nil)) (.caseSum (.covar .here) .nil
    (.muTilde (.cut (.prim .add .var) (.left .nil) (.covar .here))))

set_option backward.match.sparseCases false in
/-- Record instruction count, encoded bytes, peak words, executed gas and
returned bytes for the same compiled program on calldata `[3, flag]`. -/
private def measure (d : Term) (flag : Nat := 0) : Option (Nat × Nat × Nat × Nat × Bytes) := do
  let p ← (lower d).toOption
  let code ← assemble p.fragment
  let cd := CallData.ofWords 0 0 [3, flag]
  let (gas, .returned data _ [] _ _) ← Machine.run cd code 500 ⟨0, [], World.entry (fun _ => 0)⟩
    | none
  return (code.length, codeSize code, p.fragment.maxStack, gas, data)

theorem peeledStep :
    measure (guard peeled) = some (57, 66, 4, 232, beBytes 32 6) := by decide +kernel

theorem openLoop :
    measure (guard square) = some (49, 55, 6, 332, beBytes 32 9) := by decide +kernel

theorem capturedJoin :
    measure (guard captured) = some (56, 63, 7, 356, beBytes 32 12) := by decide +kernel

theorem threeWordLoop :
    measure (guard triple) = some (51, 57, 5, 342, beBytes 32 9) := by decide +kernel

theorem pairBinder :
    measure (guard sharedPair) = some (33, 37, 4, 88, beBytes 32 10) := by decide +kernel

theorem fiveWordOperand :
    measure (guard five) = some (64, 69, 6, 181, beBytes 32 13) := by decide +kernel

/-- On input 3 the fields encode (3, 2) and (2, 0). Retaining the first
field requires two SWAPs per discarded word. Retaining the second needs
only two POPs. -/
theorem pairMasks :
    measure (project (.splitBoth addBoth)) = some (44, 49, 5, 120, beBytes 32 7) ∧
    measure (project (.splitFst addField)) = some (38, 43, 5, 100, beBytes 32 5) ∧
    measure (project (.splitSnd addField)) = some (34, 39, 5, 88, beBytes 32 2) ∧
    measure (project (.split (.skip (.skip .nil)) neither)) = some (36, 41, 5, 91, beBytes 32 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem asymmetricSum :
    measure payload 0 = some (36, 44, 4, 86, beBytes 32 2) ∧
    measure payload 1 = some (36, 44, 4, 74, beBytes 32 6) :=
  ⟨by decide +kernel, by decide +kernel⟩

end Sonatina.Examples.Checks.Lower.Payloads
