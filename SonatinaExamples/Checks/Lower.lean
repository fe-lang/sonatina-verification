import SonatinaExamples.Sharing

/-!
# Occurrences, explicit use and failed assembly

These programs enter through the same sequent compiler and calldata
convention as the sharing benchmark. The machine sees only the emitted
instructions.
-/

set_option autoImplicit false
set_option genInjectivity false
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
  let code ← emit d
  let cd : CallData := .ofWords 0 0 [2, flag]
  let (_, result) ← Machine.run cd code 80 ⟨0, [], World.entry (fun _ => 0)⟩
  let .returned data _ [] := result | none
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

theorem fitsStack : (lower far).map (fun p => p.fragment.maxStack) = some 3 := by decide +kernel
theorem widthFailure : emit far = none := by decide +kernel
theorem widthUnpriced : prepare far = none := by decide +kernel
theorem wideEnough : (wider far).isSome = true := by decide +kernel

theorem overflowExcluded (cost : Artifact → Nat) : (select cost).winner.term.source ≠ far :=
  failedUnselectable cost far widthFailure

end Sonatina.Examples.Checks.Lower
