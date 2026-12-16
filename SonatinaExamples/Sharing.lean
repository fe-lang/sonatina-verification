import Sonatina.Core.Choice
import Backend.Evm.Lower

/-!
# Reuse and tail sharing under one observer

A. C. Lawrence, *Optimizing Compilation with the Value State Dependence Graph*,
UCAM-CL-TR-705 (2007), Fig. 5.6. The two choices place the common input
computation before or inside the case and the common suffix inside the arms
or in one join handler. The observer records the entire returned word.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Sharing

open Prelude Sonatina.Sequent Sonatina.Binding

abbrev T : Ty Unit := .base ()
abbrev Flag : Ty Unit := .sum .one .one

inductive Ops : Ty Unit → Ty Unit → Type where
  | h : Ops T T
  | g : Ops T T
  | g' : Ops T T
  | f : Ops T T

abbrev L : Sig := ⟨Unit, Ops, fun _ _ => Empty⟩
abbrev Term := Command L [T] [T, Flag]
abbrev V (_ : L.Base) := Nat

def noEff : NoEff L := fun o => nomatch o

/-- The odd multiplier occupies eight immediate bytes. -/
def scale := 2 ^ 56 + 1

def ops : PureOp L V
  | _, _, .h, x => wrap256 (17 + wrap256 (Nat.add (wrap256 (Nat.mul x x)) x))
  | _, _, .g, x => wrap256 (Nat.add 9 x)
  | _, _, .g', x => wrap256 (Nat.mul 7 x)
  | _, _, .f, x => wrap256 (6 + wrap256 (Nat.mul scale x))

def run (d : Term) (ρ : Env V [T, Flag]) : Nat :=
  ExitVal.get (d.runPure V ops (d.pureOf noEff) ρ)

def tests : Contextual.Tests Term Nat := ⟨Env V [T, Flag], fun ρ d => run d ρ⟩

private abbrev WordExpr := Producer L T [T]

private def arm {D : Ctx Unit} (p : WordExpr) : Consumer L .one (T :: D) [T] :=
  .drop (.cut p (.left .nil) (.covar .here))

private def fork {D : Ctx Unit} (p q : WordExpr) : Command L (T :: D) [T, Flag] :=
  .cut .var (.right (.left .nil)) (.caseSum (arm p) (arm q))

private def reuse {D : Ctx Unit} (p q : WordExpr) : Command L (T :: D) [T, Flag] :=
  .cut (.prim .h .var) (.left (.right .nil)) (.muTilde (fork p q))

private def finish : Consumer L T [T] [] :=
  .muTilde (.cut (.prim .f .var) (.left .nil) (.covar .here))

private def tail (d : Command L [T, T] [T, Flag]) : Term :=
  .join d (.left (.left .nil)) finish

def unshared : Term :=
  fork (.prim .f (.prim .g (.prim .h .var))) (.prim .f (.prim .g' (.prim .h .var)))

def reuseOnly : Term :=
  reuse (.prim .f (.prim .g .var)) (.prim .f (.prim .g' .var))

def tailOnly : Term :=
  tail (fork (.prim .g (.prim .h .var)) (.prim .g' (.prim .h .var)))

def shared : Term := tail (reuse (.prim .g .var) (.prim .g' .var))

section Transformations

variable (M : LawfulModel L) (ρ : Env M.ValBase [T, Flag])

/-- Move the common input computation across the case, with both suffixes in place. -/
theorem reuseCorrect :
    M.Rel (unshared.eval M.toModel ρ) (reuseOnly.eval M.toModel ρ) := by
  have move := Command.cutCase M (.prim .h .var) (.left (.right .nil))
    (.var (L := L) (A := Flag)) (.left .nil) (arm (D := []) (.prim .f (.prim .g .var)))
    (arm (.prim .f (.prim .g' .var))) ρ
  rcases ρ with ⟨x, (p | p), _⟩ <;> exact M.symm move

/-- Peel the final operation in each arm and factor the common handler. -/
theorem tailCorrect :
    M.Rel (unshared.eval M.toModel ρ) (tailOnly.eval M.toModel ρ) := by
  have factor := Command.factorJoin M (.var (L := L) (A := Flag)) (.right (.left .nil))
    (arm (.prim .g (.prim .h .var))) (arm (.prim .g' (.prim .h .var)))
    (.left .nil) finish ρ
  refine M.trans ?_ factor
  rcases ρ with ⟨x, (p | p), _⟩
  · exact Command.tailPeel M .f (.prim .g (.prim .h .var)) (.left .nil)
      (.covar (.here (xs := []))) ⟨x, ⟨⟩⟩
  · exact Command.tailPeel M .f (.prim .g' (.prim .h .var)) (.left .nil)
      (.covar (.here (xs := []))) ⟨x, ⟨⟩⟩

/-- Reuse the input computation under the handler already factored out. -/
theorem sharedCorrect :
    M.Rel (unshared.eval M.toModel ρ) (shared.eval M.toModel ρ) := by
  refine M.trans (tailCorrect M ρ) ?_
  have move := Command.cutCase M (.prim .h .var) (.left (.right .nil))
    (.var (L := L) (A := Flag)) (.left .nil) (arm (D := [T]) (.prim .g .var)) (arm (.prim .g' .var)) ρ
  rcases ρ with ⟨x, (p | p), _⟩ <;>
    exact M.bindCongr (M.symm move) (fun _ => M.refl _)

end Transformations

private def model : LawfulModel L := LawfulModel.pure L V ops noEff

private theorem agrees {d e : Term}
    (eq : ∀ ρ, model.Rel (d.eval model.toModel ρ) (e.eval model.toModel ρ)) :
    Contextual.Equivalent tests d e := by
  intro ρ
  apply congrArg (ExitVal.get (A := T) (V := V))
  exact model.trans (model.symm (d.evalRunPure model (d.pureOf noEff) ρ))
    (model.trans (eq ρ) (e.evalRunPure model (e.pureOf noEff) ρ))

def alternatives : List (Candidate tests unshared) :=
  [⟨reuseOnly, agrees (reuseCorrect model)⟩, ⟨tailOnly, agrees (tailCorrect model)⟩,
   ⟨shared, agrees (sharedCorrect model)⟩]

def select (cost : Term → Nat) := Candidate.choose cost alternatives

/-- The common suffix reduces the answer modulo the EVM word size. -/
theorem resultWord (ρ : Env V [T, Flag]) : run unshared ρ < wordMod := by
  rcases ρ with ⟨x, (_ | _), _⟩ <;>
    exact Nat.mod_lt _ (show 0 < wordMod by decide)

theorem selectedWord (cost : Term → Nat) (ρ : Env V [T, Flag]) :
    run (select cost).winner.term ρ < wordMod := by
  have same : run unshared ρ = run (select cost).winner.term ρ := (select cost).winner.correct ρ
  rw [← same]
  exact resultWord ρ

open Sonatina.Typed

private abbrev byte : Fin 32 := ⟨0, by decide⟩
private abbrev eight : Fin 32 := ⟨7, by decide⟩

/-- Each supplied instruction sequence is verified over an arbitrary
untouched stack suffix, calldata, storage and placement. -/
def compilePure : Lower.Compiler (L := L) ops
  | _, _, .h, _ =>
    let copy := fun {n : Nat} => Fragment.dup (h := n + 1) ⟨0, by decide⟩ (Nat.succ_pos _)
    some ⟨.before (.before copy copy)
      (.before (.before .mul .add) (.before (.push byte 17) .add)), 20, fun cd x s hs =>
        let hx : (x :: s).length = _ := congrArg Nat.succ hs
        Runs.then (Runs.then (Runs.dup (cd := cd) (x := x) hs) (Runs.dup hx))
          (Runs.then (Runs.then (Runs.mul hx) (Runs.add hs))
            (Runs.then (Runs.push byte 17 (s := _ :: s) (congrArg Nat.succ hs)) (Runs.add hs)))⟩
  | _, _, .g, _ =>
    some ⟨.before (.push byte 9) .add, 6, fun cd x s hs =>
      Runs.then (Runs.push byte 9 (s := x :: s) (congrArg Nat.succ hs)) (Runs.add hs)⟩
  | _, _, .g', _ =>
    some ⟨.before (.push byte 7) .mul, 8, fun cd x s hs =>
      Runs.then (Runs.push byte 7 (s := x :: s) (congrArg Nat.succ hs)) (Runs.mul hs)⟩
  | _, _, .f, _ =>
    some ⟨.before (.before (.push eight scale) .mul)
      (.before (.push byte 6) .add), 14, fun cd x s hs =>
        Runs.then (Runs.then (Runs.push eight scale (s := x :: s) (congrArg Nat.succ hs)) (Runs.mul hs))
          (Runs.then (Runs.push byte 6 (s := _ :: s) (congrArg Nat.succ hs)) (Runs.add hs))⟩

/-- A one-byte immediate suffices for this candidate pool. -/
def lower (d : Term) :=
  Lower.compile (L := L) (ops := ops) compilePure byte d (d.pureOf noEff)

def emit (d : Term) : Option (List Opcode) :=
  (lower d).bind fun p => assemble p.fragment

/-- Every member of this source-first pool lowers and assembles. The
selector's position witness transports this fact to any chosen term. -/
theorem ready : ∀ c : Candidate tests unshared,
    Elem c (Candidate.original tests unshared :: alternatives) →
      (emit c.term).isSome = true
  | _, .here => rfl
  | _, .there .here => rfl
  | _, .there (.there .here) => rfl
  | _, .there (.there (.there .here)) => rfl

def compile (cost : Term → Nat) : List Opcode :=
  let result := select cost
  (emit result.winner.term).get (ready result.winner result.position)

theorem emitsSelected (cost : Term → Nat) :
    emit (select cost).winner.term = some (compile cost) :=
  (Option.some_get (ready _ (select cost).position)).symm

theorem failedUnselectable (cost : Term → Nat) (d : Term) (h : emit d = none) :
    (select cost).winner.term ≠ d := by
  intro bad
  have ok := emitsSelected cost
  rw [bad, h] at ok
  cases ok

/-- Costs are queried only on the four terms in the certified pool.
The fallback for unsupported terms is unreachable by `ready`. -/
def bytes (d : Term) := ((lower d).map (fun p => p.fragment.byteSize)).getD 0
def peak (d : Term) := ((lower d).map (fun p => p.fragment.maxStack)).getD 0
def worst (d : Term) := ((lower d).map (fun p => p.gas)).getD 0

/-- The size used in ranking is the actual length of the chosen encoding. -/
theorem encodedBytes (d : Term) {code : List Opcode} (ok : emit d = some code) :
    (encode code).length = bytes d := by
  unfold emit at ok
  unfold bytes
  cases h : lower d with
  | none => rw [h] at ok; cases ok
  | some p =>
    rw [h] at ok
    exact assemble_length (f := p.fragment) ok

theorem runCandidate (c : Candidate tests unshared) {code : List Opcode}
    (ok : emit c.term = some code) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst c.term ∧
      Machine.Ends cd code ⟨0, [], [], 0, st⟩ g
        (some ([run unshared (Lower.inputs cd)], st)) := by
  have same : run unshared (Lower.inputs cd) = run c.term (Lower.inputs cd) :=
    c.correct (Lower.inputs cd)
  rw [same]
  exact Lower.compileWith_sound (L := L) (ops := ops) compilePure byte Lower.wordFlag
    c.term (c.term.pureOf noEff) ok cd st

/-- The actual emitted winner executes for every cost policy and calldata.
The upper bound is that of the selected layout. -/
theorem runSelected (cost : Term → Nat) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst (select cost).winner.term ∧
      Machine.Ends cd (compile cost) ⟨0, [], [], 0, st⟩ g
        (some ([run unshared (Lower.inputs cd)], st)) :=
  runCandidate (select cost).winner (emitsSelected cost) cd st

end Sonatina.Examples.Sharing
