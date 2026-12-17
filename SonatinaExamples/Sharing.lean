import Sonatina.Sequent.Rel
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
abbrev Term := Acyclic L [T] [T, Flag]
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
  ExitVal.get (d.val.runPure V ops (d.val.straightOf noEff d.property) ρ)

def tests : Contextual.Tests Term Nat := ⟨Env V [T, Flag], fun ρ d => run d ρ⟩

private abbrev WordExpr := Producer L T [T]

private def arm {D : Ctx Unit} (p : WordExpr) : Consumer L .one (T :: D) [T] :=
  .drop (.cut p (.left .nil) (.covar .here))

private def fork {D : Ctx Unit} (p q : WordExpr) : Command L (T :: D) [T, Flag] :=
  .cut .var (.right (.left .nil)) (.caseSum (arm p) (.diag _) (arm q))

private def reuse {D : Ctx Unit} (p q : WordExpr) : Command L (T :: D) [T, Flag] :=
  .cut (.prim .h .var) (.left (.right .nil)) (.muTilde (fork p q))

private def finish : Consumer L T [T] [] :=
  .muTilde (.cut (.prim .f .var) (.left .nil) (.covar .here))

private def tail (d : Command L [T, T] [T, Flag]) (hd : d.isAcyclic) : Term :=
  ⟨.join d (.left (.left .nil)) finish, hd, trivial⟩

def unshared : Term :=
  ⟨fork (.prim .f (.prim .g (.prim .h .var))) (.prim .f (.prim .g' (.prim .h .var))), trivial, trivial⟩

def reuseOnly : Term :=
  ⟨reuse (.prim .f (.prim .g .var)) (.prim .f (.prim .g' .var)), trivial, trivial⟩

def tailOnly : Term :=
  tail (fork (.prim .g (.prim .h .var)) (.prim .g' (.prim .h .var))) ⟨trivial, trivial⟩

def shared : Term := tail (reuse (.prim .g .var) (.prim .g' .var)) ⟨trivial, trivial⟩

section Transformations

variable (M : LawfulElgotModel L) (ρ : Env M.ValBase [T, Flag])

/-- Move the common input computation across the case, with both suffixes in place. -/
theorem reuseCorrect :
    M.Rel (unshared.val.eval M.toElgotModel ρ) (reuseOnly.val.eval M.toElgotModel ρ) := by
  have move := Command.cutCase M (.prim .h .var) (.left (.right .nil))
    (.var (L := L) (A := Flag)) (.left .nil) (arm (D := []) (.prim .f (.prim .g .var)))
    (arm (.prim .f (.prim .g' .var))) ρ
  rcases ρ with ⟨x, (p | p), _⟩ <;> exact M.symm move

/-- Peel the final operation in each arm and factor the common handler. -/
theorem tailCorrect :
    M.Rel (unshared.val.eval M.toElgotModel ρ) (tailOnly.val.eval M.toElgotModel ρ) := by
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
    M.Rel (unshared.val.eval M.toElgotModel ρ) (shared.val.eval M.toElgotModel ρ) := by
  refine M.trans (tailCorrect M ρ) ?_
  have move := Command.cutCase M (.prim .h .var) (.left (.right .nil))
    (.var (L := L) (A := Flag)) (.left .nil) (arm (D := [T]) (.prim .g .var)) (arm (.prim .g' .var)) ρ
  rcases ρ with ⟨x, (p | p), _⟩ <;>
    exact M.bindCongr (M.symm move) (fun _ => M.refl _)

end Transformations

private abbrev model := LawfulElgotModel.observe L V ops

private theorem agrees {d e : Term}
    (eq : ∀ ρ, model.Rel (d.val.eval model.toElgotModel ρ) (e.val.eval model.toElgotModel ρ)) :
    Contextual.Equivalent tests d e :=
  fun ρ => congrArg (ExitVal.get (A := T) (V := V)) (Command.runPureEq V ops
    (d.val.straightOf noEff d.property) (e.val.straightOf noEff e.property) ρ (eq ρ))

def alternatives : List (Candidate tests unshared) :=
  [⟨reuseOnly, agrees (reuseCorrect model)⟩, ⟨tailOnly, agrees (tailCorrect model)⟩,
   ⟨shared, agrees (sharedCorrect model)⟩]

/-- The common suffix reduces the answer modulo the EVM word size. -/
theorem resultWord (ρ : Env V [T, Flag]) : run unshared ρ < wordMod := by
  rcases ρ with ⟨x, (_ | _), _⟩ <;>
    exact Nat.mod_lt _ (show 0 < wordMod by decide)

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
  Lower.compile (L := L) (ops := ops) compilePure byte d.val (d.val.straightOf noEff d.property)

def emit (d : Term) : Option (List Opcode) :=
  (lower d).bind fun p => assemble p.fragment

/-- Ranking retains the emitted code and its costs. The lowering witness
is erased, so the intermediate fragment can be released after assembly. -/
structure Artifact where
  source : Term
  code : List Opcode
  bytes : Nat
  peak : Nat
  worst : Nat
  valid : ∃ p, lower source = some p ∧ assemble p.fragment = some code ∧
    p.fragment.byteSize = bytes ∧ p.fragment.maxStack = peak ∧ p.gas = worst

export Artifact (bytes peak worst)

/-- Lower and assemble once. Either failure excludes the term before costing. -/
def prepare (d : Term) : Option {a : Artifact // a.source = d} :=
  match h : lower d with
  | none => none
  | some p =>
    match e : assemble p.fragment with
    | none => none
    | some code =>
      some ⟨⟨d, code, p.fragment.byteSize, p.fragment.maxStack, p.gas,
        ⟨p, h, e, rfl, rfl, rfl⟩⟩, rfl⟩

theorem ready (a : Artifact) : emit a.source = some a.code := by
  obtain ⟨p, h, e, _⟩ := a.valid
  unfold emit
  rw [h]
  exact e

/-- The size used in ranking is the actual length of the encoding. -/
theorem encodedBytes (a : Artifact) : (encode a.code).length = bytes a := by
  obtain ⟨p, _, e, size, _⟩ := a.valid
  exact (assemble_length (f := p.fragment) e).trans size

private def prepared := (prepare unshared).get (by decide +kernel)

def baseline : Artifact := prepared.val

theorem baselineSource : baseline.source = unshared := by
  unfold baseline
  exact prepared.property

abbrev Eligible := Candidate (tests.pull Artifact.source) baseline

/-- Lowering feasibility and semantic equivalence are separate obligations. -/
def admit {base : Artifact} {d : Term} (h : base.source = d) (c : Candidate tests d) :
    Option (Candidate (tests.pull Artifact.source) base) := do
  let a ← prepare c.term
  return ⟨a.val, fun t =>
    (congrArg (tests.observe t) h).trans ((c.correct t).trans
      (congrArg (tests.observe t) a.property.symm))⟩

/-- Every cost policy sees the same assembled alternatives and source. -/
def feasible : List Eligible := alternatives.filterMap (admit baselineSource)

def select (cost : Artifact → Nat) := Candidate.choose cost feasible

def compile (cost : Artifact → Nat) : List Opcode := (select cost).winner.term.code

theorem emitsSelected (cost : Artifact → Nat) :
    emit (select cost).winner.term.source = some (compile cost) :=
  ready (select cost).winner.term

theorem failedUnselectable (cost : Artifact → Nat) (d : Term) (h : emit d = none) :
    (select cost).winner.term.source ≠ d := by
  intro bad
  have ok := emitsSelected cost
  rw [bad, h] at ok
  cases ok

theorem sourceCorrect (c : Eligible) : Contextual.Equivalent tests unshared c.term.source :=
  fun ρ => (congrArg (tests.observe ρ) baselineSource.symm).trans (c.correct ρ)

theorem selectedWord (cost : Artifact → Nat) (ρ : Env V [T, Flag]) :
    run (select cost).winner.term.source ρ < wordMod := by
  have same : run unshared ρ = run (select cost).winner.term.source ρ :=
    sourceCorrect (select cost).winner ρ
  rw [← same]
  exact resultWord ρ

theorem runCandidate (c : Eligible) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst c.term ∧
      Machine.Ends cd c.term.code ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (run unshared (Lower.inputs cd))) st []) := by
  obtain ⟨p, _, e, _, _, gas⟩ := c.term.valid
  have same : run unshared (Lower.inputs cd) = run c.term.source (Lower.inputs cd) :=
    sourceCorrect c (Lower.inputs cd)
  rw [same, ← gas]
  exact p.sound e cd st

/-- The actual emitted winner executes for every cost policy and calldata.
The upper bound is that of the selected layout. -/
theorem runSelected (cost : Artifact → Nat) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst (select cost).winner.term ∧
      Machine.Ends cd (compile cost) ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (run unshared (Lower.inputs cd))) st []) :=
  runCandidate (select cost).winner cd st

end Sonatina.Examples.Sharing
