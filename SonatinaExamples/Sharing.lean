import Sonatina.Analysis.Fork
import Backend.Evm.Lower
import Backend.Evm.Driver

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
  deriving DecidableEq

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

def tests : Contextual.Tests Term Nat := .ofEq (Env V [T, Flag]) fun ρ d => run d ρ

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

private abbrev same : Fork.Same L := fun {_ _} => inferInstanceAs (DecidableEq (Ops _ _))

/-- Recover the four schedules directly from the source's typed arms. -/
theorem reuseCorrect :
    M.Rel (unshared.val.eval M.toElgotModel ρ) (reuseOnly.val.eval M.toElgotModel ρ) :=
  ((Fork.hoist M same unshared.val).get rfl).correct ρ

theorem tailCorrect :
    M.Rel (unshared.val.eval M.toElgotModel ρ) (tailOnly.val.eval M.toElgotModel ρ) :=
  ((Fork.factor M same unshared.val).get rfl).correct ρ

theorem sharedCorrect :
    M.Rel (unshared.val.eval M.toElgotModel ρ) (shared.val.eval M.toElgotModel ρ) :=
  M.trans (tailCorrect M ρ)
    (((Fork.hoist M same tailOnly.val).get rfl).correct ρ)

end Transformations

private abbrev model := LawfulElgotModel.observe L V ops

private theorem agrees {d e : Term}
    (eq : ∀ ρ, model.Rel (d.val.eval model.toElgotModel ρ) (e.val.eval model.toElgotModel ρ)) :
    Contextual.Equivalent tests d e :=
  fun ρ => congrArg (ExitVal.get (A := T) (V := V)) (Command.runPureEq V ops
    (d.val.straightOf noEff d.property) (e.val.straightOf noEff e.property) ρ (eq ρ))

private def accept (source : Term)
    (edit : Option (Candidate (Contextual.Tests.ofModel model) source.val)) :
    List (Candidate tests source) :=
  match edit with
  | none => []
  | some x =>
    match x.term.decideAcyclic with
    | .isFalse _ => []
    | .isTrue ok => [⟨⟨x.term,ok⟩, agrees x.correct⟩]

def sites : List (Discover.Site tests) :=
  [fun d => accept d (Fork.factor model same d.val),
   fun d => accept d (Fork.hoist model same d.val)]

def alternatives : List (Candidate tests unshared) :=
  Discover.joint tests unshared sites

/-- The common suffix reduces the answer modulo the EVM word size. -/
theorem resultWord (ρ : Env V [T, Flag]) : run unshared ρ < wordMod := by
  rcases ρ with ⟨x, (_ | _), _⟩ <;>
    exact Nat.mod_lt _ (show 0 < wordMod by decide)

open Sonatina.Typed

private abbrev byte : Fin 32 := ⟨0, by decide⟩
private abbrev eight : Fin 32 := ⟨7, by decide⟩

/-- Each supplied instruction sequence is verified over an arbitrary
untouched stack suffix, calldata, storage and placement. -/
def compilePure : Lower.PureCompiler (L := L) ops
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
  Lower.compilePureSpillingExcept (L := L) (ops := ops) compilePure 14 byte Lower.wordFlag d.val
    (d.val.straightOf noEff d.property)

def target : Typed.Driver.Target Term Nat where
  Lowered d := Lower.Program (fun cd => run d (Lower.inputs cd))
  lower := lower
  fragment p := p.fragment
  gas p := p.gas

abbrev Artifact := Typed.Driver.Artifact target
abbrev emit := target.emit
abbrev prepare := target.prepare

abbrev bytes (a : Artifact) := a.bytes
abbrev peak (a : Artifact) := a.peak
abbrev worst (a : Artifact) := a.gas

private def prepared := (prepare unshared).toOption.get (by decide +kernel)

def baseline : Artifact := prepared.val

theorem baselineSource : baseline.source = unshared := by
  unfold baseline
  exact prepared.property

abbrev Eligible := Typed.Driver.Eligible tests baseline
abbrev admit {base : Artifact} {d : Term} (h : base.source = d) := target.admit tests h

/-- Every cost policy sees the same assembled alternatives and source. -/
def feasible : List Eligible := alternatives.filterMap fun c => (admit baselineSource c).toOption

def select (cost : Artifact → Nat) := Candidate.choose cost feasible

def compile (cost : Artifact → Nat) : List Opcode := (select cost).winner.term.code

theorem emitsSelected (cost : Artifact → Nat) :
    emit (select cost).winner.term.source = .ok (compile cost) :=
  (select cost).winner.term.ready

theorem failedUnselectable (cost : Artifact → Nat) (d : Term) {err : Diagnostic} (h : emit d = .error err) :
    (select cost).winner.term.source ≠ d :=
  Driver.failedUnselectable feasible cost d h

theorem sourceCorrect (c : Eligible) : Contextual.Equivalent tests unshared c.term.source :=
  fun ρ => (congrArg (tests.observe ρ) baselineSource.symm).trans (c.correct ρ)

theorem selectedWord (cost : Artifact → Nat) (ρ : Env V [T, Flag]) :
    run (select cost).winner.term.source ρ < wordMod := by
  have same : run unshared ρ = run (select cost).winner.term.source ρ :=
    sourceCorrect (select cost).winner ρ
  rw [← same]
  exact resultWord ρ

theorem runCandidateIn (c : Eligible) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst c.term ∧
      Machine.EndsIn cd c.term.code (fun _ => False) ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (run unshared (Lower.inputs cd))) st []) := by
  obtain ⟨p, _, e, _, _, gas⟩ := c.term.assembled
  have same : run unshared (Lower.inputs cd) = run c.term.source (Lower.inputs cd) :=
    sourceCorrect c (Lower.inputs cd)
  unfold worst
  rw [same, ← gas]
  exact p.confined e cd st

theorem runCandidate (c : Eligible) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst c.term ∧
      Machine.Ends cd c.term.code ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (run unshared (Lower.inputs cd))) st []) := by
  obtain ⟨g, le, ends⟩ := runCandidateIn c cd st
  exact ⟨g, le, ends.toEnds⟩

/-- The selected schedule makes no storage or log access. -/
theorem runSelectedIn (cost : Artifact → Nat) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst (select cost).winner.term ∧
      Machine.EndsIn cd (compile cost) (fun _ => False) ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (run unshared (Lower.inputs cd))) st []) :=
  runCandidateIn (select cost).winner cd st

/-- The actual emitted winner executes for every cost policy and calldata.
The upper bound is that of the selected layout. -/
theorem runSelected (cost : Artifact → Nat) (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ worst (select cost).winner.term ∧
      Machine.Ends cd (compile cost) ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (run unshared (Lower.inputs cd))) st []) :=
  runCandidate (select cost).winner cd st

end Sonatina.Examples.Sharing
