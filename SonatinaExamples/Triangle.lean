import Sonatina.Sequent.Verify
import Sonatina.Sequent.Context
import Sonatina.Core.Choice
import Backend.Evm.Lower
import Backend.Evm.Driver

/-!
# Guarded triangular sums with an unrolled alternative

The first calldata word is a counter. A nonzero second word requests a clean
revert. A successful execution adds the counter down to one modulo 2^256.
-/

set_option autoImplicit false
namespace Sonatina.Examples.Triangle
open Prelude Prelude.Container Sonatina.Sequent Sonatina.Binding Sonatina.Typed

abbrev Word : Ty Unit := .base ()
abbrev Flag : Ty Unit := .sum .one .one
abbrev State : Ty Unit := .tensor Word Word

inductive Arithmetic : Ty Unit → Ty Unit → Type where
  | zero : Arithmetic .one Word
  | test : Arithmetic Word Flag
  | dec : Arithmetic Word Word
  | add : Arithmetic State Word

inductive Abort : Ty Unit → Ty Unit → Type where
  | revert : Abort .one .zero

abbrev L : Sig := ⟨Unit, Arithmetic, Abort⟩
abbrev V (_ : Unit) := Nat
abbrev Term := Command L [Word,Flag] [Word]
abbrev Out := Relational.Out Unit Unit (ExitVal V [Word])

def test (n : Nat) : Val V Flag :=
  if wrap256 n = 0 then .inl () else .inr ()

def dec (n : Nat) := wrap256 (wordMod + wrap256 n - wrap256 1)

def ops : PureOp L V
  | _, _, .zero, _ => (0 : Nat)
  | _, _, .test, n => test n
  | _, _, .dec, n => dec n
  | _, _, .add, p => wrap256 (Nat.add p.1 p.2)

def machine : Container.Machine (Eff L.Base L.Eff V) Unit Unit := fun _ => .inl ()
abbrev model := ElgotModel.rel machine ops

private def start : Producer L State [Word] :=
  .pair .var (.left .nil) (.prim .zero .unit)

private def operands : Producer L State [Word, Word] :=
  .pair .var (.left (.right .nil)) .var

/-- Split the two-word state, test the counter, return the accumulator at
zero, and otherwise send both updated fields back to the head exit. -/
def step : Consumer L State [] [State, Word] :=
  .splitBoth (.cut (.prim .test .var) (.both (.right .nil))
    (.caseSum (.drop (.cut .var (.left .nil) .covar)) (.right (.both .nil))
      (.right (.left .nil))
      (.drop (.cut (.pair (.prim .dec .var) (.both (.right .nil)) (.prim .add operands))
        (.left (.left .nil)) .covar))))

/-- The guard encloses the same command hole in both compiled variants. -/
def guardCtx : Context L (.cmd [Word]) [Word] (.cmd [Word]) [Word,Flag] :=
  .push (.push (.push .hole .drop)
    (.caseLeft (.left .nil) (.left .nil) (.drop (.perform .revert .unit .nil .absurd))))
    (.cut .var (.right (.left .nil)))

def original : Term := guardCtx.plug (.cut start (.left .nil) step.loop)
def unrolled : Term := guardCtx.plug (.cut start (.left .nil) step.twice.loop)

theorem unrollCorrect (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word,Flag]) :
    M.Rel (original.eval M.toElgotModel ρ) (unrolled.eval M.toElgotModel ρ) :=
  guardCtx.plugCongr M (Command.loopUnroll2 M start (.left .nil) step) ρ

/-- Accumulating sum of the first n positive integers in word arithmetic. -/
def sumTo : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumTo n (wrap256 (n+1 + acc))

def triangle (n : Nat) := sumTo n 0

private theorem testSucc {n : Nat} (h : n+1 < wordMod) : test (n+1) = .inr () :=
  if_neg (fun eq : wrap256 (n+1) = 0 => nomatch (wrap256_of_lt h).symm.trans eq)

def spec : DepPoly ((Eff L.Base L.Eff V).runtime Unit Unit) where
  Pre _ := Unit
  Post _ _ _ := Unit

def evidence : Evidence spec machine := fun _ _ => ()

def localMachine : machine.Local (fun _ => Empty) := fun _ _ => .inr ⟨⟨rfl⟩⟩

def caller (_ : Unit) := Unit

def framedEvidence : Evidence (spec.frame caller) machine :=
  Evidence.frame caller localMachine (fun _ _ _ _ impossible => impossible.elim) evidence

structure Progress (initial left acc : Nat) where
  steps : Nat
  bound : left < wordMod
  iterations : left + steps = initial
  result : sumTo left acc = triangle initial

def Receipt (n : Nat) (flag : Val V Flag) : Out → Type
  | .inl _ => PLift (flag = .inr ())
  | .inr (z, _) => PLift (flag = .inl ()) × Progress n 0 (ExitVal.get z)

def verify (n : Nat) (flag : Val V Flag) (hn : n < wordMod) :
    Command.Verify ops spec true (Receipt n flag) original ⟨n,flag,⟨⟩⟩ () := by
  refine .cut ?_
  cases flag with
  | inr => exact .inr (.drop (.perform () (fun _ _ => ⟨rfl⟩) (fun x => PEmpty.elim x)))
  | inl =>
    let inv := fun (m : Nat) (a : Val V State) (_ : Unit) => PLift (a.1 = m) × Progress n m a.2
    refine .inl (.drop (.cut (.loopCount inv n ⟨⟨rfl⟩,0,hn,rfl,rfl⟩ ?_)))
    rintro m ⟨left,acc⟩ s ⟨⟨eq⟩,progress⟩
    change left = m at eq
    subst m
    refine .splitBoth (.cut ?_)
    cases left with
    | zero => exact .inl (.drop (.cut (.covar ⟨⟨rfl⟩, progress⟩)))
    | succ m =>
      change Consumer.Verify ops spec true _ _ _ (test (m+1)) _
      rw [testSucc progress.bound]
      refine .inr (.drop (.cut (.covar ?_)))
      exact ⟨m,⟨Nat.lt_succ_self m⟩,⟨wrap256_pred progress.bound⟩,progress.steps+1,
        Nat.lt_of_succ_lt progress.bound,(Nat.succ_add m progress.steps).symm.trans progress.iterations,
        progress.result⟩

private abbrev inputs (cd : CallData) : Env V [Word,Flag] := Lower.inputs cd

def Correct (cd : CallData) : Out → Prop
  | .inl _ => wrap256 (cd.word 32) ≠ 0
  | .inr (z,_) => wrap256 (cd.word 32) = 0 ∧ ExitVal.get z = triangle (wrap256 (cd.word 0))

/-- The loop invariant accounts for the exact number of iterations and
the returned word. No other terminating result passes the guard. -/
theorem accounted (cd : CallData) {out : Out}
    (cert : Framed (Receipt (inputs cd).1 (inputs cd).2.1) () out) : Correct cd out := by
  cases out with
  | inl _ =>
    intro h
    have eq := cert.down.down
    change test (cd.word 32) = .inr () at eq
    unfold test at eq
    rw [if_pos h] at eq
    cases eq
  | inr xs =>
    refine ⟨?_, cert.2.2.2.result⟩
    have eq := cert.2.2.1.down
    change test (cd.word 32) = .inl () at eq
    unfold test at eq
    by_cases h : wrap256 (cd.word 32) = 0
    · exact h
    · rw [if_neg h] at eq
      cases eq

private abbrev byte : Fin 32 := ⟨0, by decide⟩

private def testCode (h : Nat) : Lower.PureCode (L := L) ops Arithmetic.test h where
  code := .before .iszero .iszero
  gas := 6
  sound := by
    intro cd x s hs
    have run : Runs (.before (.iszero (h := h)) .iszero) cd (x :: s)
        ((if wrap256 (if wrap256 x = 0 then 1 else 0) = 0 then 1 else 0) :: s) 6 :=
      Runs.then (Runs.iszero hs) (Runs.iszero hs)
    change Runs _ _ _ (Lower.enc Flag (test x) ++ s) _
    unfold test
    by_cases hx : wrap256 x = 0
    · rw [if_pos hx] at run ⊢
      exact run
    · rw [if_neg hx] at run ⊢
      exact run

private def decrementCode (h : Nat) : Lower.PureCode (L := L) ops Arithmetic.dec h where
  code := predWord
  gas := 9
  sound cd x s hs := by
    change Runs _ cd (x :: s) (dec x :: s) 9
    exact Runs.predWord (x := x) hs

private def addCode (h : Nat) : Lower.PureCode (L := L) ops Arithmetic.add h where
  code := .add
  gas := 3
  sound _ x _ hs := Runs.add (x := x.1) (y := x.2) hs

def compilePure : Lower.PureCompiler (L := L) ops
  | _, _, .zero, _ => some ⟨.push0, 2, fun _ _ _ hs => Runs.push0 hs⟩
  | _, _, .test, h => some (testCode h)
  | _, _, .dec, h => some (decrementCode h)
  | _, _, .add, h => some (addCode h)

def runtime : Lower.Runtime L Unit Unit where
  machine := machine
  spec := DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines _ _ _ := True
  Change _ _ a b := b = a
  Reverts _ data := data = []
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := rfl
  trans ab bc := bc.trans ab

def effects : Lower.EffectCompiler runtime
  | _, _, .revert, _ => some ⟨.emptyRevert (fun _ _ h => h)⟩

def lower (d : Term) :=
  Lower.compileRelExcept.{_,_,_,_,_,0} (L := L) (ops := ops) compilePure effects byte Lower.wordFlag d

def emit (d : Term) : Option (List Opcode) :=
  (lower d).toOption.bind fun p => assemble p.fragment

def tests := Contextual.Tests.ofExactModel (Δ := [Word]) (Γ := [Word,Flag])
  (LawfulElgotModel.rel machine ops)

def alternative : Candidate tests original :=
  ⟨unrolled,unrollCorrect (LawfulElgotModel.rel machine ops)⟩

def target : Typed.Driver.Target Term (Option Nat) where
  Lowered d := Lower.StateProgram.{_,_,_,_,_,0} runtime ops Lower.wordFlag d
  lower := lower
  fragment p := p.fragment
  gas p := p.gas

abbrev Artifact := Typed.Driver.Artifact target
abbrev prepare := target.prepare

private def prepared := (prepare original).toOption.get (by decide +kernel)

def baseline : Artifact := prepared.val

theorem baselineSource : baseline.source = original := by
  unfold baseline
  exact prepared.property

abbrev Eligible := Typed.Driver.Eligible tests baseline
def feasible := (target.admit tests baselineSource alternative).toOption.toList

def select (cost : Artifact → Nat) := Candidate.choose cost feasible

def expected (cd : CallData) (st : Nat → Nat) : Outcome :=
  if wrap256 (cd.word 32) = 0 then
    .returned (beBytes 32 (triangle (wrap256 (cd.word 0)))) st []
  else .reverted []

/-- Arbitrary cost and pool. The ABI guard, the returned word and the
absence of storage accesses hold for the exact selected bytecode. -/
theorem runSelected (pool : List Eligible) (cost : Artifact → Nat) (cd : CallData) (st : Nat → Nat) :
    ∃ gas, Machine.EndsIn cd (Candidate.choose cost pool).winner.term.code (fun _ => False)
      ⟨0, [], World.entry st⟩ gas (expected cd st) := by
  let c := (Candidate.choose cost pool).winner
  obtain ⟨p, _, asm, _⟩ := c.term.assembled
  let cert := (verify (wrap256 (cd.word 0)) (inputs cd).2.1
    (Nat.mod_lt _ (show 0 < wordMod by decide))).frame (F := caller) (PRSA.idLeft ()) ()
  obtain ⟨out,path,ticket⟩ := cert.total framedEvidence
  have checked := accounted cd ticket
  have eq : Relational.Agree (baseline.source.eval model (inputs cd))
      (c.term.source.eval model (inputs cd)) := c.correct (inputs cd)
  rw [baselineSource] at eq
  obtain ⟨run⟩ := (eq () out).mp ⟨path⟩
  have proof := Command.Verify.trivial (E := Unit) ops c.term.source (inputs cd) ()
  unfold expected
  cases out with
  | inl e =>
    rw [if_neg checked]
    obtain ⟨g, _, ends⟩ := p.abort asm cd (w := World.entry st) proof run (data := []) rfl trivial
    exact ⟨g, ends⟩
  | inr xs =>
    obtain ⟨g, dst, _, ends, _, change⟩ := p.sound asm cd (w := World.entry st) proof run trivial
    have eq : dst = World.entry st := change
    rw [Lower.outputs_single, eq] at ends
    rw [if_pos checked.1, ← checked.2]
    exact ⟨g, ends⟩

end Sonatina.Examples.Triangle
