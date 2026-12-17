import Sonatina.Sequent.Verify
import Sonatina.Core.Choice
import Backend.Evm.Lower

/-!
# Guarded triangular sums with an unrolled alternative

The first calldata word is a counter. A nonzero second word requests a clean
revert. A successful execution adds the counter down to one modulo 2^256.
-/

set_option autoImplicit false
set_option genInjectivity false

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
abbrev Term := Command L [Word] [Word,Flag]
abbrev Out := Relational.Out Unit Unit (ExitVal V [Word])

def test (n : Nat) : Val V Flag :=
  if wrap256 n = 0 then .inl () else .inr ()

def dec (n : Nat) := wrap256 (wordMod + wrap256 n - wrap256 1)

def ops : PureOp L V
  | _, _, .zero, _ => (0 : Nat)
  | _, _, .test, n => test n
  | _, _, .dec, n => dec n
  | _, _, .add, p => wrap256 (Nat.add p.1 p.2)

def machine : Container.Machine (Eff L V) Unit Unit := fun _ => .inl ()
abbrev model := ElgotModel.rel machine ops

private def start : Producer L State [Word] :=
  .pair .var (.left .nil) (.prim .zero .unit)

private def operands : Producer L State [Word, Word] :=
  .pair .var (.left (.right .nil)) .var

/-- Split the two-word state, test the counter, return the accumulator at
zero, and otherwise send both updated fields back to the head exit. -/
def step : Consumer L State [State, Word] [] :=
  .split (.cut (.prim .test .var) (.both (.right .nil))
    (.caseSum (.drop (.cut .var (.left .nil) (.covar (.there .here))))
      (.right (.both .nil))
      (.drop (.cut (.pair (.prim .dec .var) (.both (.right .nil)) (.prim .add operands))
        (.left (.left .nil)) (.covar .here)))))

def guarded (k : Consumer L State [State, Word] []) : Term :=
  .cut .var (.right (.left .nil)) (.caseSum (.drop (.loop start k))
    (.left .nil) (.drop (.perform .revert .unit .nil .absurd)))

def original := guarded step
def unrolled := guarded step.twice

theorem unrollCorrect (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word,Flag]) :
    M.Rel (original.eval M.toElgotModel ρ) (unrolled.eval M.toElgotModel ρ) := by
  rcases ρ with ⟨n, (_ | _), _⟩
  · exact Command.loopUnroll2 M start step ⟨n,⟨⟩⟩
  · exact M.refl _

/-- Accumulating sum of the first n positive integers in word arithmetic. -/
def sumTo : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumTo n (wrap256 (n+1 + acc))

def triangle (n : Nat) := sumTo n 0

private theorem testSucc {n : Nat} (h : n+1 < wordMod) : test (n+1) = .inr () :=
  if_neg (fun eq : wrap256 (n+1) = 0 => nomatch (wrap256_of_lt h).symm.trans eq)

private def rounds : (n acc : Nat) → n < wordMod →
    Relational.iter (step.eval model ⟨⟩) (n, acc) () (.inr (.inl (sumTo n acc), ()))
  | 0, _, _ => .exit ⟨⟨rfl⟩⟩
  | n+1, acc, h => by
    refine .next (a' := ((n, wrap256 (n+1 + acc)), ())) ?_
      (rounds n _ (Nat.lt_of_succ_lt h))
    change Sum.elim
      (fun _ => Relational.ret (Sum.inr (.inl acc : ExitVal V [Word])))
      (fun _ => Relational.ret (Sum.inl (dec (n+1), wrap256 (n+1 + acc))))
      (test (n+1)) () (.inr (.inl (n, wrap256 (n+1 + acc)), ()))
    rw [testSucc h]
    exact ⟨⟨congrArg (fun t => Sum.inr (Sum.inl (t, wrap256 (n+1 + acc)), ()))
      (wrap256_pred h)⟩⟩

def spec : DepPoly ((Eff L V).runtime Unit Unit) where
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
    Command.Verify ops spec (Receipt n flag) original ⟨n,flag,⟨⟩⟩ () := by
  refine .cut ?_
  cases flag with
  | inr => exact .inr (.drop (.perform () (fun _ _ => ⟨rfl⟩) (fun x => PEmpty.elim x)))
  | inl =>
    refine .inl (.drop (.loop (fun a _ => Progress n a.1 a.2) ⟨0,hn,rfl,rfl⟩ ?_))
    rintro ⟨left,acc⟩ s progress
    refine .split (.cut ?_)
    cases left with
    | zero => exact .inl (.drop (.cut (.covar ⟨⟨rfl⟩, progress⟩)))
    | succ m =>
      change Consumer.Verify ops spec _ _ _ (test (m+1)) _
      rw [testSucc progress.bound]
      refine .inr (.drop (.cut (.covar ?_)))
      change Progress n (wrap256 (wordMod + wrap256 (m+1) - 1)) (wrap256 (Nat.add (m+1) acc))
      rw [wrap256_pred progress.bound]
      exact ⟨progress.steps+1, Nat.lt_of_succ_lt progress.bound,
        (Nat.succ_add m progress.steps).symm.trans progress.iterations, progress.result⟩

def receipt (n : Nat) (flag : Val V Flag) (hn : n < wordMod) {out : Out}
    (path : original.eval model ⟨n,flag,⟨⟩⟩ () out) : Framed (Receipt n flag) () out :=
  let cert := (verify n flag hn).frame (F := caller) (PRSA.idLeft ()) ()
  cert.run framedEvidence path

private abbrev inputs (cd : CallData) : Env V [Word,Flag] := Lower.inputs cd

private def result (cd : CallData) : Out :=
  Sum.elim (fun _ => .inr (.inl (triangle (inputs cd).1), ()))
    (fun _ => .inl ()) (inputs cd).2.1

private def path (cd : CallData) : original.eval model (inputs cd) () (result cd) := by
  have h : Nat.lt (inputs cd).1 wordMod := Nat.mod_lt _ (show 0 < wordMod by decide)
  unfold result
  generalize inputs cd = ρ at *
  rcases ρ with ⟨n, (_ | _), _⟩
  · exact rounds n 0 h
  · exact ⟨⟨rfl⟩⟩

def Correct (cd : CallData) : Out → Prop
  | .inl _ => wrap256 (cd.word 32) ≠ 0
  | .inr (z,_) => wrap256 (cd.word 32) = 0 ∧ ExitVal.get z = triangle (wrap256 (cd.word 0))

/-- The loop invariant accounts for the exact number of iterations and
the returned word. No other terminating result passes the guard. -/
theorem accounted (cd : CallData) {out : Out} (run : original.eval model (inputs cd) () out) :
    Correct cd out := by
  have cert := receipt (wrap256 (cd.word 0)) (inputs cd).2.1
    (Nat.mod_lt (cd.word 0) (show 0 < wordMod by decide)) run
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
  args := .word
  code := .before .iszero .iszero
  gas := 6
  sound := by
    intro cd x s hs
    have run : Runs (.before (.iszero (h := h)) .iszero) cd (x :: s)
        ((if wrap256 (if wrap256 x = 0 then 1 else 0) = 0 then 1 else 0) :: s) 6 :=
      Runs.then (Runs.iszero hs) (Runs.iszero hs)
    change Runs _ _ _ (Lower.pack Flag (test x) :: s) _
    unfold test
    by_cases hx : wrap256 x = 0
    · rw [if_pos hx] at run ⊢
      exact run
    · rw [if_neg hx] at run ⊢
      exact run

private def decrementCode (h : Nat) : Lower.PureCode (L := L) ops Arithmetic.dec h where
  args := .word
  code := predWord
  gas := 9
  sound cd x s hs := by
    have packEq (v : Val V Word) : Lower.pack Word v = v := rfl
    have opEq : ops Arithmetic.dec x = dec x := rfl
    change Runs _ cd (x :: s) (Lower.pack Word (ops Arithmetic.dec x) :: s) 9
    rw [packEq, opEq, dec]
    exact Runs.predWord (x := x) hs

private def addCode (h : Nat) : Lower.PureCode (L := L) ops Arithmetic.add h where
  args := .pair .word .word
  code := .add
  gas := 3
  sound _ x _ hs := Runs.add (x := x.1) (y := x.2) hs

def compilePure : Lower.PureCompiler (L := L) ops
  | _, _, .zero, _ => some ⟨.unit, .push0, 2, fun _ _ _ hs => Runs.push0 hs⟩
  | _, _, .test, h => some (testCode h)
  | _, _, .dec, h => some (decrementCode h)
  | _, _, .add, h => some (addCode h)

def runtime : Lower.Runtime L Unit Unit where
  machine := machine
  Refines _ _ := True
  Change _ _ a b := b = a
  Reverts _ := True
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := rfl
  trans ab bc := bc.trans ab

def effects : Lower.EffectCompiler runtime
  | _, _, .revert, _ => some ⟨.unit, .zero⟩

def lower (d : Term) :=
  Lower.compileRel (L := L) (ops := ops) compilePure effects byte Lower.wordFlag d

def emit (d : Term) : Option (List Opcode) :=
  (lower d).bind fun p => assemble p.fragment

/-- A program specifies its observable outcome on each input and certifies
a finite evaluation producing that outcome, including clean stops. -/
structure Program where
  term : Term
  output : CallData → Out
  realizes : ∀ cd, Nonempty (term.eval model (inputs cd) () (output cd))

def tests : Contextual.Tests Program Out := ⟨CallData, fun cd p => p.output cd⟩

def source : Program := ⟨original, result, fun cd => ⟨path cd⟩⟩

def alternative : Candidate tests source :=
  ⟨⟨unrolled, result, fun cd =>
    (unrollCorrect (LawfulElgotModel.rel machine ops) (inputs cd) () (result cd)).mp
      (source.realizes cd)⟩, fun _ => rfl⟩

structure Artifact where
  program : Program
  code : List Opcode
  bytes : Nat
  peak : Nat
  valid : ∃ p, lower program.term = some p ∧ assemble p.fragment = some code ∧
    p.fragment.byteSize = bytes ∧ p.fragment.maxStack = peak

def prepare (d : Program) : Option {a : Artifact // a.program = d} :=
  match h : lower d.term with
  | none => none
  | some p =>
    match e : assemble p.fragment with
    | none => none
    | some code =>
      some ⟨⟨d, code, p.fragment.byteSize, p.fragment.maxStack, ⟨p,h,e,rfl,rfl⟩⟩, rfl⟩

theorem encodedBytes (a : Artifact) : (encode a.code).length = a.bytes := by
  obtain ⟨p, _, asm, size, _⟩ := a.valid
  exact (assemble_length (f := p.fragment) asm).trans size

private def prepared := (prepare source).get (by decide +kernel)

def baseline : Artifact := prepared.val

theorem baselineSource : baseline.program = source := by
  unfold baseline
  exact prepared.property

abbrev Eligible := Candidate (tests.pull Artifact.program) baseline

def admit {base : Artifact} {d : Program} (h : base.program = d) (c : Candidate tests d) :
    Option (Candidate (tests.pull Artifact.program) base) := do
  let a ← prepare c.term
  return ⟨a.val, fun t =>
    (congrArg (tests.observe t) h).trans ((c.correct t).trans
      (congrArg (tests.observe t) a.property.symm))⟩

def feasible := (admit baselineSource alternative).toList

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
  obtain ⟨p, _, asm, _⟩ := c.term.valid
  have same : result cd = c.term.program.output cd :=
    (congrArg (tests.observe cd) baselineSource.symm).trans (c.correct cd)
  obtain ⟨run⟩ := c.term.program.realizes cd
  rw [← same] at run
  have checked := accounted cd (path cd)
  unfold expected
  generalize result cd = out at run checked
  cases out with
  | inl e =>
    rw [if_neg checked]
    obtain ⟨g, _, ends⟩ := p.abort asm cd (st := st) run trivial trivial
    exact ⟨g, ends⟩
  | inr xs =>
    obtain ⟨g, dst, _, ends, _, change⟩ := p.sound asm cd (st := st) run trivial
    have eq : dst = st := change
    rw [eq] at ends
    rw [if_pos checked.1, ← checked.2]
    exact ⟨g, ends⟩

end Sonatina.Examples.Triangle
