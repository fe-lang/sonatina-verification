import Sonatina.Analysis.Discover
import Backend.Evm.Dialects.WordArith
import Backend.Evm.Driver
import Backend.Evm.Lower

/-!
# Two reuse decisions competing for stack space

Both let-bound expressions depend on the first word. Each result is
consumed twice, after the reduction of the input vector. Inlining a cut
recomputes that expression but shortens its live range. The stack budget
is an independent coordinate of the certified search.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Pressure
open Prelude Binding Sequent Typed Typed.Lower

abbrev W : Ty Bool := .base true
abbrev L := WordArith.sig true
abbrev args (n : Nat) := Input.wordsCtx true (n+1)
abbrev Term (n : Nat) := Command L [W] (args n)
abbrev Config (n : Nat) := Nat × Term n
abbrev ops : PureOp L V := WordArith.nat (w := true) rfl
abbrev model := LawfulElgotModel.observe L V ops

private def chain : Nat → Producer L W [W]
  | 0 => .var
  | n+1 => .prim .pred (chain n)

private def sum : (n : Nat) → Producer L W (Input.wordsCtx true n)
  | 0 => .const .zero
  | n+1 => .prim .add (.pair .var (.left (.allRight _)) (sum n))

private def twicePlus {Γ : Ctx Bool} (p : Producer L W Γ) : Producer L W (W :: Γ) :=
  .prim .add (.pair (.prim .add (.pair .var (.both .nil) .var)) (.left (.allRight _)) p)

def source (n a b : Nat) : Term n :=
  .cut (chain a) (.both (.allRight _)) (.muTilde
    (.cut (chain b) (.right (.both (.allRight _))) (.muTilde
      (.cut (twicePlus (twicePlus (sum (n+1)))) (Cover.allRight _).flip (.covar .here)))))

def tests (n : Nat) := (Contextual.Tests.ofModel (D := [W]) (Γ := args n) model).pull
  (Prod.snd (α := Nat))

/-- The recognizer uses the primitive count only to choose which binder to
try. The equality of the recomputed value comes from substitution. -/
def sites (n a b : Nat) : List (Discover.Site (tests n)) :=
  [a,b].map fun size =>
    Discover.keepPolicy (Discover.scan model (Discover.Rule.inlineCut model (· == size)))

/-- Two ordered reuse sites and, optionally, a policy choice. The baseline
policy remains an option after each source transformation. -/
def schedule (n a b : Nat) (limits : List Nat) : List (Discover.Site (tests n)) :=
  sites n a b ++ match limits with
  | [] => []
  | _ :: _ => [Discover.retune (.ofModel model) limits]

variable {n : Nat}

def answer (d : Term n) (hd : d.isStraight) (cd : CallData) :=
  ExitVal.get (d.runPure V ops hd ((Input.words true (n+1)).read cd))

structure Compiled (x : Config n) where
  straight : x.2.isStraight
  program : Program (answer x.2 straight)

def target (n : Nat) : Typed.Driver.Target (Config n) (Nat × Nat) where
  Lowered := Compiled
  lower x :=
    match x.2.decidePermits false false with
    | .isFalse _ => .error ⟨[], .invalidEntry⟩
    | .isTrue ok => (compilePureSpillingExcept (ops := ops) (compileWord true) x.1
        ⟨1,by decide⟩ (Input.words true (n+1)) x.2 ok).map (Compiled.mk ok)
  fragment p := p.program.fragment
  gas p := (p.program.gas,p.program.spillSlots)
  memoryEnd m := some (addr m.2)

abbrev Artifact (n : Nat) := Typed.Driver.Artifact (target n)

def sample (n : Nat) := CallData.ofWords 0 0 ((List.range (n+1)).map (· + 21))

def executed (a : Artifact n) := Machine.run (sample n) a.code a.code.length
  ⟨0,[],World.entry (fun _ => 0)⟩

/-- On straight-line programs the instruction count suffices. Missing sample
measurements pay the proved upper bound. -/
def actual (a : Artifact n) : Nat := match executed a with
  | some (g,_) => g
  | none => a.gas.1

theorem runSelected (base : Artifact n) (pool : List (Typed.Driver.Eligible (tests n) base))
    (cost : Artifact n → Nat) (cd : CallData) (st : Storage) :
    let winner := (Candidate.choose cost pool).winner.term
    ∃ (hd : base.source.2.isStraight) (g : Nat), g ≤ winner.gas.1 ∧
      Machine.EndsIn cd winner.code (fun _ => False) ⟨0,[],World.entry st⟩ g
        (.returned (beBytes 32 (answer base.source.2 hd cd)) st []) := by
  let x := (Candidate.choose cost pool).winner
  obtain ⟨b,_⟩ := base.assembled
  obtain ⟨c,_,emitted,_,_,gas⟩ := x.term.assembled
  have same : answer base.source.2 b.straight cd = answer x.term.source.2 c.straight cd :=
    congrArg (ExitVal.get (A := W) (V := V)) (Command.runPureEq V ops
      b.straight c.straight _ (x.correct ((Input.words true (n+1)).read cd)))
  refine ⟨b.straight,?_⟩
  rw [same,← gas]
  exact c.program.confined emitted cd st

end Sonatina.Examples.Pressure
