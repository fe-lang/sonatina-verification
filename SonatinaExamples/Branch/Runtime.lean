import Sonatina.Analysis.Exchange
import SonatinaExamples.Branch.Source
import SonatinaExamples.Branch.Word
import SonatinaExamples.Branch.Code

/-! # Routing two open operands through a conditional

The caller observes the first field. Both arms return both operands
in the order determined by their occurrence covers. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Runtime

open Sonatina.Sequent Sonatina.Binding

variable {A : Ty Structural.Base}

abbrev Order (A : Ty Structural.Base) := Cover [A] [A] [A, A]
abbrev Arm (A : Ty Structural.Base) := Command Structural [.tensor A A] [A, A]
abbrev Term (A : Ty Structural.Base) := Command Structural [.tensor A A] [A, Branch.bit, A]

@[match_pattern] def pairWith (w : Order A) (k : Exchange.Handler Structural A) : Arm A :=
  .cut (.pair .var w .var) (.left (.left .nil)) k

@[match_pattern] def branchOn (l r : Arm A) : Term A :=
  .cut .var (.right (.left (.right .nil))) (.caseSum (.drop l) (.both (.both .nil)) (.drop r))

def xSlot : Fin 256 := ⟨32, by decide⟩
def ySlot : Fin 256 := ⟨64, by decide⟩

/-- Apply the same occurrence cover to symbolic calldata addresses. -/
private def slots (w : Order A) (x y : Fin 256) :=
  let p := w.split (F := fun _ => Fin 256) ⟨x, y, ⟨⟩⟩
  (p.1.1, p.2.1)

private def tracks (d : Arm A) (x y a : Fin 256) : Prop :=
  ∀ read : Fin 256 → Val Structural.valBase A, (Structural.run d ⟨read x, read y, ⟨⟩⟩).1 = read a

private theorem direct (x y : Fin 256) : (w : Order A) →
    tracks (pairWith w (.covar .here)) x y (slots w x y).1
  | .left (.right .nil) | .right (.left .nil) => fun _ => rfl

private theorem reversed (x y : Fin 256) : (w : Order A) →
    tracks (pairWith w (Exchange.swap A)) x y (slots w x y).2
  | .left (.right .nil) | .right (.left .nil) => fun _ => rfl

set_option backward.match.sparseCases false in
private def routeArm (x y : Fin 256) : (d : Arm A) → Option { a // tracks d x y a }
  | pairWith w (.covar .here) =>
    some ⟨_, direct x y w⟩
  | pairWith w (Exchange.swap _) =>
    some ⟨_, reversed x y w⟩
  | _ => none

abbrev Loads := Fin 256 × Fin 256

def atFlag (a : Loads) (b : Bool) := if b then a.2 else a.1

def bind (b : Bool) (x y : Val Structural.valBase A) : Env Structural.valBase [A, Branch.bit, A] :=
  ⟨x, if b then Sum.inr () else Sum.inl (), y, ⟨⟩⟩

def Routes (d : Term A) (a : Loads) : Prop :=
  ∀ (read : Fin 256 → Val Structural.valBase A) (b : Bool),
    (Structural.run d (bind (A := A) b (read xSlot) (read ySlot))).1 = read (atFlag a b)

set_option backward.match.sparseCases false in
/-- The middle occurrence supplies the flag. Route each arm's remaining
occurrences independently, rejecting unsupported terms. -/
def route : (d : Term A) → Option { a // Routes d a }
  | branchOn l r => do
    let x ← routeArm xSlot ySlot l
    let y ← routeArm xSlot ySlot r
    return ⟨(x.val, y.val), fun read b => by
      cases b
      · exact x.property read
      · exact y.property read⟩
  | _ => none

/-- A routed program stores just the original sequent. The backend
requires that recognition succeeds before a term enters its pool. -/
abbrev Program := { d : Term word // (route d).isSome = true }

def operands (p : Program) := (route p.val).get p.property

/-- Evaluate the open term with actual runtime inputs. Only the first
returned field is observable. -/
def result (p : Program) (cd : CallData) : Nat :=
  unpack (Structural.run p.val (bind (A := word) (BranchCode.flag cd)
    (pack (cd.word 32)) (pack (cd.word 64)))).1

def tests : Contextual.Tests Program Nat := ⟨CallData, fun cd p => result p cd⟩

theorem readsOperand (p : Program) (cd : CallData) :
    result p cd = BranchCode.load cd (atFlag (operands p).val (BranchCode.flag cd)) :=
  let read := fun a : Fin 256 => pack (cd.word a.val)
  (congrArg unpack ((operands p).property read (BranchCode.flag cd))).trans
    (unpack_pack _)

inductive Input where
  | x
  | y

structure Source where
  onZero : Input
  onNonzero : Input

def Source.eval (s : Source) (cd : CallData) : Nat :=
  match (if BranchCode.flag cd then s.onNonzero else s.onZero) with
  | .x => wrap256 (cd.word 32)
  | .y => wrap256 (cd.word 64)

def order : Input → Order A
  | .x => .left (.right .nil)
  | .y => .right (.left .nil)

private def leftArm (s : Source) : Arm word :=
  pairWith (order s.onZero) (.covar .here)

/-- The pair supplier and the order of its locally bound fields are
independent choices. This decomposition presents a tensor redex. -/
def rightArm (s : Source) : Arm word :=
  pairWith (order (A := word) s.onNonzero).flip (Exchange.swap word)

def initial (s : Source) : Program :=
  ⟨branchOn (leftArm s) (rightArm s), rfl⟩

theorem initialCorrect (s : Source) (cd : CallData) :
    s.eval cd = result (initial s) cd := by
  rw [readsOperand]
  cases s with
  | mk lo hi => cases lo <;> cases hi <;> unfold Source.eval <;> cases BranchCode.flag cd <;> rfl

/-- Move a field exchange into the pair's input cover. This is valid even
on unequal operands because the supplier changes with the consumer. -/
theorem fuse (w : Order A) (ρ : Env Structural.valBase [A, A]) :
    Structural.run (pairWith w (Exchange.swap A)) ρ = Structural.run (pairWith w.flip (.covar .here)) ρ :=
  (congrArg (fun r : Env Structural.valBase [A] × Env Structural.valBase [A] => (r.1.1, r.2.1)) (w.splitFlip ρ)).symm

def reduced (s : Source) : Candidate tests (initial s) :=
  let w := (order (A := word) s.onNonzero).flip
  let term : Program := ⟨branchOn (leftArm s) (pairWith w.flip (.covar .here)), rfl⟩
  ⟨term, by
    intro cd
    change result (initial s) cd = result term cd
    unfold result
    cases BranchCode.flag cd with
    | false => rfl
    | true =>
      exact congrArg (fun z : Val Structural.valBase (Exchange.Pair word) => unpack z.1)
        (fuse w ⟨pack (cd.word 32), pack (cd.word 64), ⟨⟩⟩)⟩

def select (s : Source) (cost : Program → Nat) :=
  Candidate.choose cost [reduced s]

open BranchCode

/-- Fold the test only if both arms route to the same input position. -/
def emit (shared : Bool) (p : Program) : List Opcode :=
  let a := (operands p).val
  if a.1 = a.2 then plainLoad a.1 else emitLoads shared a.1 a.2

def pathGas (shared : Bool) (p : Program) (b : Bool) : Nat :=
  let a := (operands p).val
  if a.1 = a.2 then plainLoadGas else loadGas shared b

theorem byteCount (shared : Bool) (p : Program) :
    let a := (operands p).val
    (encode (emit shared p)).length =
      if a.1 = a.2 then 9 else if shared then 22 else 24 := by
  dsimp only [emit]
  split
  · exact plainLoadByteCount _
  · exact loadByteCount _ _ _

theorem targets (shared : Bool) (p : Program) : ValidTargets (emit shared p) := by
  dsimp only [emit]
  split
  · exact plainLoadTargets _
  · exact loadTargets _ _ _

theorem run (shared : Bool) (p : Program) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (emit shared p) 16 ⟨0, [], [], 0, st⟩ =
      some (pathGas shared p (flag cd), some ([result p cd], st)) := by
  rw [readsOperand]
  dsimp only [emit, pathGas, atFlag]
  split
  · rename_i same
    rw [← same, ite_self]
    exact plainLoadRun _ _ _
  · exact runLoads _ _ _ _ _

/-- Transport a source certificate through any member of its candidate pool. -/
theorem runCandidate {s : Source} {p : Program} (shared : Bool)
    (input : ∀ cd : CallData, s.eval cd = result p cd) (q : Candidate tests p)
    (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (emit shared q.term) 16 ⟨0, [], [], 0, st⟩ =
      some (pathGas shared q.term (flag cd), some ([s.eval cd], st)) :=
  (run shared q.term cd st).trans
    (congrArg (fun v => some (pathGas shared q.term (flag cd), some ([v], st)))
      ((input cd).trans (q.correct cd)).symm)

/-- Choose before binding calldata. Every admitted replacement has the
same full-word observer as the source, independent of the cost policy. -/
theorem runSelected (shared : Bool) (s : Source) (cost : Program → Nat)
    (others : List (Candidate tests (initial s))) (cd : CallData) (st : Nat → Nat) :
    let p := (Candidate.choose cost others).winner.term
    Machine.run cd (emit shared p) 16 ⟨0, [], [], 0, st⟩ =
      some (pathGas shared p (flag cd), some ([s.eval cd], st)) :=
  runCandidate shared (initialCorrect s) (Candidate.choose cost others).winner cd st

end Sonatina.Examples.Runtime
