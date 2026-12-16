import SonatinaExamples.Branch
import SonatinaExamples.Checks.Source

/-! # Whole pipeline checks for conditional byte and word returns -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.CompiledBranch

open Prelude Branch BranchCompiler

theorem sizeChoice : share .bytes = true := rfl
theorem gasChoice : share .gas = false := rfl

theorem small (s : Source) : emit .bytes (initial s) = BranchCode.emit true s.onZero s.onNonzero := rfl
theorem fast (s : Source) : emit .gas (initial s) = BranchCode.emit false s.onZero s.onNonzero := rfl

theorem sizes (s : Source) :
    (codeSize (emit .bytes (initial s)), codeSize (emit .gas (initial s))) = (20, 22) := by
  rw [small s, fast s]; rfl

theorem bounds : (worst (share .bytes), worst (share .gas)) = (46, 35) := rfl

theorem targets (s : Source) :
    (jumpTarget (emit .bytes (initial s)) 10, jumpTarget (emit .bytes (initial s)) 13,
      jumpTarget (emit .gas (initial s)) 13) = (some 7, some 9, some 10) := by
  rw [small s, fast s]; rfl

def program : Source := ⟨7, 42⟩

theorem keep (o : Objective) : chosen o program = initial program := rfl

/-- Different literals, identical low byte. Both objectives eliminate the test. -/
theorem straight (o : Objective) : compile o ⟨7, 263⟩ = BranchCode.plain 7 := by
  cases o <;> rfl

theorem foldedBytes (o : Objective) : bytes o ⟨7, 263⟩ =
    [0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] :=
  (congrArg encode (straight o)).trans rfl

theorem sharedBytes : bytes .bytes program =
    [0x5f, 0x35, 0x60, 0x0a, 0x57, 0x60, 0x07, 0x60, 0x0d, 0x56,
     0x5b, 0x60, 0x2a, 0x5b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] :=
  (congrArg (fun p => encode (emit .bytes p)) (keep .bytes)).trans rfl

theorem copiedBytes : bytes .gas program =
    [0x5f, 0x35, 0x60, 0x0d, 0x57, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20,
     0x5f, 0xf3, 0x5b, 0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] :=
  (congrArg (fun p => encode (emit .gas p)) (keep .gas)).trans rfl

def call (x : Nat) : CallData := ⟨0, 32, fun i => if i = 0 then x else 0⟩

theorem onZero (st : Nat → Nat) :
    Machine.run (call 0) (compile .bytes program) 16 ⟨0, [], [], 0, st⟩ =
      some (46, some ([7], st)) := by
  with_unfolding_all exact BranchCompiler.correct .bytes program (call 0) st

theorem onNonzero (st : Nat → Nat) :
    Machine.run (call 1) (compile .gas program) 16 ⟨0, [], [], 0, st⟩ =
      some (35, some ([42], st)) := by
  with_unfolding_all exact BranchCompiler.correct .gas program (call 1) st

/-- The backend can emit the constant even when it disagrees with the source. -/
theorem wrongOnNonzero (o : Objective) (st : Nat → Nat) :
    (Machine.run (call 1) (emit o (returnLiteral 7)) 16 ⟨0, [], [], 0, st⟩ =
      some (16, some ([7], st))) ∧
    (program.eval (BranchCode.flag (call 1)) ≠ 7) :=
  ⟨BranchCompiler.run o (returnLiteral 7) (call 1) st, fun h => Checks.Source.different h.symm⟩

/-- Pricing and emission depend only on the term of a candidate. -/
theorem certificateIndependent {p : Program} (o : Objective) (q : Candidate tests p)
    (other : Contextual.Equivalent tests p q.term) :
    let r := {q with correct := other}
    (cost o r.term = cost o q.term) ∧ (encode (emit o r.term) = encode (emit o q.term)) :=
  ⟨rfl, rfl⟩

end Sonatina.Examples.Checks.CompiledBranch

namespace Sonatina.Examples.Checks.RuntimeBranch

open Runtime BranchCode
open BranchCompiler (Objective)

def normal : Source := ⟨.x, .y⟩
def reverseArgs : Source := ⟨.y, .x⟩

theorem prices :
    (price .bytes true, price .bytes false, price .gas true, price .gas false) =
      (22, 24, 49, 38) := rfl

theorem layouts :
    compile .bytes normal = emitLoads true xSlot ySlot ∧
    compile .gas normal = emitLoads false xSlot ySlot ∧
    compile .bytes reverseArgs = emitLoads true ySlot xSlot ∧
    compile .gas reverseArgs = emitLoads false ySlot xSlot :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem oneLoad (o : Objective) :
    compile o ⟨.x, .x⟩ = plainLoad xSlot ∧ compile o ⟨.y, .y⟩ = plainLoad ySlot := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Prefer a term without the terminal exchange. Both terms route to
the same loads, so target-only costs leave the source first. -/
private def preferFused (p : Program) : Nat :=
  if (Sequent.Exchange.find (V := Sequent.Structural.valBase) p.val).isSome then 1 else 0

theorem secondWins (s : Source) :
    (select s preferFused).winner.term = (reduced s).term ∧
    (select s preferFused).position = .there .here := ⟨rfl, rfl⟩

theorem originalWins (o : Objective) (s : Source) : chosen o s = initial s := by
  cases s with
  | mk lo hi => cases lo <;> cases hi <;> cases o <;> rfl

theorem fusedRun (o : Objective) (s : Source) (cd : CallData)
    (st : Nat → Nat) (valid : ∀ k, st k < wordMod) :
    let p := (select s preferFused).winner.term
    Machine.WellFormed ⟨0, [], [], 0, st⟩ ∧
    Machine.run cd (emit (share o) p) 16 ⟨0, [], [], 0, st⟩ =
      some (pathGas (share o) p (flag cd), some ([s.eval cd], st)) :=
  ⟨entryWellFormed st valid, runSelected (share o) s preferFused [reduced s] cd st⟩

private def call (b : Nat) : CallData :=
  ⟨0, 96, fun | 0 => b | 32 => 7 | 64 => 263 | _ => 0⟩

private theorem unequal : (7 : Nat) ≠ 263 := by decide

/-- Both words have low byte 7. A constant route still fails on the right. -/
theorem badFold : ¬ Contextual.Equivalent tests (initial normal) (initial ⟨.x, .x⟩) :=
  fun h => unequal (((initialCorrect normal (call 1)).trans (h (call 1))).trans
    (initialCorrect ⟨.x, .x⟩ (call 1)).symm).symm

theorem misrouted : ¬ Contextual.Equivalent tests (initial normal) (initial reverseArgs) :=
  fun h => unequal (((initialCorrect normal (call 0)).trans (h (call 0))).trans
    (initialCorrect reverseArgs (call 0)).symm)

theorem rightWord (o : Objective) (st : Nat → Nat) :
    Machine.run (call 1) (compile o normal) 16 ⟨0, [], [], 0, st⟩ =
      some (pathGas (share o) (chosen o normal) true, some ([263], st)) :=
  correct o normal (call 1) st

theorem intoImmediate :
    ¬ ValidTargets [.push ⟨0, by decide⟩ 1, .jump, .jumpdest] := by
  rintro ⟨⟨a, k, prev, _, ok⟩, _⟩
  cases prev
  exact nomatch ok

theorem unsupported :
    route (A := word) (.join (.cut .unit .nil (.covar .here))
      (.right (.right (.right .nil))) (.drop (initial normal).val)) = none := rfl

end Sonatina.Examples.Checks.RuntimeBranch
