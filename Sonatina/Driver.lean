import Sonatina.Core.Choice

/-!
# Selecting successfully compiled alternatives

A target may reject a source during lowering or reject its certificate
during emission. Only a successful emission supplies code to measure.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Driver

universe u c v w z

structure Target (S : Type u) (Code : Type c) (Metrics : Type v) where
  Lowered : S → Type w
  lower : (d : S) → Option (Lowered d)
  finish : {d : S} → Lowered d → Option Code
  measure : {d : S} → Lowered d → Code → Metrics

variable {S : Type u} {Code : Type c} {Metrics : Type v} {O : Type z}
  {T : Target.{u,c,v,w} S Code Metrics}

def Target.emit (T : Target S Code Metrics) (d : S) : Option Code :=
  (T.lower d).bind fun p => T.finish p

/-- The proof ties the emitted code and cached measurements to one lowering.
The certificate itself is erased from the executable selection pool. -/
structure Artifact (T : Target S Code Metrics) where
  source : S
  code : Code
  metrics : Metrics
  valid : ∃ p, T.lower source = some p ∧ T.finish p = some code ∧ T.measure p code = metrics

def Target.prepare (T : Target S Code Metrics) (d : S) :
    Option {a : Artifact T // a.source = d} :=
  match h : T.lower d with
  | none => none
  | some p =>
    match e : T.finish p with
    | none => none
    | some code => some ⟨⟨d, code, T.measure p code, ⟨p,h,e,rfl⟩⟩,rfl⟩

theorem Artifact.ready (a : Artifact T) : T.emit a.source = some a.code := by
  obtain ⟨p,h,e,_⟩ := a.valid
  unfold Target.emit
  rw [h]
  exact e

abbrev Eligible (tests : Contextual.Tests S O) (base : Artifact T) :=
  Candidate (tests.pull Artifact.source) base

/-- The given source equivalence must start at the actual baseline artifact. -/
def Target.admit (T : Target S Code Metrics) (tests : Contextual.Tests S O)
    {base : Artifact T} {d : S} (h : base.source = d) (c : Candidate tests d) :
    Option (Eligible tests base) := do
  let a ← T.prepare c.term
  return ⟨a.val, show Contextual.Equivalent tests base.source a.val.source from
    by rw [h, a.property]; exact c.correct⟩

theorem failedUnselectable {tests : Contextual.Tests S O} {base : Artifact T}
    (pool : List (Eligible tests base)) (cost : Artifact T → Nat)
    (d : S) (h : T.emit d = none) :
    (Candidate.choose cost pool).winner.term.source ≠ d := by
  intro bad
  have ok := (Candidate.choose cost pool).winner.term.ready
  rw [bad, h] at ok
  cases ok

end Sonatina.Driver
