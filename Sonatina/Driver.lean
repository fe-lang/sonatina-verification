import Sonatina.Core.Choice

/-!
# Selecting successfully compiled alternatives

A target may reject a source during lowering or reject its certificate
during emission. Only a successful emission supplies code to measure.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Driver

universe u c v w z e

/-- An edge from an enclosing sequent judgment into its immediate subterm. -/
inductive Locus where
  | cut | perform | joinLeft | joinRight | loop
  | muTilde | drop | split | caseLeft | caseRight
  deriving DecidableEq

/-- Paths are ordered from the root to the rejected subterm. -/
structure Reject (Reason : Type e) where
  path : List Locus
  reason : Reason
  deriving DecidableEq

def Reject.under {Reason : Type e} (edge : Locus) (r : Reject Reason) : Reject Reason :=
  ⟨edge :: r.path, r.reason⟩

/-- Inspect a rejection independently of equality on compiled certificates. -/
def rejection {Err : Type e} {A : Type u} : Except Err A → Option Err
  | .error err => some err
  | .ok _ => none

theorem rejected {Err : Type e} {A : Type u} {result : Except Err A} {err : Err}
    (h : rejection result = some err) : result = .error err := by
  cases result with
  | ok => cases h
  | error _ => cases h; rfl

structure Target (S : Type u) (Code : Type c) (Metrics : Type v) where
  Lowered : S → Type w
  Err : Type e
  lower : (d : S) → Except Err (Lowered d)
  finish : {d : S} → Lowered d → Except Err Code
  measure : {d : S} → Lowered d → Code → Metrics

variable {S : Type u} {Code : Type c} {Metrics : Type v} {O : Type z}
  {T : Target.{u,c,v,w,e} S Code Metrics}

def Target.emit (T : Target S Code Metrics) (d : S) : Except T.Err Code :=
  (T.lower d).bind fun p => T.finish p

/-- The proof ties the emitted code and cached measurements to one lowering.
The certificate itself is erased from the executable selection pool. -/
structure Artifact (T : Target S Code Metrics) where
  source : S
  code : Code
  metrics : Metrics
  valid : ∃ p, T.lower source = .ok p ∧ T.finish p = .ok code ∧ T.measure p code = metrics

def Target.prepare (T : Target S Code Metrics) (d : S) :
    Except T.Err {a : Artifact T // a.source = d} :=
  match h : T.lower d with
  | .error err => .error err
  | .ok p =>
    match e : T.finish p with
    | .error err => .error err
    | .ok code => .ok ⟨⟨d, code, T.measure p code, ⟨p,h,e,rfl⟩⟩,rfl⟩

theorem Artifact.ready (a : Artifact T) : T.emit a.source = .ok a.code := by
  obtain ⟨p,h,e,_⟩ := a.valid
  unfold Target.emit
  rw [h]
  exact e

abbrev Eligible (tests : Contextual.Tests S O) (base : Artifact T) :=
  Candidate (tests.pull Artifact.source) base

/-- An admission reports its error by default. During bounded search the
filter may explicitly request only successful artifacts. -/
class Admission (Err : Type e) (F : Type v → Type u) where
  project : {A : Type v} → Except Err A → F A

@[default_instance]
instance {Err : Type e} : Admission Err (Except Err) := ⟨id⟩

/-- The given source equivalence must start at the actual baseline artifact. -/
def Target.admit (T : Target S Code Metrics) {F : Type _ → Type _}
    [Admission T.Err F] (tests : Contextual.Tests S O)
    {base : Artifact T} {d : S} (h : base.source = d) (c : Candidate tests d) :
    F (Eligible tests base) := Admission.project (Err := T.Err) do
  let a ← T.prepare c.term
  return ⟨a.val, show Contextual.Equivalent tests base.source a.val.source from
    by rw [h, a.property]; exact c.correct⟩

theorem failedUnselectable {tests : Contextual.Tests S O} {base : Artifact T}
    (pool : List (Eligible tests base)) (cost : Artifact T → Nat)
    (d : S) {err : T.Err} (h : T.emit d = .error err) :
    (Candidate.choose cost pool).winner.term.source ≠ d := by
  intro bad
  have ok := (Candidate.choose cost pool).winner.term.ready
  rw [bad, h] at ok
  cases ok

end Sonatina.Driver

namespace Sonatina.Discover

/-- Only the pool filter consumes admissions as options. -/
scoped instance {Err : Type _} : Driver.Admission Err Option := ⟨Except.toOption⟩

end Sonatina.Discover
