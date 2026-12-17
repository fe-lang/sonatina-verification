import Backend.Evm.Typed
import Sonatina.Core.Choice

/-! # Ranking certified code after lowering and assembly

The compiler supplies a dependent lowering certificate. Once assembly succeeds,
the executable candidate retains the source, opcodes and cost summaries. The
fragment and its proofs are needed only to justify those observations.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Driver

universe u v w z

structure Target (S : Type u) (G : Type v) where
  Lowered : S → Type w
  lower : (d : S) → Option (Lowered d)
  fragment : {d : S} → Lowered d → Fragment 0 none ⟨[], []⟩
  gas : {d : S} → Lowered d → G

variable {S : Type u} {G : Type v} {O : Type z} {T : Target.{u,v,w} S G}

def Target.emit (T : Target S G) (d : S) : Option (List Opcode) :=
  (T.lower d).bind fun p => assemble (T.fragment p)

structure Artifact (T : Target S G) where
  source : S
  code : List Opcode
  bytes : Nat
  peak : Nat
  gas : G
  valid : ∃ p, T.lower source = some p ∧ assemble (T.fragment p) = some code ∧
    (T.fragment p).byteSize = bytes ∧ (T.fragment p).maxStack = peak ∧ T.gas p = gas

/-- Both checks happen before costing. Each candidate is lowered and assembled once. -/
def Target.prepare (T : Target S G) (d : S) : Option {a : Artifact T // a.source = d} :=
  match h : T.lower d with
  | none => none
  | some p =>
    let f := T.fragment p
    match e : assemble f with
    | none => none
    | some code =>
      some ⟨⟨d, code, f.byteSize, f.maxStack, T.gas p, ⟨p,h,e,rfl,rfl,rfl⟩⟩,rfl⟩

theorem Artifact.ready (a : Artifact T) : T.emit a.source = some a.code := by
  obtain ⟨p, h, e, _⟩ := a.valid
  unfold Target.emit
  rw [h]
  exact e

theorem Artifact.encodedBytes (a : Artifact T) : (encode a.code).length = a.bytes := by
  obtain ⟨p, _, e, size, _⟩ := a.valid
  exact (assemble_length (f := T.fragment p) e).trans size

abbrev Eligible (tests : Contextual.Tests S O) (base : Artifact T) :=
  Candidate (tests.pull Artifact.source) base

/-- The given source equivalence must start at the actual baseline artifact. -/
def Target.admit (T : Target S G) (tests : Contextual.Tests S O)
    {base : Artifact T} {d : S} (h : base.source = d) (c : Candidate tests d) :
    Option (Eligible tests base) := do
  let a ← T.prepare c.term
  return ⟨a.val, fun t =>
    (congrArg (tests.observe t) h).trans ((c.correct t).trans
      (congrArg (tests.observe t) a.property.symm))⟩

theorem failedUnselectable {tests : Contextual.Tests S O} {base : Artifact T}
    (pool : List (Eligible tests base)) (cost : Artifact T → Nat)
    (d : S) (h : T.emit d = none) :
    (Candidate.choose cost pool).winner.term.source ≠ d := by
  intro bad
  have ok := (Candidate.choose cost pool).winner.term.ready
  rw [bad, h] at ok
  cases ok

end Sonatina.Typed.Driver
