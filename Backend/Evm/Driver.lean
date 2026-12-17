import Backend.Evm.Typed
import Sonatina.Driver

/-! # Assembling and measuring typed EVM programs -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Driver

universe u v w z

structure Target (S : Type u) (G : Type v) where
  Lowered : S → Type w
  lower : (d : S) → Option (Lowered d)
  fragment : {d : S} → Lowered d → Fragment 0 none ⟨[], []⟩
  gas : {d : S} → Lowered d → G

structure Metrics (G : Type v) where
  bytes : Nat
  peak : Nat
  gas : G

variable {S : Type u} {G : Type v} {O : Type z} {T : Target.{u,v,w} S G}

def Target.asTarget (T : Target S G) : Sonatina.Driver.Target S (List Opcode) (Metrics G) where
  Lowered := T.Lowered
  lower := T.lower
  finish p := assemble (T.fragment p)
  measure p _ := ⟨(T.fragment p).byteSize, (T.fragment p).maxStack, T.gas p⟩

abbrev Artifact (T : Target S G) := Sonatina.Driver.Artifact T.asTarget
abbrev Eligible (tests : Contextual.Tests S O) (base : Artifact T) :=
  Sonatina.Driver.Eligible tests base

abbrev Target.emit (T : Target S G) := T.asTarget.emit
abbrev Target.prepare (T : Target S G) := T.asTarget.prepare
abbrev Target.admit (T : Target S G) (tests : Contextual.Tests S O)
    {base : Artifact T} {d : S} (h : base.source = d) (c : Candidate tests d) :
    Option (Eligible tests base) := T.asTarget.admit tests h c

end Sonatina.Typed.Driver

namespace Sonatina.Driver.Artifact

open Sonatina.Typed
universe u v w

variable {S : Type u} {G : Type v} {T : Typed.Driver.Target.{u,v,w} S G}

def bytes (a : Artifact T.asTarget) : Nat := a.metrics.bytes
def peak (a : Artifact T.asTarget) : Nat := a.metrics.peak
def gas (a : Artifact T.asTarget) : G := a.metrics.gas

theorem assembled (a : Artifact T.asTarget) :
    ∃ p, T.lower a.source = some p ∧ assemble (T.fragment p) = some a.code ∧
      (T.fragment p).byteSize = a.bytes ∧ (T.fragment p).maxStack = a.peak ∧ T.gas p = a.gas := by
  obtain ⟨p,h,e,m⟩ := a.valid
  exact ⟨p,h,e,congrArg Typed.Driver.Metrics.bytes m,congrArg Typed.Driver.Metrics.peak m,congrArg Typed.Driver.Metrics.gas m⟩

theorem encodedBytes (a : Artifact T.asTarget) : (encode a.code).length = a.bytes := by
  obtain ⟨p, _, e, size, _⟩ := a.assembled
  exact (assemble_length (f := T.fragment p) e).trans size

end Sonatina.Driver.Artifact
