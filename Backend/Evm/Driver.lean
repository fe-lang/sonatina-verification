import Backend.Evm.Lower.Footprint
import Backend.Evm.Typed
import Sonatina.Backend.Compiler
import Backend.Evm.Lower.Program

/-! # Assembling and measuring typed EVM programs -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Driver

universe u v w z

/-- Check EIP-170 on deployed runtime bytes, independently of initcode size. -/
def admitRuntime (code : List Opcode) : Checked (List Opcode) :=
  if runtimeFits code then .ok code else .error ⟨[], .runtimeSize⟩

theorem admitRuntime_iff {code out : List Opcode} :
    admitRuntime code = .ok out ↔ (encode code).length ≤ runtimeLimit ∧ code = out := by
  rw [admitRuntime]
  split
  · rename_i fits
    exact ⟨fun h => ⟨(runtimeFits_iff code).mp fits,by cases h; rfl⟩,fun h => congrArg Except.ok h.2⟩
  · rename_i large
    exact ⟨(fun h => nomatch h),fun h => (large ((runtimeFits_iff code).mpr h.1)).elim⟩

structure Target (S : Type u) (G : Type v) where
  Lowered : S → Type w
  lower : (d : S) → Checked (Lowered d)
  fragment : {d : S} → Lowered d → Fragment 0 none ⟨[], []⟩
  gas : {d : S} → Lowered d → G
  /-- An optional exclusive byte ceiling on writes throughout execution. -/
  memoryEnd : G → Option Nat := fun _ => none

structure Metrics (G : Type v) where
  bytes : Nat
  peak : Nat
  gas : G

variable {S : Type u} {G : Type v} {O : Type z} {T : Target.{u,v,w} S G}

/-- Check the final stream once, including the loader and terminal code. -/
def assembleWithin (endByte : Option Nat) (f : Fragment 0 none ⟨[], []⟩) :
    Checked (List Opcode) :=
  match endByte with
  | none => assembleExcept f
  | some limit =>
    match assembleExcept f with
    | .error e => .error e
    | .ok code => if Lower.writesBelow limit code then .ok code
      else .error ⟨[], .footprintExceeded⟩

theorem assembleWithin_spec {endByte : Option Nat} {f : Fragment 0 none ⟨[], []⟩}
    {code} (ok : assembleWithin endByte f = .ok code) :
    assemble f = some code ∧
    ∀ limit, endByte = some limit → Lower.writesBelow limit code = true := by
  cases endByte with
  | none => exact ⟨assembleExcept_ok ok,fun _ h => nomatch h⟩
  | some limit =>
    unfold assembleWithin at ok
    cases eq : assembleExcept f with
    | error => rw [eq] at ok; cases ok
    | ok xs =>
      rw [eq] at ok
      change (if Lower.writesBelow limit xs then Except.ok xs
        else Except.error (⟨[], .footprintExceeded⟩ : Diagnostic)) = .ok code at ok
      split at ok
      · cases ok
        exact ⟨assembleExcept_ok eq,fun _ h => by cases h; assumption⟩
      · cases ok

def Target.asTarget (T : Target S G) : Sonatina.Driver.Target S (List Opcode) (Metrics G) where
  Err := Diagnostic
  Lowered := T.Lowered
  lower := T.lower
  finish p := assembleWithin (T.memoryEnd (T.gas p)) (T.fragment p)
  measure p _ := ⟨(T.fragment p).byteSize, (T.fragment p).maxStack, T.gas p⟩

abbrev Artifact (T : Target S G) := Sonatina.Driver.Artifact T.asTarget
abbrev Eligible (tests : Contextual.Tests S O) (base : Artifact T) :=
  Sonatina.Driver.Eligible tests base

abbrev Target.emit (T : Target S G) : S → Checked (List Opcode) := T.asTarget.emit
abbrev Target.prepare (T : Target S G) (d : S) :
    Checked {a : Artifact T // a.source = d} := T.asTarget.prepare d
abbrev Target.admit (T : Target S G) (tests : Contextual.Tests S O)
    {base : Artifact T} {d : S} (h : base.source = d) (c : Candidate tests d) :
    Checked (Eligible tests base) := T.asTarget.admit (F := Except T.asTarget.Err) tests h c

end Sonatina.Typed.Driver

namespace Sonatina.Driver.Artifact

open Sonatina.Typed
universe u v w

variable {S : Type u} {G : Type v} {T : Typed.Driver.Target.{u,v,w} S G}

def bytes (a : Artifact T.asTarget) : Nat := a.metrics.bytes
def peak (a : Artifact T.asTarget) : Nat := a.metrics.peak
def gas (a : Artifact T.asTarget) : G := a.metrics.gas

theorem assembled (a : Artifact T.asTarget) :
    ∃ p, T.lower a.source = .ok p ∧ assemble (T.fragment p) = some a.code ∧
      (T.fragment p).byteSize = a.bytes ∧ (T.fragment p).maxStack = a.peak ∧ T.gas p = a.gas := by
  obtain ⟨p,h,e,m⟩ := a.valid
  exact ⟨p,h,(Typed.Driver.assembleWithin_spec e).1,congrArg Typed.Driver.Metrics.bytes m,congrArg Typed.Driver.Metrics.peak m,congrArg Typed.Driver.Metrics.gas m⟩

/-- The artifact protects every byte beyond its declared allocation at
every reachable program point, even before an abort. -/
theorem memoryFrame (a : Artifact T.asTarget) {limit : Nat}
    (budget : T.memoryEnd a.gas = some limit) {cd w g m}
    (path : Machine.Reaches cd a.code ⟨0,[],w⟩ g m) (i : Nat) (hi : limit ≤ i) :
    m.world.memory i = w.memory i := by
  obtain ⟨p,_,e,measured⟩ := a.valid
  have limitOk := (Typed.Driver.assembleWithin_spec e).2 limit
    ((congrArg T.memoryEnd (congrArg Typed.Driver.Metrics.gas measured)).trans budget)
  exact Lower.writesBelow_sound limitOk path i hi

theorem encodedBytes (a : Artifact T.asTarget) : (encode a.code).length = a.bytes := by
  obtain ⟨p, _, e, size, _⟩ := a.assembled
  exact (assemble_length (f := T.fragment p) e).trans size

end Sonatina.Driver.Artifact

namespace Sonatina.Typed.Driver
open Sequent Lower
universe u p e r err q
variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {Γ : Ctx L.Base} {A : Ty L.Base}
    (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ) (encode : Val V A → Bytes)
    (lower : (d : Command L [A] Γ) → Checked (StateProgram.{u,p,e,r,err,q} rt ops input d encode))

/-- Assemble the given lowering and retain its exact byte count, peak
stack height and optional gas bound. -/
def stateTarget : Target (Command L [A] Γ) (Option Nat) where
  Lowered d := StateProgram.{u,p,e,r,err,q} rt ops input d encode
  lower := lower
  fragment p := p.fragment
  gas p := p.gas

/-- Selection keeps the actual assembly and its cached gas bound together. -/
def compiler :
    Backend.Compiler.{u,p,e,0,r,err,q} evmMachine rt ops input.read encode (Metrics (Option Nat)) where
  target := (stateTarget rt ops input encode lower).asTarget
  bound := Metrics.gas
  certify a := by
    obtain ⟨p,_,asm,_,_,gas⟩ := a.assembled
    exact ⟨⟨p.toProgram asm,rfl,gas⟩⟩

end Sonatina.Typed.Driver
