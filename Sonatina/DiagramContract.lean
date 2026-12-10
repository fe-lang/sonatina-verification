import Sonatina.SharingRun
import Prelude

/-!
# The contract of the runs of wiring diagrams

The interface of the runs of diagrams (`RunInterface`) has one call for a run of a diagram from
an outer input case, on arguments, a state of the diagram semantics, and a concrete state. The
response is a stop, or an exit with concrete output values and a concrete state. The interface
is parametric in the concrete values `CVal` and the concrete states `CSt`.

The contract of the interface (`runSpec`) is parametric in an encoding `enc` of the values, a
relation `Rel` of a state and a concrete state, and a condition `Q` on the call. A witness of
its precondition has a run of the diagram from the first configuration of the call to an end,
the relation of the two states of the call, and the condition of the call. Its postcondition is
the agreement of the response with the end of that run (`Matches`): the same stop, or the same
exit with the encoded values and a concrete state that the relation gives for the last state.

A pass on diagrams with a map of the runs that keeps the end is a verified implementation of
the contract by the contract (`passVerified`). Its implementation makes one call, on the
diagram of the pass, and it does not use `enc`, `Rel`, or `Q`. The three passes of
`Sonatina.Sharing` are verified implementations (`shareVerified`, `unpeelVerified`,
`unroll2Verified`), and verified implementations compose (`shareThenUnpeel`).

## References

C. B. Aberlé, "Compositional Program Verification with Polynomial Functors in Dependent Type
Theory", arXiv:2604.01303, 2026, for the contract of an interface as a dependent polynomial and
for the pair of an implementation and its verification. Kondyrev, Spivak, "The compact double
category Int(Poly_★) models control flow and data transformations", 2026, for the wiring
diagrams. Lawrence, "Optimizing compilation with the Value State Dependence Graph", University
of Cambridge technical report UCAM-CL-TR-705, 2007, for the passes.
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

open Prelude Prelude.Container
open scoped Prelude

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  {CVal CSt : Type}

/-- A call for a run of a diagram: the diagram, the outer input case, the arguments, the state
of the diagram semantics, and the concrete state. -/
structure RunCall {Ty Eff : Type} (S : Signature Ty Eff) (Val : Ty → Type) (Part : Eff → Type)
    (CSt : Type) : Type where
  /-- The diagram that runs. -/
  diagram : WiringDiagram S
  /-- The outer input case of the run. -/
  inCase : Nat
  /-- The values at the outer input case. -/
  args : List (Tagged Val)
  /-- The state of the diagram semantics at the start. -/
  state : State Part
  /-- The concrete state at the start. -/
  concrete : CSt

/-- The call with the diagram that `p` gives for the diagram of the call. -/
def RunCall.mapDiagram (p : WiringDiagram S → WiringDiagram S) (a : RunCall S Val Part CSt) :
    RunCall S Val Part CSt :=
  { a with diagram := p a.diagram }

/-- The interface of the runs of diagrams: the response of a call is a stop, or an exit with
the concrete output values and the concrete state. -/
abbrev RunInterface {Ty Eff : Type} (S : Signature Ty Eff) (Val : Ty → Type)
    (Part : Eff → Type) (CVal CSt : Type) : Container.{0, 0} where
  Shape := RunCall S Val Part CSt
  Pos _ := Halt ⊕ (Nat × List CVal × CSt)

/-- A response agrees with the end of a run: it is the stop of the end, or it is the exit of
the end with the encoded values and a concrete state that `Rel` relates to the last state. -/
def Matches (enc : Tagged Val → CVal) (Rel : State Part → CSt → Type) :
    End Val Part → Halt ⊕ (Nat × List CVal × CSt) → Type
  | .inl halt, b => b ≡ .inl halt
  | .inr out, b => (h' : CSt) × (b ≡ .inr (out.1, out.2.1.map enc, h')) × Rel out.2.2 h'

variable [DecidableEq Eff]

/-- A witness of the precondition of a call: a run of the diagram from the first configuration
of the call to an end, the relation of the state and the concrete state, and the condition of
the call. -/
structure RunPre (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (Rel : State Part → CSt → Type) (Q : RunCall S Val Part CSt → Type)
    (a : RunCall S Val Part CSt) : Type where
  /-- The first configuration of the run. -/
  first : Config Val Part
  /-- The first configuration is the one from the outer input case of the call. -/
  start : entryConfig a.diagram a.inCase a.args a.state ≡ some first
  /-- The end of the run. -/
  final : End Val Part
  /-- The run from the first configuration to the end. -/
  run : Run sem asBool a.diagram first final
  /-- The relation of the state and the concrete state of the call. -/
  related : Rel a.state a.concrete
  /-- The condition of the call. -/
  condition : Q a

/-- The contract of the runs of diagrams: a call has a run to an end, related states, and the
condition `Q`, and its response agrees with the end of the run. -/
def runSpec (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (enc : Tagged Val → CVal) (Rel : State Part → CSt → Type)
    (Q : (RunInterface S Val Part CVal CSt).Shape → Type) :
    DepPoly.{0, 0, 0, 0} (RunInterface S Val Part CVal CSt) where
  Pre a := RunPre sem asBool Rel Q a
  Post _ pre b := Matches enc Rel pre.final b

section Passes

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → CVal} {Rel : State Part → CSt → Type}
  {Q : (RunInterface S Val Part CVal CSt).Shape → Type}

/-- A pass on diagrams with a map of the runs that keeps the end is a verified implementation
of the contract. Its implementation makes one call, on the diagram of the pass, and the
condition of that call is the condition `Q`. -/
def passVerified (p : WiringDiagram S → WiringDiagram S)
    (runMap : (w : WiringDiagram S) → {inCase : Nat} → {inVals : List (Tagged Val)} →
      {s : State Part} → {c : Config Val Part} → {e : End Val Part} →
      entryConfig w inCase inVals s ≡ some c → Run sem asBool w c e →
      (c' : Config Val Part) × (entryConfig (p w) inCase inVals s ≡ some c') ×
        Run sem asBool (p w) c' e) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram p)))
      (runSpec sem asBool enc Rel Q) :=
  ⟨fun a => Free.call (C := RunInterface S Val Part CVal CSt) (a.mapDiagram p), fun a pre =>
    let moved := runMap a.diagram pre.start pre.run
    FreeDep.call (r := runSpec sem asBool enc Rel Q) (a.mapDiagram p)
      ⟨moved.1, moved.2.1, pre.final, moved.2.2, pre.related, pre.condition⟩⟩

variable [DecidableEq Ty] [DecidableEq S.Op]

/-- The tail sharing with at most `fuel` merges, as a verified implementation. -/
def shareVerified (fuel : Nat) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram (share fuel))))
      (runSpec sem asBool enc Rel Q) :=
  passVerified (share fuel) (shareRun fuel)

/-- The first round of the loop `inLoop` outside the loop, as a verified implementation. -/
def unpeelVerified (inLoop : Nat → Bool) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram (unpeel inLoop))))
      (runSpec sem asBool enc Rel Q) :=
  passVerified (unpeel inLoop) (unpeelRun inLoop)

/-- Two rounds of the loop `inLoop` for each back edge, as a verified implementation. -/
def unroll2Verified (inLoop : Nat → Bool) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram (unroll2 inLoop))))
      (runSpec sem asBool enc Rel Q) :=
  passVerified (unroll2 inLoop) (unroll2Run inLoop)

/-- The tail sharing and then the first round of the loop `inLoop` outside the loop, as a
verified implementation. -/
def shareThenUnpeel (fuel : Nat) (inLoop : Nat → Bool) :
    VerifiedImpl
      (runSpec sem asBool enc Rel
        (fun a => Q (a.mapDiagram fun w => unpeel inLoop (share fuel w))))
      (runSpec sem asBool enc Rel Q) :=
  (shareVerified (Q := fun a => Q (a.mapDiagram (unpeel inLoop))) fuel).trans
    (unpeelVerified inLoop)

end Passes

end WiringDiagram

end Sonatina
