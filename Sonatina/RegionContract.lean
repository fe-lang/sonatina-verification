import Prelude
import Sonatina.RegionRun
import Sonatina.DiagramContract

/-!
# The run contract of Layer 1 regions and verified lowering to Layer 2

`Region.runSpec` is the parametric `DepPoly.{0, 0, 0, 0}` run contract of a Layer 1 RVSDG
region, mirroring `WiringDiagram.runSpec`:

- Parameterized by concrete values with an encoding `(CVal, enc : Tagged Val → CVal)`, concrete
  states with a relation `(CSt, Rel : State Part → CSt → Type)`, and a per-call condition
  `Q : Region.RunCall S Val Part CSt → Type`.
- `Region.lowerRegionVerified` packages `Region.lowerRegion` together with `Region.lowerRegionRun`
  as a zero-axiom `VerifiedImpl` from `Region.runSpec` to `WiringDiagram.runSpec`, composing
  directly with Layer 2 → Layer 2 (`WiringDiagram.shareVerified`) and Layer 2 → Layer 3
  (`EvmLower.lowerVerified` / `EvmLower.evmLowerVerified`) via `VerifiedImpl.trans`.

Every declaration in this module is axiom-free.
-/

set_option autoImplicit false

namespace Sonatina.Region

open Prelude Prelude.Container
open scoped Prelude

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  {CVal CSt : Type}

/-- A call to run a Layer 1 region on input values, an abstract state, and a related concrete
state. -/
structure RunCall (S : Signature Ty Eff) (Val : Ty → Type) (Part : Eff → Type)
    (CSt : Type) : Type where
  region : Region S
  args : List (Tagged Val)
  state : State Part
  concrete : CSt

/-- The container interface of Layer 1 region execution. -/
abbrev RunInterface (S : Signature Ty Eff) (Val : Ty → Type)
    (Part : Eff → Type) (CVal CSt : Type) : Container.{0, 0} where
  Shape := RunCall S Val Part CSt
  Pos _ := Halt ⊕ (List CVal × CSt)

/-- A concrete response matches an abstract Layer 1 `RunEnd` under encoding `enc` and state
relation `Rel`. -/
def Matches (enc : Tagged Val → CVal) (Rel : State Part → CSt → Type) :
    RunEnd Val Part → Halt ⊕ (List CVal × CSt) → Type
  | .inl halt, b => b ≡ .inl halt
  | .inr out, b => (h' : CSt) × (b ≡ .inr (out.1.map enc, h')) × Rel out.2 h'

variable [DecidableEq Eff]

/-- Precondition of `runSpec`: an abstract Layer 1 run witness, initial state relation, and
call condition `Q`. -/
structure RunPre (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) (Rel : State Part → CSt → Type)
    (Q : RunCall S Val Part CSt → Type) (a : RunCall S Val Part CSt) : Type where
  final : RunEnd Val Part
  run : RunT sem asBool pick a.region a.args a.state final
  related : Rel a.state a.concrete
  condition : Q a

/-- Parametric run specification of Layer 1 regions. -/
def runSpec (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) (enc : Tagged Val → CVal)
    (Rel : State Part → CSt → Type) (Q : RunCall S Val Part CSt → Type) :
    DepPoly.{0, 0, 0, 0} (RunInterface S Val Part CVal CSt) where
  Pre a := RunPre sem asBool pick Rel Q a
  Post _ pre b := Matches enc Rel pre.final b

/-- Strip the exit index from a Layer 2 wiring-diagram response. -/
def decodeDiagramResponse : Halt ⊕ (Nat × List CVal × CSt) → Halt ⊕ (List CVal × CSt)
  | .inl h => .inl h
  | .inr (_, vals, h') => .inr (vals, h')

/-- Lift a Layer 2 `WiringDiagram.Matches` witness to `Region.Matches`. -/
def matchesOfDiagram {enc : Tagged Val → CVal} {Rel : State Part → CSt → Type} :
    (e : RunEnd Val Part) → (y : Halt ⊕ (Nat × List CVal × CSt)) →
      WiringDiagram.Matches enc Rel (RunEnd.toDiagram e) y →
      Matches enc Rel e (decodeDiagramResponse y)
  | .inl _, _, p => Identity.cong decodeDiagramResponse p
  | .inr _, _, ⟨h', p, rel⟩ => ⟨h', Identity.cong decodeDiagramResponse p, rel⟩

/-- Call the lowered Layer 2 diagram when lowering succeeds, or fault when it fails. -/
def callLoweredDiagram (a : RunCall S Val Part CSt) :
    Option (WiringDiagram S) →
      Free (WiringDiagram.RunInterface S Val Part CVal CSt) (Halt ⊕ (List CVal × CSt))
  | none => .pure (.inl .fault)
  | some w =>
      .request ⟨w, 0, a.args, a.state, a.concrete⟩ (fun y => .pure (decodeDiagramResponse y))

/-- Layer 1 → Layer 2 lowering as a container implementation. -/
def lowerRegionImpl (cfg : LowerCfg S) (fuel : Nat) :
    Impl (RunInterface S Val Part CVal CSt) (WiringDiagram.RunInterface S Val Part CVal CSt) :=
  fun a => callLoweredDiagram a (lowerRegion cfg fuel [] a.region)

/-- Call condition for `lowerRegionVerified`: lowering succeeds, argument arity matches, and
the lowered Layer 2 call satisfies `Q`. -/
structure LowerCond (cfg : LowerCfg S) (fuel : Nat)
    (Q : WiringDiagram.RunCall S Val Part CSt → Type)
    (a : RunCall S Val Part CSt) : Type where
  diagram : WiringDiagram S
  lowers : lowerRegion cfg fuel [] a.region ≡ some diagram
  argLen : a.args.length ≡ a.region.inVals.length
  diagramCond : Q ⟨diagram, 0, a.args, a.state, a.concrete⟩

/-- Verified Layer 1 → Layer 2 lowering pass, parametric in `(CVal, enc, CSt, Rel, Q)`. -/
def lowerRegionVerified {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → CVal} {Rel : State Part → CSt → Type}
    {Q : WiringDiagram.RunCall S Val Part CSt → Type}
    (cfg : LowerCfg S) (fuel : Nat) (harity : sem.OutArity) :
    VerifiedImpl
      (runSpec sem asBool cfg.pick enc Rel (LowerCond cfg fuel Q))
      (WiringDiagram.runSpec sem asBool enc Rel Q) :=
  ⟨lowerRegionImpl cfg fuel, fun a pre =>
    let q := pre.condition
    let dRun := lowerRegionRun harity q.lowers q.argLen pre.run
    Identity.transport
      (fun ow => FreeDep (WiringDiagram.runSpec sem asBool enc Rel Q)
        (Matches enc Rel pre.final) (callLoweredDiagram a ow))
      q.lowers.symm
      (FreeDep.request (r := WiringDiagram.runSpec sem asBool enc Rel Q)
        (shape := ⟨q.diagram, 0, a.args, a.state, a.concrete⟩)
        (next := fun y => Free.pure (decodeDiagramResponse y))
        ⟨dRun.1, dRun.2.1, RunEnd.toDiagram pre.final, dRun.2.2, pre.related, q.diagramCond⟩
        (fun y post => .pure (matchesOfDiagram pre.final y post)))⟩

/-- Composed Layer 1 → Layer 2 lowering followed by Layer 2 sharing (`VerifiedImpl.trans`). -/
def lowerThenShare [DecidableEq Ty] [DecidableEq S.Op]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → CVal} {Rel : State Part → CSt → Type}
    {Q : WiringDiagram.RunCall S Val Part CSt → Type}
    (cfg : LowerCfg S) (lowerFuel shareFuel : Nat) (harity : sem.OutArity) :
    VerifiedImpl
      (runSpec sem asBool cfg.pick enc Rel
        (LowerCond cfg lowerFuel (fun a => Q (a.mapDiagram (WiringDiagram.share shareFuel)))))
      (WiringDiagram.runSpec sem asBool enc Rel Q) :=
  (lowerRegionVerified cfg lowerFuel harity).trans (WiringDiagram.shareVerified shareFuel)

end Sonatina.Region
