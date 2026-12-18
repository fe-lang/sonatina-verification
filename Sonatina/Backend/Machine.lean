import Sonatina.Dialects.Calls

/-! # Observable target behavior and the source runtime -/

set_option autoImplicit false
namespace Sonatina.Backend
open Prelude Sequent
universe c env world acc ret ab out s p e v r err w z b i p' oe os oo

/-- A target starts at a fixed entry convention. The outcome need only
expose the observable part of the final world. -/
structure TargetMachine where
  Code : Type c
  Env : Type env
  World : Type world
  Access : Type acc
  Ret : Type ret
  Abort : Type ab
  Outcome : Type out
  returned : Ret → World → Outcome
  aborted : Abort → Outcome
  EndsIn : Env → Code → (Access → Prop) → World → Nat → Outcome → Prop
  endsIn_mono : ∀ {cd code} {P Q : Access → Prop} {w g out}, (∀ a, P a → Q a) →
    EndsIn cd code P w g out → EndsIn cd code Q w g out
  Preserved : (Access → Prop) → World → World → Prop
  endsIn_frame : ∀ {cd code P w w' ret g},
    EndsIn cd code P w g (returned ret w') → Preserved P w w'

/-- Finite runs can have a concrete cost even when the compiler gives no cap. -/
def Within : Option Nat → Nat → Prop
  | some b, g => g ≤ b
  | none, _ => True

structure Runtime (M : TargetMachine) (L : Sig.{s,p,e}) (V : L.Base → Type v)
    (R : Type r) (E : Type err) where
  machine : Container.Machine (Eff L.Base L.Eff V) R E
  spec : Container.DepPoly.{_,_,w,z} ((Eff L.Base L.Eff V).runtime R E)
  ev : Container.Evidence spec machine
  Refines : R → M.Env → M.World → Prop
  Change : R → R → M.World → M.World → Prop
  Reverts : E → M.Abort → Prop
  Allowed : R → M.Access → Prop
  allowedMono : ∀ {s t a b}, Change s t a b → ∀ q, Allowed t q → Allowed s q
  refl : ∀ {s st}, Change s s st st
  trans : ∀ {s t u a b c}, Change s t a b → Change t u b c → Change s u a c

variable {M : TargetMachine} {L : Sig.{s,p,e}} {V : L.Base → Type v}
  {R : Type r} {E : Type err} {Id : Type i}
  {sig : Id → Ty L.Base × Ty L.Base} {ops : PureOp L V}

structure Framing (rt : Runtime M L V R E) [PRSA R] (Bad : E → Type b) where
  revertsSafe : ∀ e data, rt.Reverts e data → Bad e → False
  locality : rt.machine.Local Bad
  restrict : ∀ {s f t cd st}, PRSA.Sep s f t → rt.Refines t cd st → rt.Refines s cd st
  rejoin : ∀ {s s' f t t' cd st st'}, PRSA.Sep s f t → PRSA.Sep s' f t' →
    rt.Refines t cd st → rt.Refines s' cd st' → rt.Change s s' st st' → rt.Refines t' cd st'

/-- A dialect injection restricts the admitted requests and their evidence,
leaving the resource and target observations unchanged. -/
def Runtime.restrict {B : Type s} {V : B → Type v} {P : Ty B → Ty B → Type p}
    {P₁ : Ty B → Ty B → Type p'} {F : Ty B → Ty B → Type e}
    {E₁ : Ty B → Ty B → Type i} (rt : Runtime M ⟨B,P,F⟩ V R E)
    (ι : {A C : Ty B} → E₁ A C → F A C) : Runtime M ⟨B,P₁,E₁⟩ V R E where
  machine a := rt.machine (⟨ι a.1.op,a.1.arg⟩,a.2)
  spec := ⟨fun a => rt.spec.Pre (⟨ι a.1.op,a.1.arg⟩,a.2),
           fun a => rt.spec.Post (⟨ι a.1.op,a.1.arg⟩,a.2)⟩
  ev a := rt.ev (⟨ι a.1.op,a.1.arg⟩,a.2)
  Refines := rt.Refines
  Change := rt.Change
  Reverts := rt.Reverts
  Allowed := rt.Allowed
  allowedMono := rt.allowedMono
  refl := rt.refl
  trans := rt.trans

def Runtime.ofCallsWith (P : Ty L.Base → Ty L.Base → Type p') (rt : Runtime M L V R E)
    (T : CallTable (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine) : Runtime M ⟨L.Base,P,CallOp sig⟩ V R E where
  machine := run.machine
  spec := T.spec
  ev := run.evidence rt.ev
  Refines := rt.Refines
  Change := rt.Change
  Reverts := rt.Reverts
  Allowed := rt.Allowed
  allowedMono := rt.allowedMono
  refl := rt.refl
  trans := rt.trans

abbrev Runtime.ofCalls (rt : Runtime M L V R E) (T : CallTable (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine) :
    Runtime M (CallOp.sig sig) V R E :=
  Runtime.ofCallsWith (L := L) (CallOp.sig sig).Pure rt T run

def Framing.ofCalls (rt : Runtime M L V R E) (T : CallTable (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine)
    [PRSA R] {Bad : E → Type b} (law : Framing rt Bad)
    (classify : ∀ e, Bad e ⊕ PLift (Bad e → False)) :
    Framing (rt.ofCalls T run) Bad :=
  ⟨law.revertsSafe, run.localMachine law.locality classify, law.restrict, law.rejoin⟩

/-- Forward observation of one confined execution by an external semantics.
The target determines which side conditions and budget guarantees apply. -/
structure TargetBridge (M : TargetMachine) where
  OracleEnv : Type oe
  OracleState : Type os
  OracleOut : Type oo
  SideCond : M.Env → M.Code → (M.Access → Prop) → M.World → OracleEnv → OracleState → Prop
  Matches : OracleEnv → OracleState → Nat → M.Outcome → OracleOut → Prop
  oracle : OracleEnv → OracleState → OracleOut
  refine : ∀ {cd code P w i s g out}, SideCond cd code P w i s →
    M.EndsIn cd code P w g out → Matches i s g out (oracle i s)

end Sonatina.Backend
