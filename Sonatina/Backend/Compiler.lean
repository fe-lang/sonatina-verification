import Sonatina.Backend.Program
import Sonatina.Driver

/-! # Executing the artifact selected by a target

The compiler certifies the exact emitted code and the cost cap in its
metrics. Agreement transfers the finite outcome, including the resource
post-state. The winning term must itself be authorized at the entry state.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p e v r err q b g lower fail

namespace Sonatina.Backend
open Prelude Sequent Relational

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {A : Ty L.Base} {Γ : Ctx L.Base}
  {R : Type r} {E : Type err}

structure Compiler (M : TargetMachine) (rt : Runtime M L V R E) (ops : PureOp L V)
    (read : M.Env → Env V Γ) (encode : Val V A → M.Ret) (Metrics : Type g) where
  target : Driver.Target.{_,_,_,lower,fail} (Command L [A] Γ) M.Code Metrics
  bound : Metrics → Option Nat
  certify : ∀ a : Driver.Artifact target,
    Nonempty {p : Program.{s,p,e,v,r,err,q} M rt ops read encode a.source //
      p.code = a.code ∧ p.bound = bound a.metrics}

variable {M : TargetMachine} {rt : Runtime M L V R E} {ops : PureOp L V}
  {read : M.Env → Env V Γ} {encode : Val V A → M.Ret} {Metrics : Type g}

namespace Compiler

variable (C : Compiler.{s,p,e,v,r,err,q,g} M rt ops read encode Metrics)
  {base : Driver.Artifact C.target}

abbrev Eligible (base : Driver.Artifact C.target) :=
  Driver.Eligible (.ofModel (LawfulElgotModel.rel rt.machine ops)) base

variable {Q Q' : Out R E (ExitVal V [A]) → Type q} {tot : Bool}

/-- The source derivation supplies computational evidence. Only the proof
of target execution inspects the candidate path and the erased certificate. -/
def runCandidate (winner : C.Eligible base)
    (cd : M.Env) {sent w} (ref : rt.Refines sent cd w)
    (source : Command.Verify ops rt.spec true Q base.source (read cd) sent)
    (clean : Clean rt Q)
    (permission : Command.Verify ops rt.spec tot Q' winner.term.source (read cd) sent) :
    Result (base.source.eval (ElgotModel.rel rt.machine ops) (read cd) sent) Q
      (Execution rt encode cd sent w winner.term.code (C.bound winner.term.metrics)) :=
  let run := source.total rt.ev
  ⟨run.1,run.2.1,run.2.2,by
    obtain ⟨p,h,k⟩ := C.certify winner.term
    obtain ⟨path⟩ := (winner.correct (read cd) sent run.1).mp ⟨run.2.1⟩
    rw [← h,← k]
    exact p.execute cd ref permission path clean run.2.2⟩

def runSelected (pool : List (C.Eligible base)) (cost : Driver.Artifact C.target → Nat)
    (cd : M.Env) {sent w} (ref : rt.Refines sent cd w)
    (source : Command.Verify ops rt.spec true Q base.source (read cd) sent)
    (clean : Clean rt Q)
    (permission : Command.Verify ops rt.spec tot Q'
      (Candidate.choose cost pool).winner.term.source (read cd) sent) :=
  C.runCandidate (Candidate.choose cost pool).winner cd ref source clean permission

def runSelectedFramed [PRSA R] {Bad : E → Type b} (law : Framing rt Bad)
    (pool : List (C.Eligible base)) (cost : Driver.Artifact C.target → Nat)
    (cd : M.Env) {sent frame whole} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w)
    (source : Command.Verify ops rt.spec true Q base.source (read cd) sent)
    (clean : Clean rt Q)
    (permission : Command.Verify ops rt.spec tot Q'
      (Candidate.choose cost pool).winner.term.source (read cd) sent) :
    let a := (Candidate.choose cost pool).winner.term
    Result (base.source.eval (ElgotModel.rel rt.machine ops) (read cd) sent) Q
      (FramedExecution rt ops read encode a.source cd sent frame whole w a.code (C.bound a.metrics)) :=
  let run := source.total rt.ev
  ⟨run.1,run.2.1,run.2.2,by
    let winner := (Candidate.choose cost pool).winner
    obtain ⟨p,h,k⟩ := C.certify winner.term
    obtain ⟨path⟩ := (winner.correct (read cd) sent run.1).mp ⟨run.2.1⟩
    rw [← h,← k]
    exact p.executeFramed law cd σ w ref permission path clean run.2.2⟩

/-- The side condition, execution and oracle observation all refer to the
selected artifact. The same cost witness occurs in both relations. -/
def runSelectedOracle (bridge : TargetBridge M)
    (pool : List (C.Eligible base)) (cost : Driver.Artifact C.target → Nat)
    (cd : M.Env) {sent w} (ref : rt.Refines sent cd w)
    (source : Command.Verify ops rt.spec true Q base.source (read cd) sent)
    (clean : Clean rt Q)
    (permission : Command.Verify ops rt.spec tot Q'
      (Candidate.choose cost pool).winner.term.source (read cd) sent)
    {i state} (side : bridge.SideCond cd (Candidate.choose cost pool).winner.term.code
      (rt.Allowed sent) w i state) :
    let a := (Candidate.choose cost pool).winner.term
    Result (base.source.eval (ElgotModel.rel rt.machine ops) (read cd) sent) Q
      (Observed rt encode cd sent w (fun g y =>
        M.EndsIn cd a.code (rt.Allowed sent) w g y ∧
        bridge.Matches i state g y (bridge.oracle i state)) (C.bound a.metrics)) :=
  let res := C.runSelected pool cost cd ref source clean permission
  ⟨res.out,res.path,res.receipt,Observed.map res.execution
    (fun h => ⟨h,bridge.refine side h⟩)⟩

end Compiler

end Sonatina.Backend
