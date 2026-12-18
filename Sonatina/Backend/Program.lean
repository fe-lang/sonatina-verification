import Sonatina.Backend.Machine

/-! # Verified target execution and resource frames -/

set_option autoImplicit false
universe s p e v r err q b

namespace Sonatina.Backend
open Prelude Binding Sequent Relational

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {A : Ty L.Base} {Γ : Ctx L.Base}
  {R : Type r} {E : Type err}

/-- The soundness obligations apply to the emitted code itself. A finite
source path needs a verification derivation to justify its requests.
Only stops interpreted by the runtime give a target abort. -/
structure ProgramIn {X : Ctx L.Base} (M : TargetMachine) (rt : Runtime M L V R E) (ops : PureOp L V)
    (read : M.Env → Env V Γ) (encode : Val V A → M.Ret) (ι : Thin X [A]) (d : Command L Γ X) where
  code : M.Code
  bound : Option Nat
  sound : ∀ cd {sent z sent' w}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (read cd) sent (.inr (z,sent')) →
    rt.Refines sent cd w →
    ∃ g w', Within bound g ∧ M.EndsIn cd code (rt.Allowed sent) w g
      (M.returned (encode (ExitVal.get z)) w') ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w'
  abort : ∀ cd {sent e data w}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (read cd) sent (.inl e) →
    rt.Reverts e data → rt.Refines sent cd w →
    ∃ g, Within bound g ∧ M.EndsIn cd code (rt.Allowed sent) w g (M.aborted data)

abbrev Program (M : TargetMachine) (rt : Runtime M L V R E) (ops : PureOp L V)
    (read : M.Env → Env V Γ) (encode : Val V A → M.Ret) (d : Command L Γ [A]) :=
  ProgramIn.{s,p,e,v,r,err,q} M rt ops read encode (.id _) d

variable {M : TargetMachine} {rt : Runtime M L V R E} {ops : PureOp L V}
    {read : M.Env → Env V Γ} {d : Command L Γ [A]} {encode : Val V A → M.Ret}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool}

theorem Program.soundFree (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d)
    (cd : M.Env) {sent z sent' w}
    (verify : Command.Verify ops rt.spec tot Q d (read cd) sent) (ha : d.isAcyclic)
    (run : rt.machine.run (d.evalFree V ops ha (read cd)) sent = .inr (z, sent'))
    (ref : rt.Refines sent cd w) :
    ∃ g w', Within p.bound g ∧ M.EndsIn cd p.code (rt.Allowed sent) w g
      (M.returned (encode (ExitVal.get z)) w') ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w' := by
  obtain ⟨path⟩ := (d.evalFree_rel rt.machine ops ha (read cd) sent _).mpr run
  exact p.sound cd verify path ref

section
variable {X : Ctx L.Base} {ι : Thin X [A]} {d : Command L Γ X}

theorem ProgramIn.framed [PRSA R] {Bad : E → Type b}
    (p : ProgramIn.{s,p,e,v,r,err,q} M rt ops read encode ι d) (law : Framing rt Bad)
    (cd : M.Env) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w) {z}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (read cd) sent)
    (run : d.evalIn (ElgotModel.rel rt.machine ops) ι (read cd) sent (.inr (z,sent'))) :
    ∃ g w' whole', Within p.bound g ∧ M.EndsIn cd p.code (rt.Allowed sent) w g
      (M.returned (encode (ExitVal.get z)) w') ∧ rt.Refines sent' cd w' ∧
      rt.Refines whole' cd w' ∧ M.Preserved (rt.Allowed sent) w w' ∧
      Nonempty (d.evalIn (ElgotModel.rel rt.machine ops) ι (read cd) whole (.inr (z,whole'))) ∧
      Nonempty (PRSA.Sep sent' frame whole') := by
  obtain ⟨g,dst,le,ends,ref',ch⟩ := p.sound cd verify run (law.restrict σ ref)
  obtain ⟨t,sep,path⟩ := d.localEvalIn law.locality ops ι (read cd) σ run
  exact ⟨g,dst,t,le,ends,ref',law.rejoin σ sep ref ref' ch,
    M.endsIn_frame (w' := dst) ends,⟨path⟩,⟨sep⟩⟩

theorem ProgramIn.framedAbort [PRSA R] {Bad : E → Type b}
    (p : ProgramIn.{s,p,e,v,r,err,q} M rt ops read encode ι d) (law : Framing rt Bad)
    (cd : M.Env) {sent frame whole : R} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w) {e data}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (read cd) sent)
    (run : d.evalIn (ElgotModel.rel rt.machine ops) ι (read cd) sent (.inl e))
    (clean : rt.Reverts e data) :
    ∃ g, Within p.bound g ∧ M.EndsIn cd p.code (rt.Allowed sent) w g (M.aborted data) ∧
      Nonempty (d.evalIn (ElgotModel.rel rt.machine ops) ι (read cd) whole (.inl e)) := by
  obtain ⟨g,le,ends⟩ := p.abort cd verify run clean (law.restrict σ ref)
  exact ⟨g,le,ends,⟨d.localEvalIn law.locality ops ι (read cd) σ run (law.revertsSafe e data clean)⟩⟩


end

theorem Program.framed [PRSA R] {Bad : E → Type b}
    (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d) (law : Framing rt Bad)
    (cd : M.Env) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w) {z}
    (verify : Command.Verify ops rt.spec tot Q d (read cd) sent)
    (run : d.eval (ElgotModel.rel rt.machine ops) (read cd) sent (.inr (z,sent'))) :
    ∃ g w' whole', Within p.bound g ∧ M.EndsIn cd p.code (rt.Allowed sent) w g
      (M.returned (encode (ExitVal.get z)) w') ∧ rt.Refines sent' cd w' ∧
      rt.Refines whole' cd w' ∧ M.Preserved (rt.Allowed sent) w w' ∧
      Nonempty (d.eval (ElgotModel.rel rt.machine ops) (read cd) whole (.inr (z,whole'))) ∧
      Nonempty (PRSA.Sep sent' frame whole') :=
  ProgramIn.framed p law cd σ w ref verify run

theorem Program.framedAbort [PRSA R] {Bad : E → Type b}
    (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d) (law : Framing rt Bad)
    (cd : M.Env) {sent frame whole : R} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w) {e data}
    (verify : Command.Verify ops rt.spec tot Q d (read cd) sent)
    (run : d.eval (ElgotModel.rel rt.machine ops) (read cd) sent (.inl e))
    (clean : rt.Reverts e data) :
    ∃ g, Within p.bound g ∧ M.EndsIn cd p.code (rt.Allowed sent) w g (M.aborted data) ∧
      Nonempty (d.eval (ElgotModel.rel rt.machine ops) (read cd) whole (.inl e)) :=
  ProgramIn.framedAbort p law cd σ w ref verify run clean

/-- Oracle refinement uses the exact stream certified by this program. -/
theorem Program.toOracle (p : Program M rt ops read encode d)
    (B : TargetBridge M) {cd P w i state g out}
    (side : B.SideCond cd p.code P w i state) (ends : M.EndsIn cd p.code P w g out) :
    B.Matches i state g out (B.oracle i state) :=
  B.refine side ends

/-- Executable source evidence paired with an erased assertion about the
target. The receipt and assertion refer to exactly the same outcome. -/
structure Result (pathAt : Out R E (ExitVal V [A]) → Type _)
    (Q : Out R E (ExitVal V [A]) → Type q)
    (observed : Out R E (ExitVal V [A]) → Prop) where
  out : Out R E (ExitVal V [A])
  path : pathAt out
  receipt : Q out
  execution : observed out

/-- Only verified clean stops have a specified target interpretation. -/
def Clean (rt : Runtime M L V R E) {X : Type v} (Q : Out R E X → Type q) : Prop :=
  ∀ e, Q (.inl e) → ∃ data, rt.Reverts e data

def Observed (rt : Runtime M L V R E) (encode : Val V A → M.Ret) (cd : M.Env)
    (sent : R) (w : M.World) (ends : Nat → M.Outcome → Prop) (bound : Option Nat) :
    Out R E (ExitVal V [A]) → Prop
  | .inl e => ∃ data, rt.Reverts e data ∧
      ∃ g, Within bound g ∧ ends g (M.aborted data)
  | .inr (z,sent') =>
    ∃ g w', Within bound g ∧ ends g
      (M.returned (encode (ExitVal.get z)) w') ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w'

abbrev Execution (rt : Runtime M L V R E) (encode : Val V A → M.Ret) (cd : M.Env)
    (sent : R) (w : M.World) (code : M.Code) (bound : Option Nat) :=
  Observed rt encode cd sent w (M.EndsIn cd code (rt.Allowed sent) w) bound

/-- Keep the witness of the target charge and outcome when interpreting a
successful execution in another semantics. -/
theorem Observed.map {cd sent w bound out} {ends more : Nat → M.Outcome → Prop}
    (h : Observed rt encode cd sent w ends bound out)
    (f : ∀ {g y}, ends g y → more g y) :
    Observed rt encode cd sent w more bound out := by
  rcases out with e | ⟨z,t⟩
  · obtain ⟨a,clean,cost,ok,hit⟩ := h
    exact ⟨a,clean,cost,ok,f hit⟩
  · obtain ⟨cost,dst,ok,hit,ref,ch⟩ := h
    exact ⟨cost,dst,ok,f hit,ref,ch⟩

def FramedExecution [PRSA R] (rt : Runtime M L V R E) (ops : PureOp L V)
    (read : M.Env → Env V Γ) (encode : Val V A → M.Ret) (d : Command L Γ [A])
    (cd : M.Env) (sent frame whole : R) (w : M.World) (code : M.Code) (bound : Option Nat) :
    Out R E (ExitVal V [A]) → Prop
  | .inl e => ∃ data, rt.Reverts e data ∧
      ∃ g, Within bound g ∧ M.EndsIn cd code (rt.Allowed sent) w g (M.aborted data) ∧
        Nonempty (d.eval (ElgotModel.rel rt.machine ops) (read cd) whole (.inl e))
  | .inr (z,sent') =>
    ∃ g w' whole', Within bound g ∧ M.EndsIn cd code (rt.Allowed sent) w g
      (M.returned (encode (ExitVal.get z)) w') ∧ rt.Refines sent' cd w' ∧
      rt.Refines whole' cd w' ∧ M.Preserved (rt.Allowed sent) w w' ∧
      Nonempty (d.eval (ElgotModel.rel rt.machine ops) (read cd) whole (.inr (z,whole'))) ∧
      Nonempty (PRSA.Sep sent' frame whole')

variable {Q' : Out R E (ExitVal V [A]) → Type q}

/-- The postcondition giving permission to execute can differ from the
source receipt used to establish that a stop is clean. -/
theorem Program.execute (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d)
    (cd : M.Env) {sent w} (ref : rt.Refines sent cd w)
    (verify : Command.Verify ops rt.spec tot Q' d (read cd) sent)
    {out} (path : d.eval (ElgotModel.rel rt.machine ops) (read cd) sent out)
    (clean : Clean rt Q) (receipt : Q out) :
    Execution rt encode cd sent w p.code p.bound out := by
  rcases out with e | ⟨z,t⟩
  · obtain ⟨data,h⟩ := clean e receipt
    exact ⟨data,h,p.abort cd verify path h ref⟩
  · exact p.sound cd verify path ref

theorem Program.executeFramed [PRSA R] {Bad : E → Type b}
    (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d) (law : Framing rt Bad)
    (cd : M.Env) {sent frame whole} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w)
    (verify : Command.Verify ops rt.spec tot Q' d (read cd) sent)
    {out} (path : d.eval (ElgotModel.rel rt.machine ops) (read cd) sent out)
    (clean : Clean rt Q) (receipt : Q out) :
    FramedExecution rt ops read encode d cd sent frame whole w p.code p.bound out := by
  rcases out with e | ⟨z,t⟩
  · obtain ⟨data,h⟩ := clean e receipt
    exact ⟨data,h,p.framedAbort law cd σ w ref verify path h⟩
  · exact p.framed law cd σ w ref verify path

def Program.ofTotal (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d)
    (cd : M.Env) {sent w} (ref : rt.Refines sent cd w)
    (verify : Command.Verify ops rt.spec true Q d (read cd) sent)
    (clean : Clean rt Q) :
    Result (d.eval (ElgotModel.rel rt.machine ops) (read cd) sent) Q
      (Execution rt encode cd sent w p.code p.bound) :=
  let run := verify.total rt.ev
  ⟨run.1,run.2.1,run.2.2,p.execute cd ref verify run.2.1 clean run.2.2⟩

def Program.framedTotal [PRSA R] {Bad : E → Type b}
    (p : Program.{s,p,e,v,r,err,q} M rt ops read encode d) (law : Framing rt Bad)
    (cd : M.Env) {sent frame whole} (σ : PRSA.Sep sent frame whole)
    (w : M.World) (ref : rt.Refines whole cd w)
    (verify : Command.Verify ops rt.spec true Q d (read cd) sent)
    (clean : Clean rt Q) :
    Result (d.eval (ElgotModel.rel rt.machine ops) (read cd) sent) Q
      (FramedExecution rt ops read encode d cd sent frame whole w p.code p.bound) :=
  let run := verify.total rt.ev
  ⟨run.1,run.2.1,run.2.2,p.executeFramed law cd σ w ref verify run.2.1 clean run.2.2⟩

end Sonatina.Backend
