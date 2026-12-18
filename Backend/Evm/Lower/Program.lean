import Backend.Evm.Lower.Simulation
import Sonatina.Backend.Program

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {Γ Δ X : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode}

set_option backward.match.sparseCases false in
/-- External big-endian word ABI. A custom return fragment may give a
different representation of the same sequent payload. -/
def output {S : Type u} : (T : Ty S) → Val V T → Bytes
  | .base _, w => beBytes 32 w
  | .one, _ => []
  | T, x => (enc T x).flatMap (beBytes 32)

/-- Default external ABI independently selected at each terminal exit. -/
def outputs {S : Type u} : {Δ : Ctx S} → ExitVal V Δ → Bytes
  | [] => PEmpty.elim
  | A :: Δ => Sum.elim (output A) (outputs (Δ := Δ))

theorem outputs_single {S : Type u} {A : Ty S} (z : ExitVal V [A]) :
    outputs z = output A z.get := by
  cases z with
  | inl => rfl
  | inr x => exact x.elim

structure StateProgram (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (d : Command L Γ X) (encode : ExitVal V Δ → Bytes := outputs) (ι : Thin X Δ := by exact .id _) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Option Nat
  spillSlots : Nat
  sound : ∀ {code}, assemble fragment = some code → ∀ cd {sent z sent' w}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inr (z,sent')) →
    rt.Refines sent cd w →
    ∃ g w', Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode z) w'.storage w'.logs w'.transient w'.snapshot) ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w'
  abort : ∀ {code}, assemble fragment = some code → ∀ cd {sent e data w}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inl e) →
    rt.Reverts e data → rt.Refines sent cd w →
    ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g (.reverted data)

  /-- A fuel timeout after accounting for first visits to loop headers
  certifies a confined prefix spending the requested gas. -/
  progress : ∀ {code}, assemble fragment = some code → ∀ cd {sent w}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    rt.Refines sent cd w → ∀ {k : Nat},
    d.evalIn (ElgotModel.fuel rt.machine ops) ι (input.read cd) sent (k + loopDepth d) = none →
    Spends cd code (rt.Allowed sent) ⟨0,[],w⟩ k

variable {input : Input Γ} {d : Command L Γ X} {encode : ExitVal V Δ → Bytes}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool}

/-- Divergence supplies prefixes at every finite budget, without a
termination assumption or any reliance on the finiteness of machine states. -/
theorem StateProgram.diverges (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode ι)
    (asm : assemble p.fragment = some code) (cd : CallData) {sent w}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent)
    (ref : rt.Refines sent cd w)
    (div : ∀ i, d.evalIn (ElgotModel.fuel rt.machine ops) ι (input.read cd) sent i = none)
    (k : Nat) :
    ∃ g m, k ≤ g ∧ Machine.ReachesIn cd code (rt.Allowed sent) ⟨0,[],w⟩ g m :=
  p.progress asm cd verify ref (div _)

/-- Successful assembly fixes the emitted code of this verified program. -/
def StateProgram.toProgram (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode ι)
    (asm : assemble p.fragment = some code) :
    Backend.Program.{u,p,e,0,r,err,q} evmMachine rt ops input.read encode d ι where
  code := code
  bound := p.gas
  sound := @p.sound _ asm
  abort := @p.abort _ asm

theorem StateProgram.framed [PRSA R] {Bad : E → Type b}
    (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode ι) (law : Framing rt Bad)
    (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (w : World) (ref : rt.Refines whole cd w) {z}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent)
    (run : d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inr (z,sent'))) :
    ∃ g w' whole', Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode z) w'.storage w'.logs w'.transient w'.snapshot) ∧ rt.Refines sent' cd w' ∧
      rt.Refines whole' cd w' ∧ (Access.NoExternal (rt.Allowed sent) → ∀ j, ¬ rt.Allowed sent (.sstore j) → w'.storage j = w.storage j) ∧
      (¬ rt.Allowed sent .log → w'.logs = w.logs) ∧
      Nonempty (d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) whole (.inr (z,whole'))) ∧
      Nonempty (PRSA.Sep sent' frame whole') := by
  obtain ⟨g,dst,t,le,ends,fresh,joined,kept,path,sep⟩ :=
    (p.toProgram asm).framed law cd σ w ref verify run
  exact ⟨g,dst,t,le,ends,fresh,joined,kept.1,kept.2,path,sep⟩

theorem StateProgram.soundFree (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode ι)
    (asm : assemble p.fragment = some code) (cd : CallData) {sent z sent' w}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent) (ha : d.isAcyclic)
    (run : rt.machine.run (d.evalFreeIn V ops ι ha (input.read cd)) sent = .inr (z, sent'))
    (ref : rt.Refines sent cd w) :
    ∃ g w', Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode z) w'.storage w'.logs w'.transient w'.snapshot) ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w' :=
  (p.toProgram asm).soundFree cd verify ha run ref

theorem StateProgram.framedAbort [PRSA R] {Bad : E → Type b}
    (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode ι) (law : Framing rt Bad)
    (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole : R} (σ : PRSA.Sep sent frame whole)
    (w : World) (ref : rt.Refines whole cd w) {e data}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent)
    (run : d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inl e))
    (clean : rt.Reverts e data) :
    ∃ g, Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g (.reverted data) ∧
      Nonempty (d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) whole (.inl e)) :=
  (p.toProgram asm).framedAbort law cd σ w ref verify run clean

/-- The static interpreter flags a forbidden write. The monitored compiler
must point to the corresponding instruction in the same assembled program. -/
structure Monitored (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (d : Command L Γ X) (encode : ExitVal V Δ → Bytes) (watch : E → Prop) (ι : Thin X Δ := by exact .id _)
    extends StateProgram.{u,p,e,r,err,q} rt ops input d encode ι where
  trap : ∀ {code}, assemble fragment = some code → ∀ cd {sent e w}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inl e) →
    watch e → rt.Refines sent cd w → AtForbidden cd code (rt.Allowed sent) ⟨0,[],w⟩

/-- A family of terminal exits has no physical imports. The simulation
therefore closes directly, even for the empty exit context. -/
def closeWatchingIn {watch : E → Prop} (rt : Runtime L R E) (ops : PureOp L V)
    (input : Input Γ) (ι : Thin X Δ) (d : Command L Γ X)
    (rc : All ReturnCode Δ) (x : LoweredIn rt ops (.terminal rc) ι d watch false) :
    Monitored rt ops input d (encodeReturns rc) watch ι := by
  let body := x.block.close (Exits.terminal_ports rc)
  refine ⟨⟨input.code.before body, plus (some input.gas) x.block.gas, 0, ?_, ?_, ?_⟩, ?_⟩
  · intro code asm cd sent z sent' w Q tot verify run ref
    have sim := @x.sound [] rfl (input.read cd) sent Q tot verify
    rw [nilR] at sim
    obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
    obtain ⟨a,p,hits,adj⟩ := Block.closed p
    obtain ⟨dst,changed,_,path⟩ := sim.run (data := []) run ref True.intro
      True.intro True.intro (a := a) p hits adj
    rw [result, Exits.terminal_exit] at path
    obtain ⟨g,le,ends⟩ := Finishes.prepend
      ((input.sound cd w start).mono (fun _ h => h.elim)) path
    exact ⟨g,dst,le,ends,changed⟩
  · intro code asm cd sent e data w Q tot verify run clean ref
    have sim := @x.sound [] rfl (input.read cd) sent Q tot verify
    rw [nilR] at sim
    obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
    obtain ⟨a,p,hits,adj⟩ := Block.closed p
    obtain ⟨_,_,_,path⟩ := sim.run run ref clean True.intro True.intro (a := a) p hits adj
    exact Finishes.prepend ((input.sound cd w start).mono (fun _ h => h.elim)) path
  · intro code asm cd sent w Q tot verify ref k timeout
    have sim := @x.sound [] rfl (input.read cd) sent Q tot verify
    rw [nilR] at sim
    obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
    obtain ⟨a,p,hits,adj⟩ := Block.closed p
    exact Spends.before ((input.sound cd w start).mono (fun _ h => h.elim))
      (sim.progress timeout ref True.intro True.intro (a := a) p hits adj)
  · intro code asm cd sent e w Q tot verify run mark ref
    have sim := @x.sound [] rfl (input.read cd) sent Q tot verify
    rw [nilR] at sim
    obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
    obtain ⟨a,p,hits,adj⟩ := Block.closed p
    exact AtForbidden.before ((input.sound cd w start).mono (fun _ h => h.elim))
      (sim.trap run mark ref True.intro True.intro (a := a) p hits adj)

def closeIn (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (ι : Thin X Δ) (d : Command L Γ X)
    (rc : All ReturnCode Δ) (x : LoweredIn rt ops (.terminal rc) ι d) :
    StateProgram rt ops input d (encodeReturns rc) ι :=
  (closeWatchingIn rt ops input ι d rc x).toStateProgram

end Sonatina.Typed.Lower
