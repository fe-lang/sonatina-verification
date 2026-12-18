import Backend.Evm.Lower.Simulation
import Sonatina.Backend.Program

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}

set_option backward.match.sparseCases false in
/-- External big-endian word ABI. A custom return fragment may give a
different representation of the same sequent payload. -/
def output {S : Type u} : (T : Ty S) → Val V T → Bytes
  | .base _, w => beBytes 32 w
  | .one, _ => []
  | T, x => (enc T x).flatMap (beBytes 32)

structure StateProgramIn (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (ι : Thin X [A]) (d : Command L Γ X) (encode : Val V A → Bytes := output A) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Option Nat
  spillSlots : Nat
  sound : ∀ {code}, assemble fragment = some code → ∀ cd {sent z sent' w}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inr (z,sent')) →
    rt.Refines sent cd w →
    ∃ g w', Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode (ExitVal.get z)) w'.storage w'.logs w'.transient w'.snapshot) ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w'
  abort : ∀ {code}, assemble fragment = some code → ∀ cd {sent e data w}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inl e) →
    rt.Reverts e data → rt.Refines sent cd w →
    ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g (.reverted data)

  /-- A fuel timeout after accounting for first visits to loop headers
  certifies a confined prefix spending the requested gas. -/
  progress : ∀ {code}, assemble fragment = some code → ∀ cd {sent w}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    rt.Refines sent cd w → ∀ {k : Nat},
    d.evalIn (ElgotModel.fuel rt.machine ops) ι (input.read cd) sent (k + loopDepth d) = none →
    Spends cd code (rt.Allowed sent) ⟨0,[],w⟩ k

abbrev StateProgram (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (d : Command L Γ [A]) (encode : Val V A → Bytes := output A) :=
  StateProgramIn.{u,p,e,r,err,q} rt ops input (.id _) d encode

variable {input : Input Γ} {d : Command L Γ [A]} {encode : Val V A → Bytes}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool}

section
variable {ι : Thin X [A]} {d : Command L Γ X}

/-- Divergence supplies prefixes at every finite budget, without a
termination assumption or any reliance on the finiteness of machine states. -/
theorem StateProgramIn.diverges (p : StateProgramIn.{u,p,e,r,err,q} rt ops input ι d encode)
    (asm : assemble p.fragment = some code) (cd : CallData) {sent w}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent)
    (ref : rt.Refines sent cd w)
    (div : ∀ i, d.evalIn (ElgotModel.fuel rt.machine ops) ι (input.read cd) sent i = none)
    (k : Nat) :
    ∃ g m, k ≤ g ∧ Machine.ReachesIn cd code (rt.Allowed sent) ⟨0,[],w⟩ g m :=
  p.progress asm cd verify ref (div _)

/-- Successful assembly fixes the emitted code of this verified program. -/
def StateProgramIn.toProgram (p : StateProgramIn.{u,p,e,r,err,q} rt ops input ι d encode)
    (asm : assemble p.fragment = some code) :
    Backend.ProgramIn.{u,p,e,0,r,err,q} evmMachine rt ops input.read encode ι d where
  code := code
  bound := p.gas
  sound := @p.sound _ asm
  abort := @p.abort _ asm

theorem StateProgramIn.framed [PRSA R] {Bad : E → Type b}
    (p : StateProgramIn.{u,p,e,r,err,q} rt ops input ι d encode) (law : Framing rt Bad)
    (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (w : World) (ref : rt.Refines whole cd w) {z}
    (verify : Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent)
    (run : d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inr (z,sent'))) :
    ∃ g w' whole', Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode (ExitVal.get z)) w'.storage w'.logs w'.transient w'.snapshot) ∧ rt.Refines sent' cd w' ∧
      rt.Refines whole' cd w' ∧ (Access.NoExternal (rt.Allowed sent) → ∀ j, ¬ rt.Allowed sent (.sstore j) → w'.storage j = w.storage j) ∧
      (¬ rt.Allowed sent .log → w'.logs = w.logs) ∧
      Nonempty (d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) whole (.inr (z,whole'))) ∧
      Nonempty (PRSA.Sep sent' frame whole') := by
  obtain ⟨g,dst,t,le,ends,fresh,joined,kept,path,sep⟩ :=
    (p.toProgram asm).framed law cd σ w ref verify run
  exact ⟨g,dst,t,le,ends,fresh,joined,kept.1,kept.2,path,sep⟩

end

def StateProgram.toProgram (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode)
    (asm : assemble p.fragment = some code) :
    Backend.Program.{u,p,e,0,r,err,q} evmMachine rt ops input.read encode d :=
  StateProgramIn.toProgram p asm

theorem StateProgram.soundFree (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode)
    (asm : assemble p.fragment = some code) (cd : CallData) {sent z sent' w}
    (verify : Command.Verify ops rt.spec tot Q d (input.read cd) sent) (ha : d.isAcyclic)
    (run : rt.machine.run (d.evalFree V ops ha (input.read cd)) sent = .inr (z, sent'))
    (ref : rt.Refines sent cd w) :
    ∃ g w', Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode (ExitVal.get z)) w'.storage w'.logs w'.transient w'.snapshot) ∧
      rt.Refines sent' cd w' ∧ rt.Change sent sent' w w' :=
  (p.toProgram asm).soundFree cd verify ha run ref

theorem StateProgram.framed [PRSA R] {Bad : E → Type b}
    (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode) (law : Framing rt Bad)
    (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (w : World) (ref : rt.Refines whole cd w) {z}
    (verify : Command.Verify ops rt.spec tot Q d (input.read cd) sent)
    (run : d.eval (ElgotModel.rel rt.machine ops) (input.read cd) sent (.inr (z,sent'))) :
    ∃ g w' whole', Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g
      (.returned (encode (ExitVal.get z)) w'.storage w'.logs w'.transient w'.snapshot) ∧ rt.Refines sent' cd w' ∧
      rt.Refines whole' cd w' ∧ (Access.NoExternal (rt.Allowed sent) → ∀ j, ¬ rt.Allowed sent (.sstore j) → w'.storage j = w.storage j) ∧
      (¬ rt.Allowed sent .log → w'.logs = w.logs) ∧
      Nonempty (d.eval (ElgotModel.rel rt.machine ops) (input.read cd) whole (.inr (z,whole'))) ∧
      Nonempty (PRSA.Sep sent' frame whole') :=
  StateProgramIn.framed p law asm cd σ w ref verify run

theorem StateProgram.framedAbort [PRSA R] {Bad : E → Type b}
    (p : StateProgram.{u,p,e,r,err,q} rt ops input d encode) (law : Framing rt Bad)
    (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole : R} (σ : PRSA.Sep sent frame whole)
    (w : World) (ref : rt.Refines whole cd w) {e data}
    (verify : Command.Verify ops rt.spec tot Q d (input.read cd) sent)
    (run : d.eval (ElgotModel.rel rt.machine ops) (input.read cd) sent (.inl e))
    (clean : rt.Reverts e data) :
    ∃ g, Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], w⟩ g (.reverted data) ∧
      Nonempty (d.eval (ElgotModel.rel rt.machine ops) (input.read cd) whole (.inl e)) :=
  (p.toProgram asm).framedAbort law cd σ w ref verify run clean

/-- The static interpreter flags a forbidden write. The monitored compiler
must point to the corresponding instruction in the same assembled program. -/
structure MonitoredIn (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (ι : Thin X [A]) (d : Command L Γ X) (encode : Val V A → Bytes) (watch : E → Prop)
    extends StateProgramIn.{u,p,e,r,err,q} rt ops input ι d encode where
  trap : ∀ {code}, assemble fragment = some code → ∀ cd {sent e w}
    {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
    Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
    d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent (.inl e) →
    watch e → rt.Refines sent cd w → AtForbidden cd code (rt.Allowed sent) ⟨0,[],w⟩

def closeWatchingIn {watch : E → Prop} (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ) (ι : Thin X [A]) (d : Command L Γ X)
    (rc : ReturnCode A) (x : LoweredIn rt ops (.last rc) ι d watch) :
    Option (MonitoredIn rt ops input ι d rc.encode watch) := by
  rcases x with ⟨⟨labels, fall, body, gas⟩, sound⟩
  cases labels with
  | cons => exact none
  | nil =>
    cases fall with
    | some => exact none
    | none =>
      refine some ⟨⟨input.code.before body, plus (some input.gas) gas, 0, ?_, ?_, ?_⟩, ?_⟩
      · intro code asm cd sent z sent' w Q tot verify run ref
        have sim := @sound [] rfl (input.read cd) sent Q tot verify
        rw [nilR] at sim
        obtain ⟨dst, changed, done⟩ := sim.run (data := []) run ref True.intro
        obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
        obtain ⟨g,le,path⟩ := Finishes.prepend
          ((input.sound cd w start).mono (fun _ h => h.elim))
          (done (fun _ => (0,0)) p True.intro (fun h => False.elim (h rfl)))
        exact ⟨g,dst,le,path,changed⟩
      · intro code asm cd sent e data w Q tot verify run clean ref
        have sim := @sound [] rfl (input.read cd) sent Q tot verify
        rw [nilR] at sim
        obtain ⟨_,_,done⟩ := sim.run run ref clean
        obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
        exact Finishes.prepend
          ((input.sound cd w start).mono (fun _ h => h.elim))
          (done (fun _ => (0,0)) p True.intro (fun h => False.elim (h rfl)))

      · intro code asm cd sent w Q tot verify ref k timeout
        have sim := @sound [] rfl (input.read cd) sent Q tot verify
        rw [nilR] at sim
        obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
        exact Spends.before ((input.sound cd w start).mono (fun _ h => h.elim))
          (sim.progress timeout ref (a := fun _ => (0,0)) p True.intro (fun h => False.elim (h rfl)))

      · intro code asm cd sent e w Q tot verify run mark ref
        have sim := @sound [] rfl (input.read cd) sent Q tot verify
        rw [nilR] at sim
        obtain ⟨_,start,p⟩ := Placed.before (assemble_placed asm)
        exact AtForbidden.before ((input.sound cd w start).mono (fun _ h => h.elim))
          (sim.trap run mark ref (a := fun _ => (0,0)) p True.intro (fun h => False.elim (h rfl)))

def closeIn (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ) (ι : Thin X [A]) (d : Command L Γ X)
    (rc : ReturnCode A) (x : LoweredIn rt ops (.last rc) ι d) :
    Option (StateProgramIn rt ops input ι d rc.encode) :=
  (closeWatchingIn rt ops input ι d rc x).map MonitoredIn.toStateProgramIn

abbrev Monitored (rt : Runtime L R E) (ops : PureOp L V) (input : Input Γ)
    (d : Command L Γ [A]) (encode : Val V A → Bytes) (watch : E → Prop) :=
  MonitoredIn.{u,p,e,r,err,q} rt ops input (.id _) d encode watch

abbrev Monitored.toStateProgram {watch : E → Prop}
    (p : Monitored.{u,p,e,r,err,q} rt ops input d encode watch) :=
  p.toStateProgramIn

end Sonatina.Typed.Lower
