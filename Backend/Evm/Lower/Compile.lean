import Backend.Evm.Lower.Requests
import Backend.Evm.Lower.Program

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}

variable {watch : E → Prop}

/-- Both kinds of reply can expose an exceptional stop at a store. -/
def Reply.detects {op : L.Eff A B} (watch : E → Prop) : Reply rt h op → Prop
  | .fallible code _ _ _ => Detects rt watch op h code
  | .abort code _ _ => Detects rt watch op h code

abbrev Observed (rt : Runtime L R E) (watch : E → Prop) (op : L.Eff A B) (h : Nat) :=
  {rep : Reply rt h op // rep.detects watch}

abbrev Observers (rt : Runtime L R E) (watch : E → Prop) :=
  {A B : Ty L.Base} → (op : L.Eff A B) → (h : Nat) → Option (Observed rt watch op h)

def EffectCompiler.unwatched (effects : EffectCompiler rt) : Observers rt (fun _ => False) :=
  fun op h => (effects op h).map fun u => ⟨u.reply,by
    cases u.reply <;> intro cd x sent e w pre step no <;> exact False.elim no⟩

private def request {α : Type} {op : L.Eff A B}
    {p : Producer L A Γ} {w : Cover Γ Γ₁ Θ} {k : Consumer L B Γ₁ X} {ex : Exits h Δ}
    (arg : Feed ops p w h) (u : Observed rt watch op (height h Γ₁))
    (next : (TakenIn.{u,p,e,r,err,q} rt ops ex ι k watch → Search α) → Search α)
    (done : LoweredIn.{u,p,e,r,err,q} rt ops ex ι (.perform op p w k) watch → Search α) : Search α :=
  by
    rcases u with ⟨rep, detect⟩
    cases rep with
    | fallible code gas sound stops =>
      exact .more fun _ => next fun c => .more fun _ => done (returning arg code gas sound stops detect c)
    | abort body gas sound =>
      exact .more fun _ => done (aborting arg body gas detect sound)

/-! Every descent and resumption returns control to the trampoline. The
exit stack is extended only when entering a join or a loop body. -/
mutual
  def consumerWatching {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : Observers rt watch) (w : Fin 32) :
      {A : Ty L.Base} → {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) →
      (k : Consumer L A Γ X) → Bool →
      (TakenIn.{u,p,e,r,err,q} rt ops ex ι k watch → Search α) → Search α
    | _, _, _, _, _, ex, ι, .covar, adj, done =>
      resume path .stackReach (fun x => done ⟨x.block,by
        intro F hf ρ a sent Q tot v
        dsimp only [Consumer.evalIn]
        rw [Thin.injectExit_here]
        exact Implements.pure (fun cd t st allowed => x.sound F hf a cd t st allowed)⟩)
        (transfer w ex (ι.embed .here) adj)
    | _, _, _, _, _, _, _, .absurd, _, done =>
      .more fun _ => done ⟨⟨[],none,revertCode,some 4⟩,by
        intro F hf ρ a; exact PEmpty.elim a⟩
    | _, _, Γ, _, _, ex, ι, .loop k, _, done => .more fun _ =>
      consumerWatching (.loop :: path) compiler effects w (.push Γ ex) (.keep ι) k false fun x =>
        resumeChecked done (iterate path x)
    | .tensor A B, _, Γ, _, _, ex, ι, .splitBoth d, adj, done => .more fun _ =>
      commandWatching (.split :: path) compiler effects w ex ι d adj fun x => resume path .stackReach done (unpack (Γ := Γ) (A := A) (B := B) (.keep (.keep .nil)) x)
    | .tensor A B, _, Γ, _, _, ex, ι, .splitFst d, adj, done => .more fun _ =>
      commandWatching (.split :: path) compiler effects w ex ι d adj fun x => resume path .stackReach done (unpack (Γ := Γ) (A := A) (B := B) (.keep (.skip .nil)) x)
    | .tensor A B, _, Γ, _, _, ex, ι, .splitSnd d, adj, done => .more fun _ =>
      commandWatching (.split :: path) compiler effects w ex ι d adj fun x => resume path .stackReach done (unpack (Γ := Γ) (A := A) (B := B) (.skip (.keep .nil)) x)
    | _, _, _, _, _, ex, ι, .muTilde d, adj, done => .more fun _ =>
      commandWatching (.muTilde :: path) compiler effects w ex ι d adj fun x => .more fun _ => done (receive x)
    | _, _, _, _, _, ex, ι, .drop d, adj, done => .more fun _ =>
      commandWatching (.drop :: path) compiler effects w ex ι d adj fun x => resume path .stackReach done (discard x)
    | _, _, _, _, _, ex, ι, .caseSum l c u r, adj, done => .more fun _ =>
      consumerWatching (.caseLeft :: path) compiler effects w ex (u.thinLeft.comp ι) l false fun x => .more fun _ =>
        consumerWatching (.caseRight :: path) compiler effects w ex (u.thinRight.comp ι) r adj fun y => resumeChecked done (choice path u w x c y)

  def commandWatching {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : Observers rt watch) (w : Fin 32) :
      {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) → (d : Command L Γ X) →
      Bool → (LoweredIn.{u,p,e,r,err,q} rt ops ex ι d watch → Search α) → Search α
    | _, _, _, h, ex, ι, .cut p c k, adj, done => .more fun _ =>
      consumerWatching (.cut :: path) compiler effects w ex ι k adj fun target => .more fun _ =>
        producer path compiler p c h fun x => .more fun _ => done (cut x target)
    | _, _, _, _, ex, ι, .join (Γ₂ := Γ₁) d c u k, adj, done => .more fun _ =>
      commandWatching (.joinLeft :: path) compiler effects w (.push Γ₁ ex) (.keep (u.thinLeft.comp ι)) d true
        fun x => .more fun _ =>
          consumerWatching (.joinRight :: path) compiler effects w ex (u.thinRight.comp ι) k adj fun y =>
            resumeChecked done (joinCut path u c x y)
    | _, _, _, h, ex, ι, .perform (Γ₂ := Γ₁) op p c k, adj, done =>
      match effects op (height h Γ₁) with
      | none => reject path .unsupportedEffectOp
      | some u => .more fun _ => producer path compiler p c h fun arg =>
        request arg u (consumerWatching (.perform :: path) compiler effects w ex ι k adj) done
end

def consumer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {A : Ty L.Base} → {Δ Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) →
      (k : Consumer L A Γ Δ) → Bool →
      (Taken.{u,p,e,r,err,q} rt ops ex k → Search α) → Search α :=
  fun ex => consumerWatching path compiler (EffectCompiler.unwatched effects) w ex (.id _)

def commandIn {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) → (d : Command L Γ X) →
      Bool → (LoweredIn.{u,p,e,r,err,q} rt ops ex ι d → Search α) → Search α :=
  commandWatching path compiler (EffectCompiler.unwatched effects) w

def command {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {Δ Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (d : Command L Γ Δ) →
      Bool → (Lowered.{u,p,e,r,err,q} rt ops ex d → Search α) → Search α :=
  fun ex => commandWatching path compiler (EffectCompiler.unwatched effects) w ex (.id _)

def compileWatchingIn (compiler : PureCompiler (L := L) ops) (effects : Observers rt watch)
    (w : Fin 32) (input : Input Γ) (ι : Thin X [A]) (d : Command L Γ X) (rc : ReturnCode A) :
    Checked (MonitoredIn.{u,p,e,r,err,q} rt ops input ι d rc.encode watch) := do
  let x ← (commandWatching [] compiler effects w (.last rc) ι d false (fun x => .done (.ok x))).run
  checked [] .danglingImport (closeWatchingIn rt ops input ι d rc x)

def compileToExceptIn (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (ι : Thin X [A]) (d : Command L Γ X) (rc : ReturnCode A) :
    Checked (StateProgramIn.{u,p,e,r,err,q} rt ops input ι d rc.encode) := do
  let x ← (commandIn [] compiler effects w (.last rc) ι d false (fun x => .done (.ok x))).run
  checked [] .danglingImport (closeIn rt ops input ι d rc x)

def compileWatching (compiler : PureCompiler (L := L) ops) (effects : Observers rt watch)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [A]) (rc : ReturnCode A) :
    Checked (Monitored.{u,p,e,r,err,q} rt ops input d rc.encode watch) :=
  compileWatchingIn compiler effects w input (.id _) d rc

def compileToExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [A]) (rc : ReturnCode A) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d rc.encode) :=
  compileToExceptIn compiler effects w input (.id _) d rc

def compileTo (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [A]) (rc : ReturnCode A) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d rc.encode) :=
  (compileToExcept compiler effects w input d rc).toOption

def compileRelExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a]) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileToExcept compiler effects w input d .word

def compileRel (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a]) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileRelExcept compiler effects w input d).toOption

def compileUnitExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [.one]) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileToExcept compiler effects w input d .unit

def compileUnit (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [.one]) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileUnitExcept compiler effects w input d).toOption

end Sonatina.Typed.Lower
