import Backend.Evm.Lower.Requests
import Backend.Evm.Lower.Program
import Backend.Evm.Lower.Unused

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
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
    {p : Producer L A Γ} {w : Cover Γ Δ Θ} {k : Consumer L B D Δ} {ex : Exits h D}
    (arg : Feed ops p w h) (u : Observed rt watch op (height h Δ))
    (next : (Taken.{u,p,e,r,err,q} rt ops ex k watch → Search α) → Search α)
    (done : Lowered.{u,p,e,r,err,q} rt ops ex (.perform op p w k) watch → Search α) : Search α :=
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
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h D) →
      (k : Consumer L A D Γ) → Bool →
      (Taken.{u,p,e,r,err,q} rt ops ex k watch → Search α) → Search α
    | _, _, _, _, ex, .covar i, adj, done =>
      resume path .stackReach (fun x => done ⟨x.block,by
        intro F hf ρ a sent Q tot v
        exact Implements.pure (fun cd t st allowed => x.sound F hf a cd t st allowed)⟩)
        (transfer w ex i adj)
    | _, _, _, _, _, .absurd, _, done =>
      .more fun _ => done ⟨⟨[],none,revertCode,some 4⟩,by
        intro F hf ρ a; exact PEmpty.elim a⟩
    | _, _, _, _, ex, .split mask d, adj, done => .more fun _ =>
      commandWatching (.split :: path) compiler effects w ex d adj fun x => resume path .stackReach done (unpack mask x)
    | _, _, _, _, ex, .muTilde d, adj, done => .more fun _ =>
      commandWatching (.muTilde :: path) compiler effects w ex d adj fun x => .more fun _ => done (receive x)
    | _, _, _, _, ex, .drop d, adj, done => .more fun _ =>
      commandWatching (.drop :: path) compiler effects w ex d adj fun x => resume path .stackReach done (discard x)
    | _, _, _, _, ex, .caseSum l c r, adj, done => .more fun _ =>
      consumerWatching (.caseLeft :: path) compiler effects w ex l false fun x => .more fun _ =>
        consumerWatching (.caseRight :: path) compiler effects w ex r adj fun y => resumeChecked done (choice path w x c y)

  def commandWatching {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : Observers rt watch) (w : Fin 32) :
      {D Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h D) → (d : Command L D Γ) →
      Bool → (Lowered.{u,p,e,r,err,q} rt ops ex d watch → Search α) → Search α
    | _, _, h, ex, .cut p c k, adj, done => .more fun _ =>
      consumerWatching (.cut :: path) compiler effects w ex k adj fun target => .more fun _ =>
        producer path compiler p c h fun x => .more fun _ => done (cut x target)
    | _, _, _, ex, .join (Δ := Δ) d c k, adj, done => .more fun _ =>
      commandWatching (.joinLeft :: path) compiler effects w (.push Δ ex) d true fun x => .more fun _ =>
        let live := fun (_ : Unit) =>
          consumerWatching (.joinRight :: path) compiler effects w ex k adj fun y =>
            resumeChecked done (joinCut path c x y)
        match x.block.bypass with
        | none => live ()
        | some y =>
          match noHead rt ops d with
          | none => live ()
          | some dead => resume path .stackReach done (bypassJoin c x y dead.down)
    | _, _, h, ex, .loop (Δ := Δ) p c k, _, done => .more fun _ =>
      consumerWatching (.loop :: path) compiler effects w (.push Δ ex) k false fun x => .more fun _ =>
        producer path compiler p c h fun arg => resumeChecked done (iterate path arg x)
    | _, _, h, ex, .perform (Δ := Δ) op p c k, adj, done =>
      match effects op (height h Δ) with
      | none => reject path .unsupportedEffectOp
      | some u => .more fun _ => producer path compiler p c h fun arg =>
        request arg u (consumerWatching (.perform :: path) compiler effects w ex k adj) done
end

def consumer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h D) →
      (k : Consumer L A D Γ) → Bool →
      (Taken.{u,p,e,r,err,q} rt ops ex k → Search α) → Search α :=
  consumerWatching path compiler (EffectCompiler.unwatched effects) w

def command {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {D Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h D) → (d : Command L D Γ) →
      Bool → (Lowered.{u,p,e,r,err,q} rt ops ex d → Search α) → Search α :=
  commandWatching path compiler (EffectCompiler.unwatched effects) w

def compileWatching (compiler : PureCompiler (L := L) ops) (effects : Observers rt watch)
    (w : Fin 32) (input : Input Γ) (d : Command L [A] Γ) (rc : ReturnCode A) :
    Checked (Monitored.{u,p,e,r,err,q} rt ops input d rc.encode watch) := do
  let x ← (commandWatching [] compiler effects w (.last rc) d false (fun x => .done (.ok x))).run
  checked [] .danglingImport (closeWatching rt ops input d rc x)

def compileToExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L [A] Γ) (rc : ReturnCode A) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d rc.encode) := do
  let x ← (command [] compiler effects w (.last rc) d false (fun x => .done (.ok x))).run
  checked [] .danglingImport (close rt ops input d rc x)

def compileTo (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L [A] Γ) (rc : ReturnCode A) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d rc.encode) :=
  (compileToExcept compiler effects w input d rc).toOption

def compileRelExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L [.base a] Γ) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileToExcept compiler effects w input d .word

def compileRel (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L [.base a] Γ) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileRelExcept compiler effects w input d).toOption

def compileUnitExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L [.one] Γ) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileToExcept compiler effects w input d .unit

def compileUnit (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L [.one] Γ) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileUnitExcept compiler effects w input d).toOption

end Sonatina.Typed.Lower
