import Backend.Evm.Lower.Invoke
import Backend.Evm.Lower.Program
import Backend.Evm.Lower.SpillRequest
import Backend.Evm.Lower.Bind

/-!
# Lowering with a physical placement

A compact environment consumes stack bindings in sequent order. In a
pinned environment the placement names stable stack offsets and slots.
Both use the same descent, jump ports, adjacency discipline and monitor.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {watch : E → Prop} {h n : Nat} {ex : Exits h Δ} {adj : Bool}

/-- The selected placement determines which frame each implementation
must preserve. Only the resolver for that same runtime is available. -/
structure Provider (rt : Runtime L R E) (watch : E → Prop) (es : List Entry) where
  primitives : Observers rt watch
  resolve : Calls.Resolver rt watch es

variable {es : List Entry}

inductive Mode (rt : Runtime L R E) (watch : E → Prop) (es : List Entry) (Γ : Ctx L.Base) where
  | compact (effects : Provider rt watch es)
  | pinned (effects : Provider (rt.protect 64) watch es) (safe : SpillSafe rt 64)
      (limit frontier : Nat) (pl : Placement Γ)

namespace Mode

abbrev Cmd (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ) (m : Mode rt watch es Γ)
    (d : Command L Γ X) (adj : Bool) : Type :=
  match m with
  | .compact _ => LoweredIn.{u,p,e,r,err,q} rt ops ex ι d watch adj
  | .pinned _ _ _ n pl => Spill.Cmd.{u,p,e,r,err,q} rt ops ex ι n pl d watch adj

abbrev Take (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ) (m : Mode rt watch es Γ)
    (k : Consumer L A Γ X) (adj : Bool) : Type :=
  match m with
  | .compact _ => TakenIn.{u,p,e,r,err,q} rt ops ex ι k watch adj
  | .pinned _ _ _ n pl => Spill.Take.{u,p,e,r,err,q} rt ops ex ι n pl k watch adj

/-- Pinned captures already live in the suffix below the state. -/
def captures : Mode rt watch es Γ → Ctx L.Base
  | .compact _ => Γ
  | .pinned .. => []

def split (c : Cover Γ Γ₁ Θ) : Mode rt watch es Θ → Mode rt watch es Γ × Mode rt watch es Γ₁
  | .compact e => (.compact e,.compact e)
  | .pinned e s b n pl =>
    let z := c.split pl
    (.pinned e s b n z.1,.pinned e s b n z.2)

def arrive (m : Mode rt watch es []) {ι : Thin [A] Δ} (x : Arrival ex (ι.embed .here) adj) :
    m.Take (rt := rt) ops ex ι (.covar (A := A)) adj := by
  cases m with
  | compact =>
    refine ⟨x.block,?_⟩
    intro F hf ρ a sent Q tot v
    dsimp only [Consumer.evalIn]
    rw [Thin.injectExit_here]
    exact Implements.pure (fun cd t st allowed => x.sound F hf a cd t st allowed)
  | pinned _ _ _ n _ =>
    refine ⟨n,x.block,?_⟩
    intro F hf ρ a sent Q tot _
    dsimp only [Consumer.evalIn]
    rw [Thin.injectExit_here]
    exact Implements.pure (fun cd t st allowed => x.sound F hf a cd t st allowed)

def absurd (m : Mode rt watch es []) {ι : Thin [] Δ} :
    Take ops ex ι m .absurd adj := by
  cases m with
  | compact => exact ⟨.halt revertCode (some 4), fun _ _ a => PEmpty.elim a⟩
  | pinned _ _ _ n _ => exact ⟨n,.halt revertCode (some 4),fun _ _ a => PEmpty.elim a⟩

def unpack {α : Type} (path : Trail) (m : Mode rt watch ex.library Γ) (mask : Thin Γ₁ [A,B])
    {d : Command L (Γ₁ ++ Γ) X}
    (go : ∀ {h : Nat} (ex : Exits h Δ) (m : Mode rt watch ex.library (Γ₁ ++ Γ)),
      (Cmd.{u,p,e,r,err,q} ops ex ι m d adj → Search α) → Search α)
    (done : Take.{u,p,e,r,err,q} ops ex ι m (fieldsBinder (Γ := Γ) mask d) adj → Search α) :
    Search α := by
  cases m with
  | compact e =>
    exact go ex (.compact e) fun x =>
      resume path .stackReach done (Lower.unpack (Γ := Γ) mask x)
  | pinned e safe limit n pl =>
    let size := width (.tensor A B)
    exact if h + size ≤ limit then
      go (ex.lift size) (.pinned e safe limit n (Placement.fields (.onStack h) mask pl))
        fun x => .more fun _ => done (Spill.pinFields (Γ := Γ) mask x)
    else
      go ex (.pinned e safe limit (n+size) (Placement.fields (.inMem n) mask pl))
        fun x => resume path .spillLimit done (Spill.unpack (Γ := Γ) safe mask x)

def receive {α : Type} (path : Trail) (m : Mode rt watch ex.library Γ) {d : Command L (A :: Γ) X}
    (go : ∀ {h : Nat} (ex : Exits h Δ) (m : Mode rt watch ex.library (A :: Γ)),
      (Cmd.{u,p,e,r,err,q} ops ex ι m d adj → Search α) → Search α)
    (done : Take.{u,p,e,r,err,q} ops ex ι m (.muTilde d) adj → Search α) : Search α := by
  cases m with
  | compact e => exact go ex (.compact e) fun x => .more fun _ => done (Lower.receive x)
  | pinned e safe limit n pl =>
    exact if h + width A ≤ limit then
      go (ex.lift (width A)) (.pinned e safe limit n (.onStack h,pl))
        fun x => .more fun _ => done (Spill.pin x)
    else
      go ex (.pinned e safe limit (n+width A) (.inMem n,pl))
        fun x => resume path .spillLimit done (Spill.receive safe x)

def discard (m : Mode rt watch es Γ) {d : Command L Γ X} (x : Cmd ops ex ι m d adj) :
    Option (Take ops ex ι m (.drop (A := A) d) adj) := by
  cases m with
  | compact => exact Lower.discard x
  | pinned => exact Spill.discard x

def choice (m : Mode rt watch es Θ) (path : Trail) (w : Fin 32)
    {l : Consumer L A Γ Y} {r : Consumer L B Γ₁ Z} (c : Cover Γ Γ₁ Θ) (u : Cover Y Z X)
    (x : Take ops ex (u.thinLeft.comp ι) (m.split c).1 l false)
    (y : Take ops ex (u.thinRight.comp ι) (m.split c).2 r adj) :
    Checked (Take ops ex ι m (.caseSum l c u r) adj) := by
  cases m with
  | compact => exact Lower.choice path u w x c y
  | pinned => exact Spill.choice path u w c x y

def iterate (m : Mode rt watch es Γ) (path : Trail) {k : Consumer L A Γ (A :: X)}
    (x : Take ops (ex.push m.captures) (.keep ι) m k false) :
    Checked (Take ops ex ι m (.loop k) adj) := by
  cases m with
  | compact => exact Lower.iterate path x
  | pinned => exact .ok (Spill.iterate x)

def joinCut (m : Mode rt watch es Θ) (path : Trail)
    {d : Command L Γ (A :: Y)} {k : Consumer L A Γ₁ Z}
    (c : Cover Γ Γ₁ Θ) (u : Cover Y Z X)
    (x : Cmd ops (ex.push (m.split c).2.captures) (.keep (u.thinLeft.comp ι)) (m.split c).1 d true)
    (y : Take ops ex (u.thinRight.comp ι) (m.split c).2 k adj) :
    Checked (Cmd ops ex ι m (.join d c u k) adj) := by
  cases m with
  | compact => exact Lower.joinCut path u c x y
  | pinned => exact .ok (Spill.joinCut u c x y)

def cut {α : Type} (m : Mode rt watch es Θ) (path : Trail) (compiler : PureCompiler (L := L) ops)
    (p : Producer L A Γ) (c : Cover Γ Γ₁ Θ) {k : Consumer L A Γ₁ X}
    (x : Take.{u,p,e,r,err,q} ops ex ι (m.split c).2 k adj)
    (done : Cmd.{u,p,e,r,err,q} ops ex ι m (.cut p c k) adj → Search α) : Search α := by
  cases m with
  | compact =>
    exact producer path compiler p (.compact c h) fun arg => .more fun _ => done (Lower.cut arg x)
  | pinned _ safe _ n pl =>
    exact producer path compiler p (.pinned (c.split pl).1 h) fun arg => .more fun _ =>
      done ⟨x.slots,x.block.before arg.code arg.gas,by
        intro F hf ρ sent Q tot v
        cases v with
        | cut sub => exact Spill.Sim.feed (c := c) safe hf arg (x.sound hf _ _ sub)⟩

def request {α : Type} (w : Fin 32) (m : Mode rt watch ex.library Θ) (path : Trail) (compiler : PureCompiler (L := L) ops)
    (op : L.Eff A B) (p : Producer L A Γ) (c : Cover Γ Γ₁ Θ) {k : Consumer L B Γ₁ X}
    (next : (Take.{u,p,e,r,err,q} ops ex ι (m.split c).2 k adj → Search α) → Search α)
    (done : Cmd.{u,p,e,r,err,q} ops ex ι m (.perform op p c k) adj → Search α) : Search α := by
  cases m with
  | compact effects =>
    match effects.resolve op with
    | some r =>
      exact callFeed path compiler p c h fun arg => .more fun _ =>
        next fun x => .more fun _ => done (Calls.compact r w arg x)
    | none => match effects.primitives op (height h Γ₁) with
      | none => exact reject path .unsupportedEffectOp
      | some rep =>
        refine .more fun _ => producer path compiler p (.compact c h) fun arg => ?_
        rcases rep with ⟨rep, detect⟩
        cases rep with
        | fallible code gas sound stops =>
          exact .more fun _ => next fun x => .more fun _ => done (returning arg code gas sound stops detect x)
        | abort body gas sound =>
          exact .more fun _ => done (aborting arg body gas detect sound)
  | pinned effects safe _ _ pl =>
    exact match effects.resolve op with
    | some r =>
      producer path compiler p (.pinned (c.split pl).1 (h+1)) fun arg => .more fun _ =>
        next fun x => .more fun _ => done (Calls.pinned (c := c) r w safe arg x)
    | none => match effects.primitives op h with
      | none => reject path .unsupportedEffectOp
      | some u => .more fun _ => producer path compiler p (.pinned (c.split pl).1 h) fun arg =>
          Spill.request (c := c) safe arg u next done

end Mode

/-! One trampoline traverses the syntax. Pinned variables can be rebound,
dropped or projected by changing just the placement, before evaluating
any producer. Every other case splits the active environment once. -/
set_option backward.match.sparseCases false in
mutual
  def placeConsumer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (w : Fin 32) :
      {A : Ty L.Base} → {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) →
      (m : Mode rt watch ex.library Γ) → (k : Consumer L A Γ X) → (adj : Bool) →
      (Mode.Take.{u,p,e,r,err,q} ops ex ι m k adj → Search α) → Search α
    | _, _, _, _, _, ex, ι, m, .covar, adj, done =>
      resume path .stackReach (fun x => done (m.arrive x)) (transfer w ex (ι.embed .here) adj)
    | _, _, _, _, _, _, _, m, .absurd, _, done => .more fun _ => done m.absurd
    | _, _, _, _, _, ex, ι, m, .loop k, _, done => .more fun _ =>
      placeConsumer (.loop :: path) compiler w (ex.push m.captures) (.keep ι) m k false fun x =>
        resumeChecked done (m.iterate path x)
    | .tensor A B, _, _, _, _, _, ι, m, .splitBoth d, adj, done => .more fun _ =>
      m.unpack (A := A) (B := B) (d := d) path (.keep (.keep .nil))
        (fun ex m => placeCommand (.split :: path) compiler w ex ι m d adj) done
    | .tensor A B, _, _, _, _, _, ι, m, .splitFst d, adj, done => .more fun _ =>
      m.unpack (A := A) (B := B) (d := d) path (.keep (.skip .nil))
        (fun ex m => placeCommand (.split :: path) compiler w ex ι m d adj) done
    | .tensor A B, _, _, _, _, _, ι, m, .splitSnd d, adj, done => .more fun _ =>
      m.unpack (A := A) (B := B) (d := d) path (.skip (.keep .nil))
        (fun ex m => placeCommand (.split :: path) compiler w ex ι m d adj) done
    | _, _, _, _, _, _, ι, m, .muTilde d, adj, done => .more fun _ =>
      m.receive (d := d) path (fun ex m => placeCommand (.muTilde :: path) compiler w ex ι m d adj) done
    | _, _, _, _, _, ex, ι, m, .drop d, adj, done => .more fun _ =>
      placeCommand (.drop :: path) compiler w ex ι m d adj fun x =>
        resume path .stackReach done (m.discard x)
    | _, _, _, _, _, ex, ι, m, .caseSum l c u r, adj, done => .more fun _ =>
      let z := m.split c
      placeConsumer (.caseLeft :: path) compiler w ex (u.thinLeft.comp ι) z.1 l false fun x => .more fun _ =>
        placeConsumer (.caseRight :: path) compiler w ex (u.thinRight.comp ι) z.2 r adj fun y =>
          resumeChecked done (m.choice path w c u x y)

  def placeCommand {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (w : Fin 32) :
      {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) →
      (m : Mode rt watch ex.library Γ) → (d : Command L Γ X) → (adj : Bool) →
      (Mode.Cmd.{u,p,e,r,err,q} ops ex ι m d adj → Search α) → Search α
    | _, _, _, _, ex, ι, .pinned e s l n pl, .cut (A := .tensor A B) .var c (.splitBoth d), adj, done =>
      .more fun _ =>
        let mask : Thin [A,B] [A,B] := .keep (.keep .nil)
        let z := c.split pl
        placeCommand (.split :: .cut :: path) compiler w ex ι
          (.pinned e s l n (Placement.fields z.1.1 mask z.2)) d adj
          fun x => .more fun _ => done (Spill.aliasSplit c mask x)
    | _, _, _, _, ex, ι, .pinned e s l n pl, .cut (A := .tensor A B) .var c (.splitFst d), adj, done =>
      .more fun _ =>
        let mask : Thin [A] [A,B] := .keep (.skip .nil)
        let z := c.split pl
        placeCommand (.split :: .cut :: path) compiler w ex ι
          (.pinned e s l n (Placement.fields z.1.1 mask z.2)) d adj
          fun x => .more fun _ => done (Spill.aliasSplit c mask x)
    | _, _, _, _, ex, ι, .pinned e s l n pl, .cut (A := .tensor A B) .var c (.splitSnd d), adj, done =>
      .more fun _ =>
        let mask : Thin [B] [A,B] := .skip (.keep .nil)
        let z := c.split pl
        placeCommand (.split :: .cut :: path) compiler w ex ι
          (.pinned e s l n (Placement.fields z.1.1 mask z.2)) d adj
          fun x => .more fun _ => done (Spill.aliasSplit c mask x)
    | _, _, _, _, ex, ι, .pinned e s l n pl, .cut (A := A) (Γ₂ := Γ₁) .var c (.muTilde d), adj, done => .more fun _ =>
      let z := c.split pl
      placeCommand (.muTilde :: .cut :: path) compiler w (Γ := A :: Γ₁) ex ι (.pinned e s l n (z.1.1,z.2)) d adj
        fun x => .more fun _ => done (Spill.aliasLet c x)
    | _, _, _, _, ex, ι, .pinned e s l n pl, .cut .var c (.drop d), adj, done => .more fun _ =>
      placeCommand (.drop :: .cut :: path) compiler w ex ι (.pinned e s l n (c.split pl).2) d adj
        fun x => .more fun _ => done (Spill.aliasDrop c x)
    | _, _, _, _, ex, ι, m, .cut p c k, adj, done => .more fun _ =>
      placeConsumer (.cut :: path) compiler w ex ι (m.split c).2 k adj fun x => .more fun _ =>
        m.cut path compiler p c x done
    | _, _, _, _, ex, ι, m, .join d c u k, adj, done => .more fun _ =>
      let z := m.split c
      placeCommand (.joinLeft :: path) compiler w (ex.push z.2.captures) (.keep (u.thinLeft.comp ι)) z.1 d true
        fun x => .more fun _ =>
          placeConsumer (.joinRight :: path) compiler w ex (u.thinRight.comp ι) z.2 k adj fun y =>
            resumeChecked done (m.joinCut path c u x y)
    | _, _, _, _, ex, ι, m, .perform op p c k, adj, done =>
      m.request w path compiler op p c
        (placeConsumer (.perform :: path) compiler w ex ι (m.split c).2 k adj) done
end

def consumerWatching {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
    (effects : Observers rt watch) (w : Fin 32) :
    {A : Ty L.Base} → {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) →
    (k : Consumer L A Γ X) → (adj : Bool) →
    (TakenIn.{u,p,e,r,err,q} rt ops ex ι k watch adj → Search α) → Search α :=
  fun ex ι => placeConsumer path compiler w ex ι (.compact ⟨effects,fun _ => none⟩)

def commandWatching {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
    (effects : Observers rt watch) (w : Fin 32) :
    {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) → (d : Command L Γ X) →
    (adj : Bool) → (LoweredIn.{u,p,e,r,err,q} rt ops ex ι d watch adj → Search α) → Search α :=
  fun ex ι => placeCommand path compiler w ex ι (.compact ⟨effects,fun _ => none⟩)

def consumer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {A : Ty L.Base} → {Δ Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) →
      (k : Consumer L A Γ Δ) → (adj : Bool) →
      (Taken.{u,p,e,r,err,q} rt ops ex k (fun _ => False) adj → Search α) → Search α :=
  fun ex => consumerWatching path compiler (EffectCompiler.unwatched effects) w ex (.id _)

def commandIn {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {X Γ Δ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (ι : Thin X Δ) → (d : Command L Γ X) →
      (adj : Bool) → (LoweredIn.{u,p,e,r,err,q} rt ops ex ι d (fun _ => False) adj → Search α) → Search α :=
  commandWatching path compiler (EffectCompiler.unwatched effects) w

def command {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {Δ Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h Δ) → (d : Command L Γ Δ) →
      (adj : Bool) → (Lowered.{u,p,e,r,err,q} rt ops ex d (fun _ => False) adj → Search α) → Search α :=
  fun ex => commandWatching path compiler (EffectCompiler.unwatched effects) w ex (.id _)

def compileWatchingIn (compiler : PureCompiler (L := L) ops) (effects : Observers rt watch)
    (w : Fin 32) (input : Input Γ) (ι : Thin X Δ) (d : Command L Γ X) (rc : All ReturnCode Δ)
    (lib : Calls.Library rt watch := .empty) :
    Checked (Monitored.{u,p,e,r,err,q} rt ops input d (encodeReturns rc) watch ι) := do
  let x ← (placeCommand [] compiler w (.terminal rc 0 lib.entries) ι
    (.compact ⟨effects,lib.resolve⟩) d false (fun x => .done (.ok x))).run
  return (closeWatchingIn (lib := lib.entries) rt ops input ι d rc x)

def compileToExceptIn (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (ι : Thin X Δ) (d : Command L Γ X) (rc : All ReturnCode Δ)
    (lib : Calls.Library rt (fun _ => False) := .empty) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d (encodeReturns rc) ι) := do
  return (← compileWatchingIn compiler effects.unwatched w input ι d rc lib).toStateProgram

def compileWatching (compiler : PureCompiler (L := L) ops) (effects : Observers rt watch)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ Δ) (rc : All ReturnCode Δ)
    (lib : Calls.Library rt watch := .empty) :
    Checked (Monitored.{u,p,e,r,err,q} rt ops input d (encodeReturns rc) watch) :=
  compileWatchingIn compiler effects w input (.id _) d rc lib

def compileToExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ Δ) (rc : All ReturnCode Δ)
    (lib : Calls.Library rt (fun _ => False) := .empty) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d (encodeReturns rc)) :=
  compileToExceptIn compiler effects w input (.id _) d rc lib

def compileTo (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ Δ) (rc : All ReturnCode Δ) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d (encodeReturns rc)) :=
  (compileToExcept compiler effects w input d rc).toOption

def compileRelExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a]) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileToExcept compiler effects w input d (.word,⟨⟩)

def compileRel (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a]) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileRelExcept compiler effects w input d).toOption

def compileUnitExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [.one]) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileToExcept compiler effects w input d (.unit,⟨⟩)

def compileUnit (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L Γ [.one]) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileUnitExcept compiler effects w input d).toOption

end Sonatina.Typed.Lower
