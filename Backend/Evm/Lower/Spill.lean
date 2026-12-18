import Backend.Evm.Lower.Compile
import Backend.Evm.Lower.Window

/-! # Placement policy at the contract boundary

The same monitored search compiles the direct stack ABI, a suffix of
stack bindings with the rest in memory, and a fully spilled environment.
The chosen entry window and the high-water mark of the body together
determine the protected suffix of memory. -/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {Γ Δ X : Ctx L.Base} {ι : Thin X Δ}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V} {watch : E → Prop}

namespace Spill

/-- One witness for the common loader and window prefix. The three
simulation clauses start at the very same block and physical placement. -/
private structure Entry (rt : Runtime L R E) (input : Input Γ) (win : Window Γ)
    (ex : Exits win.height Δ) (block : Block win.height ex.ports false) (code : List Opcode)
    (cd : CallData) (sent : R) (w : World) where
  pc : Nat
  stop : Nat
  labels : Labels ex.ports
  stack : List Nat
  world : World
  gas : Nat
  height : stack.length = win.height
  placed : Placed block.body code pc stop (project block.live labels)
  hits : Hits code block.live labels
  supply : ex.supplied code labels
  adjacent : block.falls ≠ none → firstPC labels = stop
  located : Located win.slots world stack (input.read cd) win.pl
  keeps : Keeps 0 win.slots w world
  refines : rt.Refines sent cd world
  change : rt.Change sent sent w world
  bound : gas ≤ input.gas + win.gas
  run : Machine.ReachesIn cd code (rt.Allowed sent) ⟨0,[],w⟩ gas ⟨pc,stack,world⟩

private def close {lib : List Lower.Entry} {d : Command L Γ X} (safe : SpillSafe rt 64)
    (input : Input Γ) (rc : All ReturnCode Δ) (entry : Window Γ)
    (x : Cmd.{u,p,e,r,err,q} rt ops (Exits.terminal rc entry.height lib) ι entry.slots entry.pl d watch false) :
    (slots : Nat) × Monitored.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc) watch ι := by
  let body := x.block.attach (es := lib) (Exits.terminalLabels rc entry.height)
  let slots := x.slots
  let gas := x.block.gas
  let f := input.code.before (entry.code.before body)
  let cap := plus (some (input.gas + entry.gas)) gas
  have setup : ∀ {code}, assemble f = some code → ∀ cd {sent w}, rt.Refines sent cd w →
      Nonempty (Entry rt input entry (Exits.terminal rc entry.height lib) x.block code cd sent w) := by
    intro code asm cd sent w ref
    obtain ⟨_,load,rest⟩ := Placed.before (assemble_placed asm)
    obtain ⟨_,saveAt,bodyAt⟩ := Placed.before rest
    obtain ⟨_,a,bodyAt,hits,supply,adj⟩ := Block.attached bodyAt
    have enter := input.sound cd w load
    obtain ⟨u,s,hs,write,held,pr,stable⟩ :=
      entry.sound cd (rt.Allowed sent) w (input.read cd) (StackRanged.nil.reachesIn enter)
    obtain ⟨_,le,spill⟩ := write saveAt
    obtain ⟨ref',ch⟩ := safe.preserve ref stable (fun a ha => pr a (.inl ha))
    exact ⟨⟨_,_,a,s,u,_,hs,bodyAt,hits,supply,adj,held,Keeps.save pr,ref',ch,
      Nat.add_le_add_left le _,(enter.mono fun _ h => h.elim).trans spill⟩⟩
  have start : ∀ {code}, assemble f = some code → ∀ cd {sent out w data}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
      d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent out →
      rt.Refines sent cd w → good rt data out →
      ∃ dst, changes rt cd sent w dst out ∧ Keeps 0 (maxNat entry.slots slots) w dst ∧
        Finishes cd code (rt.Allowed sent) ⟨0,[],w⟩ cap
          (match out with | .inl _ => .abort data | .inr (z,_) => .ret (encodeReturns rc z)) dst := by
    intro code asm cd sent out w data Q tot v path ref clean
    obtain ⟨e⟩ := setup asm cd ref
    obtain ⟨dst,change,keep,done⟩ := (x.sound e.height _ v).run path e.refines clean e.located
      (StackRanged.nil.reachesIn e.run)
      (a := e.labels) e.placed e.hits e.supply e.adjacent
    refine ⟨dst,changes.trans e.change change,
      (e.keeps.widen (Nat.le_refl _) (maxL _ _)).trans
        (keep.widen (Nat.zero_le _) (maxR _ _)),
      Finishes.step e.run e.bound ?_⟩
    cases out with
    | inl => exact done
    | inr v =>
      dsimp only [result] at done
      rw [Exits.terminal_exit] at done
      exact done
  refine ⟨maxNat entry.slots slots, ⟨f,cap,maxNat entry.slots slots,?_,?_,?_⟩,?_⟩
  · intro code asm cd sent z sent' w Q tot v path ref
    obtain ⟨dst,ch,kept,g,le,ends⟩ := start asm cd (data := []) v path ref True.intro
    exact ⟨g,dst,le,ends,ch.1,ch.2,kept.high⟩
  · intro code asm cd sent e data w Q tot v path clean ref
    obtain ⟨_,_,_,done⟩ := start asm cd (data := data) v path ref clean
    exact done
  · intro code asm cd sent w Q tot v ref k timeout
    obtain ⟨e⟩ := setup asm cd ref
    exact Spends.before e.run <|
      ((x.sound e.height _ v).progress timeout e.refines e.located (StackRanged.nil.reachesIn e.run)
        (a := e.labels) e.placed e.hits e.supply e.adjacent).mono
        (rt.allowedMono e.change)

  · intro code asm cd sent err w Q tot v path mark ref
    obtain ⟨e⟩ := setup asm cd ref
    exact AtForbidden.before e.run <|
      ((x.sound e.height _ v).trap path mark e.refines e.located (StackRanged.nil.reachesIn e.run)
        (a := e.labels) e.placed e.hits e.supply e.adjacent).mono
        (rt.allowedMono e.change)

def lower (compiler : PureCompiler (L := L) ops) (effects : Observers (rt.protect 64) watch)
    (safe : SpillSafe rt 64) (limit : Nat) (w : Fin 32) (input : Input Γ)
    (ι : Thin X Δ) (d : Command L Γ X) (rc : All ReturnCode Δ)
    (lib : Calls.Library (rt.protect 64) watch := .empty) :
    Checked ((slots : Nat) ×
      Monitored.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc) watch ι) := do
  let attempt := fun (win : Window Γ) (budget : Nat) =>
    (placeCommand [] compiler w (Exits.terminal rc win.height lib.entries) ι
      (.pinned ⟨effects,lib.resolve⟩ safe budget win.slots win.pl) d false fun x => .done (.ok x)).run
  let evacuate := fun (_ : Unit) => do
    let full ← checked [] .spillLimit (window 0 Γ)
    let plan ← attempt full 0
    return close (lib := lib.entries) safe input rc full plan
  let win ← checked [] .spillLimit (window (limit - 2) Γ)
  match attempt win limit with
  | .error _ => evacuate ()
  | .ok plan =>
    let peak := plan.block.body.maxStack
    if peak ≤ limit then return close (lib := lib.entries) safe input rc win plan
    -- Reserve the measured temporary depth once, keeping whole bindings.
    let smaller ← checked [] .spillLimit (window (win.height - (peak - limit)) Γ)
    match attempt smaller (limit - (peak - limit)) with
    | .ok x => if x.block.body.maxStack ≤ limit then return close (lib := lib.entries) safe input rc smaller x
               else evacuate ()
    | .error _ => evacuate ()

end Spill

/-- A monitored entry has the same placement policy and memory guarantee
as an ordinary entry. The watch predicate is erased. -/
def compilePlacedWatchingIn (compiler : PureCompiler (L := L) ops) (effects : Observers (rt.protect 64) watch)
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (ι : Thin X Δ) (d : Command L Γ X) (rc : All ReturnCode Δ)
    (lib : Calls.Library (rt.protect 64) watch := .empty) :
    Checked ((slots : Nat) ×
      Monitored.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc) watch ι) :=
  let spilled := fun (_ : Unit) => Spill.lower compiler effects safe (min stackLimit 16) w input ι d rc lib
  match compileWatchingIn.{u,p,e,r,err,q} compiler effects w input ι d rc lib with
  | .ok p => if p.fragment.maxStack ≤ stackLimit then .ok ⟨0,p⟩ else spilled ()
  | .error _ => spilled ()

def compilePlacedWatching (compiler : PureCompiler (L := L) ops) (effects : Observers (rt.protect 64) watch)
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (d : Command L Γ Δ) (rc : All ReturnCode Δ)
    (lib : Calls.Library (rt.protect 64) watch := .empty) :
    Checked ((slots : Nat) ×
      Monitored.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc) watch) :=
  compilePlacedWatchingIn compiler effects safe stackLimit w input (.id _) d rc lib

/-- The memory footprint is part of the returned certificate. Use the
protected runtime's Change projection to recover the pointwise frame
above the last reserved byte, including in the stack-only case. -/
def compilePlacedExceptIn (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (ι : Thin X Δ) (d : Command L Γ X) (rc : All ReturnCode Δ)
    (lib : Calls.Library (rt.protect 64) (fun _ => False) := .empty) :
    Checked ((slots : Nat) ×
      StateProgram.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc) ι) :=
  (compilePlacedWatchingIn compiler effects.unwatched safe stackLimit w input ι d rc lib).map
    fun p => ⟨p.1,p.2.toStateProgram⟩

def compilePlacedExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (d : Command L Γ Δ) (rc : All ReturnCode Δ)
    (lib : Calls.Library (rt.protect 64) (fun _ => False) := .empty) :
    Checked ((slots : Nat) ×
      StateProgram.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc)) :=
  compilePlacedExceptIn compiler effects safe stackLimit w input (.id _) d rc lib

def compilePlaced (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (d : Command L Γ Δ) (rc : All ReturnCode Δ)
    (lib : Calls.Library (rt.protect 64) (fun _ => False) := .empty) :
    Option ((slots : Nat) ×
      StateProgram.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d (encodeReturns rc)) :=
  (compilePlacedExcept compiler effects safe stackLimit w input d rc lib).toOption

/-- Standard word-returning ABI. The slot count remains available even
when the client needs only the original runtime's framing theorem. -/
def compileSpillingExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) := do
  let ⟨slots,p⟩ ← compilePlacedExcept compiler effects safe stackLimit w input d (.word,⟨⟩)
  return ⟨p.fragment,p.gas,slots,by
    intro code asm cd sent z sent' w Q tot v path ref
    obtain ⟨g,dst,le,ends,valid,ch,_⟩ := p.sound asm cd v path ref
    exact ⟨g,dst,le,ends,valid,ch⟩,p.abort,p.progress⟩

def compileSpilling (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  (compileSpillingExcept compiler effects safe stackLimit w input d).toOption

end Sonatina.Typed.Lower
