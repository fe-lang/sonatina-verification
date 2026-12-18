import Backend.Evm.Lower.SpillControl
import Backend.Evm.Lower.SpillRequest
import Backend.Evm.Lower.Bind
import Backend.Evm.Lower.Window
import Backend.Evm.Lower.Mixed

/-!
# Choosing a physical environment

The stack path uses the existing rotation, duplication and release rules.
The memory path uses a monotone frontier along each scope. Alternative arms,
a completed join body and successive iterations can reuse dead local slots.
The same block assembler and external ABI serve both policies.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
    {ex : Exits 0 Δ} {n : Nat}

namespace Spill

private def cut {pl : Slots Θ} {p : Producer L A Γ} (c : Cover Γ Γ₁ Θ)
    {k : Consumer L A Γ₁ X} (safe : SpillSafe rt 64) (arg : Read ops p (c.split pl).1 0)
    (tail : Take rt ops ex ι n (c.split pl).2 k) : Cmd rt ops ex ι n pl (.cut p c k) :=
  ⟨tail.slots,tail.block.before arg.code arg.gas,by
    intro ρ sent Q tot v
    cases v with
    | cut sub => exact Sim.feed (c := c) safe arg (tail.sound _ _ sub)⟩

set_option backward.match.sparseCases false in
mutual
  def consumer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler (rt.protect 64)) (safe : SpillSafe rt 64) (w : Fin 32) (limit : Nat) :
      {A : Ty L.Base} → {X Γ Δ : Ctx L.Base} → (ex : Exits 0 Δ) → (ι : Thin X Δ) → (n : Nat) →
      (pl : Slots Γ) → (k : Consumer L A Γ X) → Bool →
      (Take.{u,p,e,r,err,q} rt ops ex ι n pl k → Search α) → Search α
    | _, _, _, _, ex, ι, n, _, .covar, adj, done =>
      resume path .stackReach (fun x => done ⟨n,x.block,by
        intro ρ a sent Q tot _
        refine ⟨?_,fun timeout => by cases timeout⟩
        intro cd out st data path ref _ _ _ t code pc stop placed hits next
        cases path.down.down
        have run := x.sound [] rfl a cd t st (rt.Allowed sent) placed hits next
        rw [nilR,← Thin.injectExit_here ι] at run
        exact ⟨st,⟨ref,rt.refl⟩,Keeps.refl _ _ _,run⟩⟩)
        (transfer w ex (ι.embed .here) adj)
    | _, _, _, _, _, _, n, _, .absurd, _, done =>
      .more fun _ => done ⟨n,⟨[],none,revertCode,some 4⟩,by
        intro ρ a; exact PEmpty.elim a⟩
    | _, _, _, _, ex, ι, n, pl, .loop k, _, done => .more fun _ =>
      consumer (.loop :: path) compiler effects safe w limit (ex.pin pl) (.keep ι) n pl k false fun x =>
        resume path .exitHeightMismatch done (iterate x)
    | .tensor A B, _, Γ, _, ex, ι, n, pl, .splitBoth d, adj, done => .more fun _ =>
      command (.split :: path) compiler effects safe w limit ex ι (n + width (.tensor A B)) (fields (A := A) (B := B) n (.keep (.keep .nil)) pl) d adj
        fun x => resume path .spillLimit done (unpack (A := A) (B := B) safe (.keep (.keep .nil)) x)
    | .tensor A B, _, Γ, _, ex, ι, n, pl, .splitFst d, adj, done => .more fun _ =>
      command (.split :: path) compiler effects safe w limit ex ι (n + width (.tensor A B)) (fields (A := A) (B := B) n (.keep (.skip .nil)) pl) d adj
        fun x => resume path .spillLimit done (unpack (A := A) (B := B) safe (.keep (.skip .nil)) x)
    | .tensor A B, _, Γ, _, ex, ι, n, pl, .splitSnd d, adj, done => .more fun _ =>
      command (.split :: path) compiler effects safe w limit ex ι (n + width (.tensor A B)) (fields (A := A) (B := B) n (.skip (.keep .nil)) pl) d adj
        fun x => resume path .spillLimit done (unpack (A := A) (B := B) safe (.skip (.keep .nil)) x)
    | A, _, Γ, _, ex, ι, n, pl, .muTilde d, adj, done => .more fun _ =>
      let fallback := fun (_ : Unit) => command (.muTilde :: path) compiler effects safe w limit (Γ := A :: Γ)
        ex ι (n + width A) (n,pl) d adj fun x => resume path .spillLimit done (receive safe x)
      if width A ≤ limit then
        match (mixed.{u,p,e,r,err,q} compiler safe w ex n limit adj (Γ := A :: Γ) ι (0 + width A)
            (.onStack 0,Slots.place pl) d fun x => .done (.ok x)).run with
        | .ok x => if x.block.body.maxStack ≤ limit then done (takeMixed x) else fallback ()
        | .error _ => fallback ()
      else fallback ()
    | _, _, _, _, ex, ι, n, pl, .drop d, adj, done => .more fun _ =>
      command (.drop :: path) compiler effects safe w limit ex ι n pl d adj fun x => resume path .stackReach done (discard x)
    | _, _, _, _, ex, ι, n, pl, .caseSum l c u r, adj, done => .more fun _ =>
      consumer (.caseLeft :: path) compiler effects safe w limit ex (u.thinLeft.comp ι) n (c.split pl).1 l false fun x => .more fun _ =>
        consumer (.caseRight :: path) compiler effects safe w limit ex (u.thinRight.comp ι) n (c.split pl).2 r adj fun y =>
          resumeChecked done (choice path u w c x y)

  def command {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler (rt.protect 64)) (safe : SpillSafe rt 64) (w : Fin 32) (limit : Nat) :
      {X Γ Δ : Ctx L.Base} → (ex : Exits 0 Δ) → (ι : Thin X Δ) → (n : Nat) → (pl : Slots Γ) →
      (d : Command L Γ X) → Bool →
      (Cmd.{u,p,e,r,err,q} rt ops ex ι n pl d → Search α) → Search α
    | _, _, _, ex, ι, n, pl, .cut (A := .tensor A B) .var c (.splitBoth d), adj, done => .more fun _ =>
      command (.split :: .cut :: path) compiler effects safe w limit ex ι n (fields (A := A) (B := B) (c.split pl).1.1 (.keep (.keep .nil)) (c.split pl).2) d adj
        fun x => .more fun _ => done (aliasSplit c (.keep (.keep .nil)) x)
    | _, _, _, ex, ι, n, pl, .cut (A := .tensor A B) .var c (.splitFst d), adj, done => .more fun _ =>
      command (.split :: .cut :: path) compiler effects safe w limit ex ι n (fields (A := A) (B := B) (c.split pl).1.1 (.keep (.skip .nil)) (c.split pl).2) d adj
        fun x => .more fun _ => done (aliasSplit c (.keep (.skip .nil)) x)
    | _, _, _, ex, ι, n, pl, .cut (A := .tensor A B) .var c (.splitSnd d), adj, done => .more fun _ =>
      command (.split :: .cut :: path) compiler effects safe w limit ex ι n (fields (A := A) (B := B) (c.split pl).1.1 (.skip (.keep .nil)) (c.split pl).2) d adj
        fun x => .more fun _ => done (aliasSplit c (.skip (.keep .nil)) x)
    | _, _, _, ex, ι, n, pl, .cut (A := A) (Γ₂ := Γ₁) .var c (.muTilde d), adj, done => .more fun _ =>
      command (.muTilde :: .cut :: path) compiler effects safe w limit (Γ := A :: Γ₁) ex ι n ((c.split pl).1.1,(c.split pl).2) d adj
        fun x => .more fun _ => done (aliasLet c x)
    | _, _, _, ex, ι, n, pl, .cut .var c (.drop d), adj, done => .more fun _ =>
      command (.drop :: .cut :: path) compiler effects safe w limit ex ι n (c.split pl).2 d adj
        fun x => .more fun _ => done (aliasDrop c x)
    | _, _, _, ex, ι, n, pl, .cut p c k, adj, done => .more fun _ =>
      consumer (.cut :: path) compiler effects safe w limit ex ι n (c.split pl).2 k adj fun target => .more fun _ =>
        readProducer path compiler p (c.split pl).1 0 fun x => .more fun _ => done (cut c safe x target)
    | _, _, _, ex, ι, n, pl, .join d c u k, adj, done => .more fun _ =>
      command (.joinLeft :: path) compiler effects safe w limit (ex.pin (c.split pl).2)
          (.keep (u.thinLeft.comp ι)) n (c.split pl).1 d true fun x => .more fun _ =>
        consumer (.joinRight :: path) compiler effects safe w limit ex (u.thinRight.comp ι) n (c.split pl).2 k adj
          fun y => resume path .exitHeightMismatch done (joinCut u c x y)
    | _, _, _, ex, ι, n, pl, .perform op p c k, adj, done =>
      match effects op 0 with
      | none => reject path .unsupportedEffectOp
      | some u => .more fun _ => readProducer path compiler p (c.split pl).1 0 fun arg =>
        request (c := c) safe arg u (consumer (.perform :: path) compiler effects safe w limit ex ι n (c.split pl).2 k adj) done
end

private def resident {pl : Slots Γ} {d : Command L Γ X} (x : Cmd rt ops ex ι n pl d) :
    Mixed rt ops ex ι n 0 (Slots.place pl) d :=
  ⟨x.slots,x.block,by
    intro ρ sent Q tot v s hs
    cases List.length_eq_zero_iff.mp hs
    refine ⟨?_,?_⟩
    · intro cd out st data run ref ok held
      exact (x.sound _ v).run run ref ok held.slots
    · intro cd st k timeout ref held
      exact (x.sound _ v).progress timeout ref held.slots⟩

private def close {ι : Thin X [A]} {d : Command L Γ X} (safe : SpillSafe rt 64)
    (input : Input Γ) (rc : ReturnCode A)
    (entry : Window Γ)
    (x : Mixed.{u,p,e,r,err,q} rt ops (.last rc) ι entry.slots entry.height entry.pl d) :
    Option ((slots : Nat) ×
      StateProgramIn.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input ι d rc.encode) := by
  rcases x with ⟨slots,⟨live,fall,body,gas⟩,sound⟩
  cases live with
  | cons => exact none
  | nil =>
    cases fall with
    | some => exact none
    | none =>
      let f := input.code.before (entry.code.before body)
      let cap := plus (some input.gas) (plus (some entry.gas) gas)
      have start : ∀ {code}, assemble f = some code → ∀ cd {sent out w data}
          {Q : Relational.Out R E (ExitVal V [A]) → Type q} {tot : Bool},
          Command.VerifyIn ops rt.spec tot ι Q d (input.read cd) sent →
          d.evalIn (ElgotModel.rel rt.machine ops) ι (input.read cd) sent out →
          rt.Refines sent cd w → good rt data out →
          ∃ dst, changes rt cd sent w dst out ∧ Keeps 0 (maxNat entry.slots slots) w dst ∧
            Finishes cd code (rt.Allowed sent) ⟨0,[],w⟩ cap
              (result (.last rc) [] (fun _ => (0,0)) data out) dst := by
        intro code asm cd sent out w data Q tot v path ref clean
        obtain ⟨_,load,rest⟩ := Placed.before (assemble_placed asm)
        obtain ⟨_,saveAt,bodyAt⟩ := Placed.before rest
        have enter := input.sound cd w load
        obtain ⟨u,s,hs,write,held,pr,stable⟩ :=
          entry.sound cd (rt.Allowed sent) w (input.read cd) (StackRanged.nil.reachesIn enter)
        obtain ⟨_,le,spill⟩ := write saveAt
        obtain ⟨ref',ch⟩ := safe.preserve ref stable (fun a ha => pr a (.inl ha))
        obtain ⟨dst,change,keep,done⟩ := (sound _ v hs).run path ref' clean held
          ((StackRanged.nil.reachesIn enter).reachesIn spill)
          (a := fun _ => (0,0)) bodyAt True.intro (fun h => False.elim (h rfl))
        exact ⟨dst,changes.trans ch change,
          ((Keeps.save pr).widen (Nat.le_refl _) (maxL _ _)).trans
            (keep.widen (Nat.zero_le _) (maxR _ _)),
          Finishes.prepend (enter.mono fun _ h => h.elim) (Finishes.step spill le done)⟩
      refine some ⟨maxNat entry.slots slots, f, cap, maxNat entry.slots slots, ?_, ?_, ?_⟩
      · intro code asm cd sent z sent' w Q tot v path ref
        obtain ⟨dst,ch,kept,g,le,ends⟩ := start asm cd (data := []) v path ref True.intro
        exact ⟨g,dst,le,ends,ch.1,ch.2,kept.high⟩
      · intro code asm cd sent e data w Q tot v path clean ref
        obtain ⟨_,_,_,done⟩ := start asm cd (data := data) v path ref clean
        exact done
      · intro code asm cd sent w Q tot v ref k timeout
        obtain ⟨_,load,rest⟩ := Placed.before (assemble_placed asm)
        obtain ⟨_,saveAt,bodyAt⟩ := Placed.before rest
        have enter := input.sound cd w load
        obtain ⟨u,s,hs,write,held,pr,stable⟩ :=
          entry.sound cd (rt.Allowed sent) w (input.read cd) (StackRanged.nil.reachesIn enter)
        obtain ⟨_,le,spill⟩ := write saveAt
        obtain ⟨ref',ch⟩ := safe.preserve ref stable (fun a ha => pr a (.inl ha))
        exact Spends.before (enter.mono fun _ no => no.elim) (Spends.before spill <|
          ((sound _ v hs).progress timeout ref' held ((StackRanged.nil.reachesIn enter).reachesIn spill)
            (a := fun _ => (0,0)) bodyAt True.intro (fun h => False.elim (h rfl))).mono
            (rt.allowedMono ch))

def lower (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (limit : Nat) (w : Fin 32) (input : Input Γ)
    (ι : Thin X [A]) (d : Command L Γ X) (rc : ReturnCode A) :
    Checked ((slots : Nat) ×
      StateProgramIn.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input ι d rc.encode) := do
  let fallback := fun (_ : Unit) => do
    let x ← (command [] compiler effects safe w limit (.last rc) ι (ctxWidth Γ)
      (Slots.fresh 0 Γ) d false (fun x => .done (.ok x))).run
    let z ← checked [] .spillLimit (Window.evacuate Γ)
    let plan : Mixed rt ops (.last rc) ι z.val.slots z.val.height z.val.pl d := by
      rw [z.property.1,z.property.2.1,z.property.2.2]
      exact resident x
    checked [] .danglingImport (close safe input rc z.val plan)
  let attempt := fun (win : Window Γ) =>
    (mixed compiler safe w (.last rc) win.slots limit false ι win.height win.pl d
      (fun x => .done (.ok x))).run
  let win ← checked [] .spillLimit (window (limit - 2) Γ)
  match attempt win with
  | .error _ => fallback ()
  | .ok plan =>
    let peak := plan.block.body.maxStack
    if peak ≤ limit then checked [] .danglingImport (close safe input rc win plan)
    else
      -- Reserve the measured temporary depth once, keeping whole bindings.
      let smaller ← checked [] .spillLimit (window (win.height - (peak - limit)) Γ)
      match attempt smaller with
      | .ok x => if x.block.body.maxStack ≤ limit then checked [] .danglingImport (close safe input rc smaller x) else fallback ()
      | .error _ => fallback ()

end Spill

/-- The memory footprint is part of the returned certificate. Use the
protected runtime's Change projection to recover the pointwise frame
above the last reserved byte, including in the stack-only case. -/
def compilePlacedExceptIn (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (ι : Thin X [A]) (d : Command L Γ X) (rc : ReturnCode A) :
    Checked ((slots : Nat) ×
      StateProgramIn.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input ι d rc.encode) :=
  let spilled := fun (_ : Unit) => Spill.lower compiler effects safe (min stackLimit 16) w input ι d rc
  match compileToExceptIn.{u,p,e,r,err,q} compiler effects w input ι d rc with
  | .ok p => if p.fragment.maxStack ≤ stackLimit then .ok ⟨0,p⟩ else spilled ()
  | .error _ => spilled ()

def compilePlacedExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (d : Command L Γ [A]) (rc : ReturnCode A) :
    Checked ((slots : Nat) ×
      StateProgram.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d rc.encode) :=
  compilePlacedExceptIn compiler effects safe stackLimit w input (.id _) d rc

def compilePlaced (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    (d : Command L Γ [A]) (rc : ReturnCode A) :
    Option ((slots : Nat) ×
      StateProgram.{u,p,e,r,err,q} (rt.protect (addr slots)) ops input d rc.encode) :=
  (compilePlacedExcept compiler effects safe stackLimit w input d rc).toOption

/-- Standard word-returning ABI. The slot count remains available even
when the client needs only the original runtime's framing theorem. -/
def compileSpillingExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler (rt.protect 64))
    (safe : SpillSafe rt 64) (stackLimit : Nat) (w : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) :
    Checked (StateProgram.{u,p,e,r,err,q} rt ops input d) := do
  let ⟨slots,p⟩ ← compilePlacedExcept compiler effects safe stackLimit w input d .word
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
