import Backend.Evm.Lower.Rules

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ad : Bool} {watch : E → Prop} {ex : Exits h Δ}
section
variable {p : Producer L A Γ} {w : Cover Γ Γ₁ Θ} {op : L.Eff A B}

/-- A monitored stop has a concrete prefix ending at a valid SSTORE or LOG.
The execution policy governs every earlier operation. -/
def Detects (rt : Runtime L R E) (watch : E → Prop) (op : L.Eff A B)
    (h : Nat) {post : Option Nat} (body : Fragment (h + width A) post ⟨[],[]⟩) : Prop :=
  ∀ cd x {sent e w}, rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = .inl e → watch e → rt.Refines sent cd w →
    ∀ s : List Nat, s.length = h → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
      AtForbidden cd code (rt.Allowed sent) ⟨pc, enc A x ++ s, w⟩

def cut {k : Consumer L A Γ₁ X} (arg : Feed ops p w h) (c : TakenIn rt ops ex ι k watch ad) :
    LoweredIn rt ops ex ι (.cut p w k) watch ad :=
  ⟨c.block.before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    cases v with
    | cut sub =>
      exact Implements.prepend (c.sound hf _ _ sub) (fun cd => arg.sound cd hf ρ)⟩

/-- Lift returning effect contracts to include the physical frame's
preservation invariant. Both compact and pinned placements use the same
proof of request, reply, timeout, and forbidden-access propagation. -/
def FrameRule.protect (frame : FrameRule) (rt : Runtime L R E) : Runtime L R E :=
  { rt with
    Change := fun s t w dst => rt.Change s t w dst ∧ frame.keeps w dst
    allowedMono := fun h => rt.allowedMono h.1
    refl := ⟨rt.refl,frame.refl _⟩
    trans := fun h g => ⟨rt.trans h.1 g.1,frame.trans h.2 g.2⟩ }

/-- A request starts in the caller's physical layout. The operand may
still have to be evaluated above a return address. -/
structure RequestState {S : Type u} (A : Ty S) where
  input : List Nat
  suffix : List Nat
  value : Val V A

/-- The request may be a closed primitive or a call with an entry port.
Once linked, both have the same three observations at the boundary. -/
structure Action (rt : Runtime L R E) (op : L.Eff A B) (watch : E → Prop)
    (frame : FrameRule) (ex : Exits h Δ) {i j : Nat} (arg : RequestState A)
    (tail : Block (i+width B) ex.ports ad) (block : Block j ex.ports ad)
    (gas : Option Nat) where
  atSite : List Opcode → Nat → Nat → Prop
  bound : block.gas = plus gas tail.gas
  split : ∀ {code pc stop} {a : Labels ex.ports},
    Placed block.body code pc stop (project block.live a) →
    Hits code block.live a → ex.supplied code a → (block.falls ≠ none → firstPC a = stop) →
    ∃ mid, atSite code pc mid ∧ Placed tail.body code mid stop (project tail.live a) ∧
      Hits code tail.live a ∧ (tail.falls ≠ none → firstPC a = stop)
  success : ∀ cd {sent y mid w}, rt.spec.Pre (⟨op,arg.value⟩,sent) →
    rt.machine (⟨op,arg.value⟩,sent) = .inr (y,mid) → rt.Refines sent cd w →
    frame.holds w → ∀ {code pc stop}, atSite code pc stop →
    ∃ dst, rt.Refines mid cd dst ∧ (frame.protect rt).Change sent mid w dst ∧
      ∃ g, Within gas g ∧ Machine.ReachesIn cd code (rt.Allowed sent)
        ⟨pc, arg.input, w⟩ g ⟨stop, enc B y ++ arg.suffix, dst⟩
  abort : ∀ cd {sent e data w}, rt.spec.Pre (⟨op,arg.value⟩,sent) →
    rt.machine (⟨op,arg.value⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
    frame.holds w → ∀ {code pc stop}, atSite code pc stop →
      ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
        ⟨pc, arg.input, w⟩ g (.reverted data)
  detect : ∀ cd {sent e w}, rt.spec.Pre (⟨op,arg.value⟩,sent) →
    rt.machine (⟨op,arg.value⟩,sent) = .inl e → watch e → rt.Refines sent cd w →
    frame.holds w → ∀ {code pc stop}, atSite code pc stop →
      AtForbidden cd code (rt.Allowed sent) ⟨pc, arg.input, w⟩

theorem Implements.dispatch {frame : FrameRule} {i j : Nat} {arg : RequestState A} {sent : R}
    {tail : Block (i+width B) ex.ports ad} {block : Block j ex.ports ad}
    {gas : Option Nat} {k : Consumer L B Γ₁ X} {ρ : Env V Γ₁}
    (pre : rt.spec.Pre (⟨op,arg.value⟩,sent))
    (action : Action rt op watch frame ex arg tail block gas)
    (next : ∀ y mid, rt.spec.Post (⟨op,arg.value⟩,sent) pre (.inr (y,mid)) →
      Implements rt ex F tail (enc B y ++ arg.suffix) mid
        (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ y)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ y) (bodyDepth k) watch frame) :
    Implements rt ex F block arg.input sent
      (fun sent => Relational.resume (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (rt.machine (⟨op,arg.value⟩,sent)))
      (Fuel.request (X := Val V B) (fun sent => rt.machine (⟨op,arg.value⟩,sent))
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ)) (bodyDepth k) watch frame := by
  refine ⟨?_,?_,?_⟩
  · intro cd out st data run ref ok held range a code pc stop placed hits supply adj
    have post := rt.ev (⟨op,arg.value⟩,sent) pre
    cases step : rt.machine (⟨op,arg.value⟩,sent) with
    | inl err =>
      rw [step] at run
      cases run.down.down
      obtain ⟨_,requestAt,_,_,_⟩ := action.split placed hits supply adj
      obtain ⟨g,le,run⟩ := action.abort cd pre step ok ref held requestAt
      exact ⟨st,True.intro,frame.refl _,g,(action.bound.symm ▸ skipBound (y := tail.gas) le : Within block.gas g),run⟩
    | inr pair =>
      obtain ⟨y,mid⟩ := pair
      rw [step] at run post
      obtain ⟨_,requestAt,tailAt,hits,adj⟩ := action.split placed hits supply adj
      obtain ⟨world,valid,⟨first,mem⟩,path⟩ := action.success cd pre step ref held requestAt
      obtain ⟨g,le,exec⟩ := path
      obtain ⟨dst,last,slots,done⟩ := (next y mid post).run
        run valid ok (frame.carry held mem) (frame.step range exec) tailAt hits supply adj
      exact ⟨dst,changes.trans first last,frame.trans mem slots,
        action.bound.symm ▸ Finishes.step exec le (done.mono (rt.allowedMono first))⟩
  · intro cd st k' timeout ref held range a code pc stop placed hits supply adj
    change Fuel.resume _ (rt.machine (⟨op,arg.value⟩,sent)) _ = none at timeout
    have post := rt.ev (⟨op,arg.value⟩,sent) pre
    cases step : rt.machine (⟨op,arg.value⟩,sent) with
    | inl err => rw [step] at timeout; contradiction
    | inr pair =>
      obtain ⟨y,mid⟩ := pair
      rw [step] at timeout post
      obtain ⟨_,requestAt,tailAt,hits,adj⟩ := action.split placed hits supply adj
      obtain ⟨world,valid,⟨first,mem⟩,path⟩ := action.success cd pre step ref held requestAt
      obtain ⟨_,_,exec⟩ := path
      exact Spends.before exec (((next y mid post).progress timeout valid
        (frame.carry held mem) (frame.step range exec) tailAt hits supply adj).mono (rt.allowedMono first))
  · intro cd st e path mark ref held range a code pc stop placed hits supply adj
    obtain ⟨_,requestAt,tailAt,hits,adj⟩ := action.split placed hits supply adj
    cases step : rt.machine (⟨op,arg.value⟩,sent) with
    | inl err =>
      rw [step] at path
      cases path.down.down
      exact action.detect cd pre step mark ref held requestAt
    | inr pair =>
      obtain ⟨y,mid⟩ := pair
      have post := rt.ev (⟨op,arg.value⟩,sent) pre
      rw [step] at path post
      obtain ⟨world,valid,⟨first,mem⟩,run⟩ := action.success cd pre step ref held requestAt
      obtain ⟨_,_,go⟩ := run
      exact AtForbidden.before go (((next y mid post).trap path mark valid
        (frame.carry held mem)
        (frame.step range go) tailAt hits supply adj).mono (rt.allowedMono first))

theorem Implements.reply {frame : FrameRule} {i : Nat} {x : Val V A} {sent : R}
    {tail : Block (i+width B) ex.ports ad} {body : Closed (i+width A) (i+width B)}
    {gas : Option Nat} {k : Consumer L B Γ₁ X} {ρ : Env V Γ₁}
    (hs : s.length = i) (pre : rt.spec.Pre (⟨op,x⟩,sent))
    (sound : Returns (frame.protect rt) op i body gas)
    (stops : Stops rt op i body gas)
    (detect : Detects rt watch op i body)
    (next : ∀ y mid, rt.spec.Post (⟨op,x⟩,sent) pre (.inr (y,mid)) →
      Implements rt ex F tail (enc B y ++ s) mid
        (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ y)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ y) (bodyDepth k) watch frame) :
    Implements rt ex F (tail.before body gas) (enc A x ++ s) sent
      (fun sent => Relational.resume (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (rt.machine (⟨op,x⟩,sent)))
      (Fuel.request (X := Val V B) (fun sent => rt.machine (⟨op,x⟩,sent))
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ)) (bodyDepth k) watch frame := by
  refine Implements.dispatch (ops := ops) (ι := ι) (k := k) (ρ := ρ) (arg := ⟨enc A x ++ s,s,x⟩) pre
    (gas := gas) ⟨fun code pc stop => Placed body code pc stop ⟨⟩,rfl,?_,?_,?_,?_⟩ next
  · intro code pc stop a p hits _ adj
    obtain ⟨mid,first,last⟩ := p.before
    exact ⟨mid,first,last,hits,adj⟩
  · intro cd sent y mid w pre step ref _ code pc stop p
    obtain ⟨world,valid,ch,run⟩ := sound cd x pre step ref
    exact ⟨world,valid,ch,run s hs p⟩
  · intro cd sent e data w pre step clean ref _
    exact stops cd x pre step clean ref s hs
  · intro cd sent e w pre step mark ref _
    exact detect cd x pre step mark ref s hs

theorem Implements.abort {frame : FrameRule} {i : Nat} {x : Val V A} {sent : R}
    {op : L.Eff A .zero} {body : Fragment (i + width A) none ⟨[],[]⟩}
    {gas : Option Nat} {k : Consumer L .zero Γ₁ X} {ρ : Env V Γ₁}
    (hs : s.length = i) (pre : rt.spec.Pre (⟨op,x⟩,sent))
    (detect : Detects rt watch op i body)
    (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
      rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
      ∀ (s : List Nat), s.length = i → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
        ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
          ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
    Implements rt ex F (Block.halt (adj := ad) body gas) (enc A x ++ s) sent
      (fun sent => Relational.resume (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (rt.machine (⟨op,x⟩,sent)))
      (Fuel.request (fun sent => rt.machine (⟨op,x⟩,sent))
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ)) (bodyDepth k) watch frame := by
  refine ⟨?_,?_,?_⟩
  · intro cd out st data run ref ok _ _ _ code pc stop placed _ _ _
    cases step : rt.machine (⟨op,x⟩,sent) with
    | inr pair => exact PEmpty.elim pair.1
    | inl e =>
      rw [step] at run
      cases run.down.down
      have done := sound cd x pre step ok ref s hs placed
      exact ⟨st,True.intro,frame.refl _,done⟩
  · intro cd st i timeout
    change Fuel.resume _ (rt.machine (⟨op,x⟩,sent)) _ = none at timeout
    cases step : rt.machine (⟨op,x⟩,sent) with
    | inl err => rw [step] at timeout; contradiction
    | inr pair => exact PEmpty.elim pair.1
  · intro cd st e path mark ref _ _ _ code pc stop placed _ _ _
    cases step : rt.machine (⟨op,x⟩,sent) with
    | inl err =>
      rw [step] at path
      cases path.down.down
      exact detect cd x pre step mark ref s hs placed
    | inr pair => exact PEmpty.elim pair.1

def returning {k : Consumer L B Γ₁ X} (arg : Feed ops p w h)
    (code : Closed (height h Γ₁ + width A) (height h Γ₁ + width B)) (gas : Option Nat)
    (sound : Returns rt op (height h Γ₁) code gas)
    (stops : Stops rt op (height h Γ₁) code gas)
    (detect : Detects rt watch op (height h Γ₁) code)
    (c : TakenIn rt ops ex ι k watch ad) : LoweredIn rt ops ex ι (.perform op p w k) watch ad :=
  ⟨(c.block.before code gas).before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | perform pre _ next =>
      refine Implements.reply (k := k) (ops := ops) (ι := ι) (ρ := (w.split ρ).2)
        (heightLen hf (w.split ρ).2) pre ?_ stops detect (fun y mid h => c.sound hf _ y (next y mid h))
      intro cd x sent y mid w pre step ref
      obtain ⟨dst,valid,ch,run⟩ := sound cd x pre step ref
      exact ⟨dst,valid,⟨ch,True.intro⟩,run⟩⟩

def aborting {op : L.Eff A .zero} {k : Consumer L .zero Γ₁ X} (arg : Feed ops p w h)
    (body : Fragment (height h Γ₁ + width A) none ⟨[],[]⟩) (gas : Option Nat)
    (detect : Detects rt watch op (height h Γ₁) body)
    (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
      rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
      ∀ (s : List Nat), s.length = height h Γ₁ → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
        ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
          ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
    LoweredIn rt ops ex ι (.perform op p w k) watch ad :=
  ⟨Block.before arg.code arg.gas (Block.halt body gas),by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | perform pre _ _ =>
      exact Implements.abort (k := k) (ops := ops) (ι := ι) (ρ := (w.split ρ).2)
        (heightLen hf (w.split ρ).2) pre detect sound⟩

def joinCut (path : Trail) {d : Command L Γ (A :: Y)} {k : Consumer L A Γ₁ Z}
    (wD : Cover Y Z X) (w : Cover Γ Γ₁ Θ)
    (x : LoweredIn rt ops (.push Γ₁ ex) (.keep (wD.thinLeft.comp ι)) d watch true) (c : TakenIn rt ops ex (wD.thinRight.comp ι) k watch ad) :
    Checked (LoweredIn rt ops ex ι (.join d w wD k) watch ad) := do
  let split ← checked path .stackReach (divide w h)
  let y := connect x.block c.block
  return ⟨y.val.before split.code split.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => split.sound cd hf ρ)
    cases v with
    | join Mid first next =>
      exact Implements.bind (f := k.evalIn (ElgotModel.rel rt.machine ops) (wD.thinRight.comp ι) (w.split ρ).2)
        (v := k.evalIn (ElgotModel.fuel rt.machine ops) (wD.thinRight.comp ι) (w.split ρ).2) (j := bodyDepth k)
        (ρ := (w.split ρ).2) hf ⟨.id _,.id _⟩ (d.relIffFuelIn rt.machine ops (.keep (wD.thinLeft.comp ι)) _) (x.sound (heightLen hf _) _ first)
        (fun a mid path => c.sound hf _ a (next a mid (first.run rt.ev path))) y.property⟩

end

/-- Each placement supplies one body implementation. Both loop rules
use the same back-edge simulation, forgetting any decreasing rank. -/
theorem Implements.loop {frame : FrameRule} {ρ : Env V Γ} {a : Val V A}
    {sent : R} {k : Consumer L A Γ (A :: X)} {captures : Env V Γ₁}
    {body : Block (height h Γ₁ + width A) ((height h Γ₁ + width A) :: ex.ports) false}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool}
    (hf : F.length = h)
    (v : Consumer.VerifyIn ops rt.spec tot ι Q (.loop k) ρ a sent)
    (each : ∀ x s {Q' : Relational.Out R E (ExitVal V (A :: Δ)) → Type q},
      Consumer.VerifyIn ops rt.spec tot (.keep ι) Q' k ρ x s →
        Implements rt (ex.push Γ₁) (stack captures ++ F) body (enc A x ++ (stack captures ++ F)) s
          (k.evalIn (ElgotModel.rel rt.machine ops) (.keep ι) ρ x)
          (k.evalIn (ElgotModel.fuel rt.machine ops) (.keep ι) ρ x) (bodyDepth k) watch frame) :
    Implements rt ex F (loopBlock (adj := ad) body) (enc A a ++ (stack captures ++ F)) sent
      ((Consumer.loop k).evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
      ((Consumer.loop k).evalIn (ElgotModel.fuel rt.machine ops) ι ρ a)
      (bodyDepth (.loop k)) watch frame := by
  cases v with
  | loop Inv entry bodyProof =>
    exact Implements.iter (rt := rt) (body := body) (Inv := Inv)
      (f := k.evalIn (ElgotModel.rel rt.machine ops) (.keep ι) ρ)
      (u := k.evalIn (ElgotModel.fuel rt.machine ops) (.keep ι) ρ) (depth := bodyDepth k)
      (ρ := captures) hf (fun v _ _ _ e => (k.relIffFuelIn rt.machine ops (.keep ι) _ v _ _).mpr ⟨_,e⟩)
      (fun v s receipt => each v s (bodyProof v s receipt))
      (fun v s receipt w mid path => (bodyProof v s receipt).run rt.ev path) _ entry
  | loopCount Inv n entry bodyProof =>
    -- The simulation follows a given finite path. Only existence of
    -- the next rank matters here, not its strict decrease.
    refine Implements.iter (rt := rt) (body := body)
      (Inv := fun a s => (i : Nat) × Inv i a s)
      (f := k.evalIn (ElgotModel.rel rt.machine ops) (.keep ι) ρ)
      (u := k.evalIn (ElgotModel.fuel rt.machine ops) (.keep ι) ρ) (depth := bodyDepth k)
      (ρ := captures) hf (fun v _ _ _ e => (k.relIffFuelIn rt.machine ops (.keep ι) _ v _ _).mpr ⟨_,e⟩) ?_ ?_ _ ⟨n, entry⟩
    · rintro v s ⟨i, receipt⟩
      exact each v s (bodyProof i v s receipt)
    · rintro v s ⟨i, receipt⟩ y mid path
      have next : Prev Inv i y mid := (bodyProof i v s receipt).run rt.ev path
      exact ⟨next.1, next.2.2⟩

/-- The capture segment remains pinned below the state. Re-entry supplies
a fresh occurrence of each captured value to the Cartesian loop body. -/
private theorem capture {F : List Nat} (hf : F.length = h)
    (d : Divide (.left (x := A) (Cover.diag Γ₁)) h)
    (ρ : Env V Γ₁) (a : Val V A) (cd : CallData) :
    Runs d.code cd (enc A a ++ (stack ρ ++ F))
      (enc A a ++ (stack ρ ++ (stack ρ ++ F))) d.gas := by
  have run : Runs _ _ _ _ _ := d.sound cd hf (a,ρ)
  dsimp only [Sep.split, stack] at run
  rw [Cover.splitDiag] at run
  dsimp only at run
  rw [cat, cat (enc A a) (stack ρ) (stack ρ ++ F)] at run
  exact @run

def iterate (path : Trail) {k : Consumer L A Γ₁ (A :: X)}
    (c : TakenIn rt ops (.push Γ₁ ex) (.keep ι) k watch false) : Checked (TakenIn rt ops ex ι (.loop k) watch ad) := by
  refine (checked path .stackReach (divide (.left (x := A) (Cover.diag Γ₁)) h)).map ?_
  intro dup
  let body := c.block.before dup.code dup.gas
  refine ⟨loopBlock body,?_⟩
  intro F hf ρ a sent Q tot v
  refine Implements.loop (body := body) (captures := ρ) hf v ?_
  intro val s Q' sub
  exact Implements.prepend (c.sound (heightLen hf ρ) _ _ sub) (capture hf dup ρ val)

end Sonatina.Typed.Lower
