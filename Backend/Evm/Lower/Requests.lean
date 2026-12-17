import Backend.Evm.Lower.Rules

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ex : Exits h D} {p : Producer L A Γ} {w : Cover Γ Δ Θ} {op : L.Eff A B}

def cut {k : Consumer L A D Δ} (arg : Feed ops p w h) (c : Taken rt ops ex k) :
    Lowered rt ops ex (.cut p w k) :=
  ⟨c.block.before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    cases v with
    | cut sub =>
      exact Implements.prepend (c.sound hf _ _ sub) (fun cd => arg.sound cd hf ρ)⟩

def returning {k : Consumer L B D Δ} (arg : Feed ops p w h)
    (code : Closed (height h Δ + width A) (height h Δ + width B)) (gas : Option Nat)
    (sound : Returns rt op (height h Δ) code gas)
    (stops : Stops rt op (height h Δ) code gas)
    (c : Taken rt ops ex k) : Lowered rt ops ex (.perform op p w k) :=
  ⟨(c.block.before code gas).before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | perform pre _ next =>
      intro cd out st data run ref ok
      let x := p.evalVal V ops (w.split ρ).1
      change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (rt.machine (⟨op,x⟩,sent)) out at run
      have post := rt.ev (⟨op,x⟩,sent) pre
      cases step : rt.machine (⟨op,x⟩,sent) with
      | inl err =>
        rw [step] at run
        cases run.down.down
        refine ⟨st,True.intro,?_⟩
        intro _ _ _ _ placed _ _
        obtain ⟨_,requestAt,_⟩ := Placed.before placed
        obtain ⟨g,le,run⟩ := stops cd x pre step ok ref _ (heightLen hf (w.split ρ).2) requestAt
        exact ⟨g,skipBound le,run⟩
      | inr pair =>
        obtain ⟨y,mid⟩ := pair
        rw [step] at run post
        obtain ⟨midSt,midRef,first,path⟩ := sound cd x pre step ref
        obtain ⟨dst,last,done⟩ := c.sound hf _ y (next y mid post) run midRef ok
        exact ⟨dst,changes.trans first last,fun a =>
          Block.Valid.step (Block.Valid.mono (done a) (rt.allowedMono first))
            (path _ (heightLen hf (w.split ρ).2))⟩⟩

def aborting {op : L.Eff A .zero} {k : Consumer L .zero D Δ} (arg : Feed ops p w h)
    (body : Fragment (height h Δ + width A) none ⟨[],[]⟩) (gas : Option Nat)
    (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
      rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
      ∀ (s : List Nat), s.length = height h Δ → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
        ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
          ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
    Lowered rt ops ex (.perform op p w k) :=
  ⟨Block.before arg.code arg.gas ⟨[],none,body,gas⟩,by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | perform pre _ _ =>
      intro cd out st data run ref ok
      let x := p.evalVal V ops (w.split ρ).1
      change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (rt.machine (⟨op,x⟩,sent)) out at run
      cases step : rt.machine (⟨op,x⟩,sent) with
      | inr pair => exact PEmpty.elim pair.1
      | inl e =>
        rw [step] at run
        cases run.down.down
        refine ⟨st,True.intro,?_⟩
        intro _ _ _ _ placed _ _
        exact sound cd x pre step ok ref _ (heightLen hf (w.split ρ).2) placed⟩

def joinCut (path : Trail) {d : Command L (A :: D) Γ} {k : Consumer L A D Δ} (w : Cover Γ Δ Θ)
    (x : Lowered rt ops (.push Δ ex) d) (c : Taken rt ops ex k) :
    Checked (Lowered rt ops ex (.join d w k)) := do
  let split ← checked path .stackReach (divide w h)
  let y ← checked path .exitHeightMismatch (connect x.block c.block)
  return ⟨y.val.before split.code split.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => split.sound cd hf ρ)
    cases v with
    | join Mid first next =>
      exact Implements.bind (f := k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (ρ := (w.split ρ).2) hf (x.sound (heightLen hf _) _ first)
        (fun a mid path => c.sound hf _ a (next a mid (first.run rt.ev path))) y.property⟩

/-- The stack simulation chooses the final world before quantifying over
placements. Even a block that cannot be assembled must therefore rule out
the head at the source when no handler implementation is available. -/
def bypassJoin {d : Command L (A :: D) Γ} {k : Consumer L A D Δ} (w : Cover Γ Δ Θ)
    (x : Lowered rt ops (.push Δ ex) d) (y : {y // Bypasses x.block y})
    (dead : ∀ {ρ : Env V Γ} {s t : R} {v : Val V A},
      d.eval (ElgotModel.rel rt.machine ops) ρ s (.inr (.inl v,t)) → False) :
    Option (Lowered rt ops ex (.join d w k)) := do
  let split ← divide w h
  return ⟨y.val.before split.code split.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => split.sound cd hf ρ)
    cases v with
    | join _ first _ =>
      exact Implements.bind (f := k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (ρ := (w.split ρ).2) hf (x.sound (heightLen hf _) _ first)
        (fun _ _ path => False.elim (dead path)) (Bypasses.links (x := x.block) (y := y.val) y.property ⟨[],none,.stop,none⟩)⟩

/-- The capture segment remains pinned below the state. Re-entry supplies
a fresh occurrence of each captured value to the Cartesian loop body. -/
private theorem capture {F : List Nat} (hf : F.length = h)
    (d : Divide (.left (x := A) (Cover.diag Δ)) h)
    (ρ : Env V Δ) (a : Val V A) (cd : CallData) :
    Runs d.code cd (enc A a ++ (stack ρ ++ F))
      (enc A a ++ (stack ρ ++ (stack ρ ++ F))) d.gas := by
  have run : Runs _ _ _ _ _ := d.sound cd hf (a,ρ)
  dsimp only [Sep.split, stack] at run
  rw [Cover.splitDiag] at run
  dsimp only at run
  rw [cat, cat (enc A a) (stack ρ) (stack ρ ++ F)] at run
  exact @run

def iterate (path : Trail) {k : Consumer L A (A :: D) Δ} (arg : Feed ops p w h)
    (c : Taken rt ops (.push Δ ex) k) : Checked (Lowered rt ops ex (.loop p w k)) := by
  rcases c with ⟨⟨live,fall,body,gas⟩, step⟩
  cases fall with
  | some => exact .error ⟨path.reverse,.exitHeightMismatch⟩
  | none =>
    refine (checked path .stackReach (divide (.left (x := A) (Cover.diag Δ)) h)).bind ?_
    intro dup
    refine (checked path .exitHeightMismatch (feedback (l := live) (dup.code.before body))).map ?_
    rintro ⟨t,head,link⟩
    refine ⟨Block.before arg.code arg.gas ⟨t,none,head,none⟩,?_⟩
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | loop Inv entry bodyProof =>
      exact Implements.iter (rt := rt) (gas := plus (some dup.gas) gas) (Inv := Inv)
        (f := k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (ρ := (w.split ρ).2) link hf
        (fun v s receipt => Implements.prepend
          (step (heightLen hf (w.split ρ).2) _ _ (bodyProof v s receipt))
          (capture hf dup (w.split ρ).2 v))
        (fun v s receipt w mid path => (bodyProof v s receipt).run rt.ev path) _ entry
    | loopCount Inv n entry bodyProof =>
      -- The simulation follows a given finite path. Only existence of
      -- the next rank matters here, not its strict decrease.
      refine Implements.iter (rt := rt) (gas := plus (some dup.gas) gas)
        (Inv := fun a s => (i : Nat) × Inv i a s)
        (f := k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (ρ := (w.split ρ).2) link hf ?_ ?_ _ ⟨n, entry⟩
      · rintro v s ⟨i, receipt⟩
        exact Implements.prepend
          (step (heightLen hf (w.split ρ).2) _ _ (bodyProof i v s receipt))
          (capture hf dup (w.split ρ).2 v)
      · rintro v s ⟨i, receipt⟩ y mid path
        have next : Prev Inv i y mid := (bodyProof i v s receipt).run rt.ev path
        exact ⟨next.1, next.2.2⟩

end Sonatina.Typed.Lower
