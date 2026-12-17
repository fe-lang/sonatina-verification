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
variable {watch : E → Prop} {ex : Exits h D} {p : Producer L A Γ} {w : Cover Γ Δ Θ} {op : L.Eff A B}

/-- A monitored stop has a concrete prefix ending at a valid SSTORE or LOG.
The execution policy governs every earlier operation. -/
def Detects (rt : Runtime L R E) (watch : E → Prop) (op : L.Eff A B)
    (h : Nat) {post : Option Nat} (body : Fragment (h + width A) post ⟨[],[]⟩) : Prop :=
  ∀ cd x {sent e w}, rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = .inl e → watch e → rt.Refines sent cd w →
    ∀ s : List Nat, s.length = h → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
      AtForbidden cd code (rt.Allowed sent) ⟨pc, enc A x ++ s, w⟩

def cut {k : Consumer L A D Δ} (arg : Feed ops p w h) (c : Taken rt ops ex k watch) :
    Lowered rt ops ex (.cut p w k) watch :=
  ⟨c.block.before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    cases v with
    | cut sub =>
      exact Implements.prepend (c.sound hf _ _ sub) (fun cd => arg.sound cd hf ρ)⟩

def returning {k : Consumer L B D Δ} (arg : Feed ops p w h)
    (code : Closed (height h Δ + width A) (height h Δ + width B)) (gas : Option Nat)
    (sound : Returns rt op (height h Δ) code gas)
    (stops : Stops rt op (height h Δ) code gas)
    (detect : Detects rt watch op (height h Δ) code)
    (c : Taken rt ops ex k watch) : Lowered rt ops ex (.perform op p w k) watch :=
  ⟨(c.block.before code gas).before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | perform pre _ next =>
      refine ⟨?_,?_,?_⟩
      · intro cd out st data run ref ok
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
          obtain ⟨dst,last,done⟩ := (c.sound hf _ y (next y mid post)).run run midRef ok
          exact ⟨dst,changes.trans first last,fun a =>
            Block.Valid.step (Block.Valid.mono (done a) (rt.allowedMono first))
              (path _ (heightLen hf (w.split ρ).2))⟩
      · intro cd st n timeout ref a code pc stop placed hits adj
        let x := p.evalVal V ops (w.split ρ).1
        change Fuel.resume (k.eval (ElgotModel.fuel rt.machine ops) (w.split ρ).2)
          (rt.machine (⟨op,x⟩,sent)) _ = none at timeout
        have post := rt.ev (⟨op,x⟩,sent) pre
        cases step : rt.machine (⟨op,x⟩,sent) with
        | inl err => rw [step] at timeout; contradiction
        | inr pair =>
          obtain ⟨y,mid⟩ := pair
          rw [step] at timeout post
          obtain ⟨midSt,midRef,first,path⟩ := sound cd x pre step ref
          obtain ⟨_,requestAt,tailAt⟩ := placed.before
          obtain ⟨_,_,go⟩ := path _ (heightLen hf (w.split ρ).2) requestAt
          exact Spends.before go (((c.sound hf _ y (next y mid post)).progress timeout midRef
            tailAt hits adj).mono (rt.allowedMono first))
      · intro cd st e path mark ref a code pc stop placed hits adj
        let x := p.evalVal V ops (w.split ρ).1
        change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
          (rt.machine (⟨op,x⟩,sent)) (.inl e) at path
        cases step : rt.machine (⟨op,x⟩,sent) with
        | inl err =>
          rw [step] at path
          cases path.down.down
          obtain ⟨_,requestAt,_⟩ := placed.before
          exact detect cd x pre step mark ref _ (heightLen hf (w.split ρ).2) requestAt
        | inr pair =>
          obtain ⟨y,mid⟩ := pair
          have post := rt.ev (⟨op,x⟩,sent) pre
          rw [step] at path post
          obtain ⟨midSt,midRef,first,run⟩ := sound cd x pre step ref
          obtain ⟨_,requestAt,tailAt⟩ := placed.before
          obtain ⟨_,_,go⟩ := run _ (heightLen hf (w.split ρ).2) requestAt
          exact AtForbidden.before go (((c.sound hf _ y (next y mid post)).trap path mark midRef
            tailAt hits adj).mono (rt.allowedMono first))⟩

def aborting {op : L.Eff A .zero} {k : Consumer L .zero D Δ} (arg : Feed ops p w h)
    (body : Fragment (height h Δ + width A) none ⟨[],[]⟩) (gas : Option Nat)
    (detect : Detects rt watch op (height h Δ) body)
    (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
      rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
      ∀ (s : List Nat), s.length = height h Δ → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
        ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
          ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
    Lowered rt ops ex (.perform op p w k) watch :=
  ⟨Block.before arg.code arg.gas ⟨[],none,body,gas⟩,by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => arg.sound cd hf ρ)
    cases v with
    | perform pre _ _ =>
      refine ⟨?_,?_,?_⟩
      · intro cd out st data run ref ok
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
          exact sound cd x pre step ok ref _ (heightLen hf (w.split ρ).2) placed
      · intro cd st n timeout
        let x := p.evalVal V ops (w.split ρ).1
        change Fuel.resume (k.eval (ElgotModel.fuel rt.machine ops) (w.split ρ).2)
          (rt.machine (⟨op,x⟩,sent)) _ = none at timeout
        cases step : rt.machine (⟨op,x⟩,sent) with
        | inl err => rw [step] at timeout; contradiction
        | inr pair => exact PEmpty.elim pair.1
      · intro cd st e path mark ref a code pc stop placed hits adj
        let x := p.evalVal V ops (w.split ρ).1
        change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
          (rt.machine (⟨op,x⟩,sent)) (.inl e) at path
        cases step : rt.machine (⟨op,x⟩,sent) with
        | inl err =>
          rw [step] at path
          cases path.down.down
          exact detect cd x pre step mark ref _ (heightLen hf (w.split ρ).2) placed
        | inr pair => exact PEmpty.elim pair.1⟩

def joinCut (path : Trail) {d : Command L (A :: D) Γ} {k : Consumer L A D Δ} (w : Cover Γ Δ Θ)
    (x : Lowered rt ops (.push Δ ex) d watch) (c : Taken rt ops ex k watch) :
    Checked (Lowered rt ops ex (.join d w k) watch) := do
  let split ← checked path .stackReach (divide w h)
  let y ← checked path .exitHeightMismatch (connect x.block c.block)
  return ⟨y.val.before split.code split.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => split.sound cd hf ρ)
    cases v with
    | join Mid first next =>
      exact Implements.bind (f := k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (v := k.eval (ElgotModel.fuel rt.machine ops) (w.split ρ).2) (j := bodyDepth k)
        (ρ := (w.split ρ).2) hf (d.relIffFuel rt.machine ops _) (x.sound (heightLen hf _) _ first)
        (fun a mid path => c.sound hf _ a (next a mid (first.run rt.ev path))) y.property⟩

/-- The stack simulation chooses the final world before quantifying over
placements. Even a block that cannot be assembled must therefore rule out
the head at the source when no handler implementation is available. -/
def bypassJoin {d : Command L (A :: D) Γ} {k : Consumer L A D Δ} (w : Cover Γ Δ Θ)
    (x : Lowered rt ops (.push Δ ex) d watch) (y : {y // Bypasses x.block y})
    (dead : ∀ {ρ : Env V Γ} {s t : R} {v : Val V A},
      d.eval (ElgotModel.rel rt.machine ops) ρ s (.inr (.inl v,t)) → False) :
    Option (Lowered rt ops ex (.join d w k) watch) := do
  let split ← divide w h
  return ⟨y.val.before split.code split.gas, by
    intro F hf ρ sent Q tot v
    refine Implements.prepend ?_ (fun cd => split.sound cd hf ρ)
    cases v with
    | join _ first _ =>
      exact Implements.bind (f := k.eval (ElgotModel.rel rt.machine ops) (w.split ρ).2)
        (v := k.eval (ElgotModel.fuel rt.machine ops) (w.split ρ).2) (j := bodyDepth k)
        (ρ := (w.split ρ).2) hf (d.relIffFuel rt.machine ops _) (x.sound (heightLen hf _) _ first)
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
    (c : Taken rt ops (.push Δ ex) k watch) : Checked (Lowered rt ops ex (.loop p w k) watch) := by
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
        (u := k.eval (ElgotModel.fuel rt.machine ops) (w.split ρ).2) (depth := bodyDepth k)
        (ρ := (w.split ρ).2) link hf (fun v _ _ _ => bodyPath rt.machine ops k _ v)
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
        (u := k.eval (ElgotModel.fuel rt.machine ops) (w.split ρ).2) (depth := bodyDepth k)
        (ρ := (w.split ρ).2) link hf (fun v _ _ _ => bodyPath rt.machine ops k _ v) ?_ ?_ _ ⟨n, entry⟩
      · rintro v s ⟨i, receipt⟩
        exact Implements.prepend
          (step (heightLen hf (w.split ρ).2) _ _ (bodyProof i v s receipt))
          (capture hf dup (w.split ρ).2 v)
      · rintro v s ⟨i, receipt⟩ y mid path
        have next : Prev Inv i y mid := (bodyProof i v s receipt).run rt.ev path
        exact ⟨next.1, next.2.2⟩

end Sonatina.Typed.Lower
