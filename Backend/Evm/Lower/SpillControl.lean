import Backend.Evm.Lower.Resident

/-!
# Resumption with captured slots

Only the state travels around the back-edge. Local binders in the body
reuse the same allocation interval on the next iteration. The simulation
re-establishes the caller's slot invariant on every such edge.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower.Spill
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D X Y Z : Ctx L.Base} {ι : Thin X D}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
    {ex : Exits 0 D} {sent : R} {n slots : Nat}

theorem Sim.iter {l t : Imports} {gas : Option Nat}
    {body : Fragment (0 + width A) none ⟨[], ports l⟩}
    {head : Fragment (0 + width A) none ⟨[], ports t⟩}
    (link : Feedback (l := l) (t := t) body head)
    {f : Val V A → Relational.Comp R E (ExitVal V (A :: D))}
    {ρ : Env V Δ} {pl : Slots Δ} {Inv : Val V A → R → Type q}
    {u : Val V A → Fuel.Run R E (ExitVal V (A :: D))} {depth : Nat}
    (sim : ∀ a s i out, u a s i = some out → Nonempty (f a s out))
    (step : ∀ v s, Inv v s →
      Sim rt (ex.pin pl) n slots pl ρ ⟨l, none, body, gas⟩ (enc A v) s (f v) (u v) depth)
    (advance : ∀ v s, Inv v s → ∀ w mid, f v s (.inr (.inl w,mid)) → Inv w mid)
    (x : Val V A) (entry : Inv x sent) :
    Sim rt ex n slots pl ρ ⟨t,none,head,none⟩ (enc A x) sent (Relational.iter f x) (Fuel.iter u x) (depth+1) := by
  constructor
  · intro cd out st data run ref ok hold range a code pc stop placed hits _
    obtain ⟨addr, dest, _, here, targets, enter⟩ := link placed hits
    let inv := fun (v : Val V A × R) (z : Relational.Out R E (ExitVal V D)) =>
      PLift (Inv v.1 v.2 → ∀ w, rt.Refines v.2 cd w → good rt data z → SlotsHold n w ρ pl →
        StackRanged (enc A v.1) →
        ∃ dst, changes rt cd v.2 w dst z ∧ Keeps n slots w dst ∧
          Finishes cd code (rt.Allowed v.2) ⟨pc,enc A v.1,w⟩ none (result ex [] a data z) dst)
    refine (Loop.elim (R := inv) ?_ ?_ run).down entry st ref ok hold range
    · rintro ⟨v,s⟩ z path
      refine ⟨?_⟩
      intro own w valid clean kept bounded
      have goodStep : good rt data (Relational.pack (A := Val V A) (.inl z)) := by
        cases z <;> exact clean
      obtain ⟨dst,ch,pr,done⟩ := (step v s own).run path valid goodStep kept bounded here targets
        (fun h => False.elim (h rfl))
      obtain ⟨_,start,_⟩ := enter ((encLength A v).trans (Nat.zero_add _).symm) cd w (rt.Allowed s)
      have last := (Finishes.prepend start done).weaken (a := none) (fun _ => True.intro)
      cases z <;> exact ⟨dst,ch,pr,last⟩
    · rintro ⟨v,s⟩ ⟨y,mid⟩ z path ih
      refine ⟨?_⟩
      intro own w valid clean kept bounded
      obtain ⟨u,ch,pr,g,_,back⟩ := (step v s own).run (data := data) path valid True.intro
        kept bounded here targets (fun h => False.elim (h rfl))
      change Machine.ReachesIn _ _ _ _ _ ⟨dest,enc A y ++ [],u⟩ at back
      rw [nilR] at back
      obtain ⟨dst,last,saved,done⟩ := ih.down (advance v s own y mid path) u ch.1 clean
        (kept.keep pr (Nat.le_refl _)) (bounded.reachesIn back)
      obtain ⟨_,start,check⟩ := enter ((encLength A v).trans (Nat.zero_add _).symm) cd w (rt.Allowed s)
      exact ⟨dst,changes.trans ch.2 last,pr.trans saved,
        (Finishes.prepend (start.trans (by rw [check.1] at back; exact back)) (done.mono (rt.allowedMono ch.2))).weaken
          (fun _ => True.intro)⟩
  · intro cd st k timeout ref held range a code pc stop placed hits _
    obtain ⟨_,dest,_,here,targets,enter⟩ := link placed hits
    refine progressIter (rt := rt) (f := u) (n := depth)
      (Inv := fun v s w => Nonempty (Inv v s) ∧ rt.Refines s cd w ∧ SlotsHold n w ρ pl ∧
        StackRanged (enc A v))
      (entry := fun v w => ⟨pc,enc A v,w⟩) ⟨⟨entry⟩,ref,held,range⟩ ?_ ?_ timeout
    · rintro v s w ⟨⟨own⟩,valid,hold,bounds⟩ i more
      obtain ⟨_,start,_⟩ := enter ((encLength A v).trans (Nat.zero_add _).symm) cd w (rt.Allowed s)
      exact Spends.before start ((step v s own).progress more valid hold bounds here targets
        (fun h => False.elim (h rfl)))
    · rintro v s w ⟨⟨own⟩,valid,hold,bounds⟩ y mid i run
      obtain ⟨path⟩ := sim v s _ _ run
      obtain ⟨g,start,check⟩ := enter ((encLength A v).trans (Nat.zero_add _).symm) cd w (rt.Allowed s)
      obtain ⟨next,ch,pr,r,_,back⟩ := (step v s own).run (data := []) path valid True.intro
        hold bounds here targets (fun h => False.elim (h rfl))
      change Machine.ReachesIn _ _ _ _ _ ⟨dest, enc A y ++ [],next⟩ at back
      obtain ⟨eq,pos⟩ := check
      rw [eq,nilR] at back
      exact ⟨next,g+r,⟨⟨advance v s own y mid path⟩,ch.1,hold.keep pr (Nat.le_refl _),
        bounds.reachesIn back⟩,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),
        start.trans back,rt.allowedMono ch.2⟩

def iterate {p : Producer L A Γ} {c : Cover Γ Δ Θ} {k : Consumer L A (A :: X) Δ}
    {pl : Slots Θ} (safe : SpillSafe rt 64) (arg : Read ops p (c.split pl).1 0)
    (child : Take rt ops (ex.pin (c.split pl).2) (.keep ι) n (c.split pl).2 k) :
    Option (Cmd rt ops ex ι n pl (.loop p c k)) := by
  rcases child with ⟨slots,⟨live,fall,body,gas⟩,step⟩
  cases fall with
  | some => exact none
  | none =>
    refine (feedback (l := live) body).map ?_
    rintro ⟨t,head,link⟩
    refine ⟨slots, Block.before arg.code arg.gas ⟨t,none,head,none⟩,?_⟩
    intro ρ sent Q tot v
    refine Sim.feed (c := c) safe arg ?_
    cases v with
    | loop Inv entry bodyProof =>
      exact Sim.iter (gas := gas) (Inv := Inv)
        (f := k.evalIn (ElgotModel.rel rt.machine ops) (.keep ι) (c.split ρ).2)
        (u := k.evalIn (ElgotModel.fuel rt.machine ops) (.keep ι) (c.split ρ).2) (depth := bodyDepth k)
        link (fun v _ _ _ e => (k.relIffFuelIn rt.machine ops (.keep ι) _ v _ _).mpr ⟨_,e⟩)
        (fun v s receipt => step _ v (bodyProof v s receipt))
        (fun v s receipt _ _ path => (bodyProof v s receipt).run rt.ev path) _ entry
    | loopCount Inv n entry bodyProof =>
      refine Sim.iter (gas := gas) (Inv := fun a s => (i : Nat) × Inv i a s)
        (f := k.evalIn (ElgotModel.rel rt.machine ops) (.keep ι) (c.split ρ).2)
        (u := k.evalIn (ElgotModel.fuel rt.machine ops) (.keep ι) (c.split ρ).2) (depth := bodyDepth k)
        link (fun v _ _ _ e => (k.relIffFuelIn rt.machine ops (.keep ι) _ v _ _).mpr ⟨_,e⟩) ?_ ?_ _ ⟨n,entry⟩
      · rintro v s ⟨i, receipt⟩
        exact step _ v (bodyProof i v s receipt)
      · rintro v s ⟨i, receipt⟩ y mid path
        have next : Prev Inv i y mid := (bodyProof i v s receipt).run rt.ev path
        exact ⟨next.1, next.2.2⟩

end Sonatina.Typed.Lower.Spill
