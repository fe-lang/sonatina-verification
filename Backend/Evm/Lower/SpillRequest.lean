import Backend.Evm.Lower.Resident

/-!
# Effect requests with live spill slots

Every returning primitive supplies the protected transition in addition to
its runtime proof. This re-establishes the continuation's slot invariant
even when the operation uses scratch memory.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err q

namespace Sonatina.Typed.Lower.Spill
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {p : Producer L A Γ} {c : Cover Γ Δ Θ} {ex : Exits 0 D} {n : Nat} {pl : Slots Θ}

private def resume {k : Consumer L B D Δ} {op : L.Eff A B} (safe : SpillSafe rt 64)
    (arg : Read ops p (c.split pl).1 0)
    (body : Closed (0 + width A) (0 + width B)) (gas : Option Nat)
    (sound : Returns (rt.protect 64) op 0 body gas)
    (stops : Stops (rt.protect 64) op 0 body gas)
    (tail : Take rt ops ex n (c.split pl).2 k) : Cmd rt ops ex n pl (.perform op p c k) :=
  ⟨tail.slots, (tail.block.before body gas).before arg.code arg.gas, by
    intro ρ sent Q tot v
    refine Sim.feed (c := c) safe arg ?_
    cases v with
    | perform pre _ next =>
      intro cd out st data run ref ok held range a code pc stop placed hits adj
      let x := p.evalVal V ops (c.split ρ).1
      change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (c.split ρ).2)
        (rt.machine (⟨op,x⟩,sent)) out at run
      have post := rt.ev (⟨op,x⟩,sent) pre
      cases step : rt.machine (⟨op,x⟩,sent) with
      | inl err =>
        rw [step] at run
        cases run.down.down
        obtain ⟨_,requestAt,_⟩ := Placed.before placed
        obtain ⟨g,le,run⟩ := stops cd x pre step ok ref [] rfl requestAt
        rw [nilR] at run
        exact ⟨st,True.intro,Keeps.refl _ _ _,g,skipBound le,run⟩
      | inr pair =>
        obtain ⟨y,mid⟩ := pair
        rw [step] at run post
        obtain ⟨world,valid,⟨first,mem⟩,path⟩ := sound cd x pre step ref
        obtain ⟨_,requestAt,tailAt⟩ := Placed.before placed
        obtain ⟨g,le,exec⟩ := path [] rfl requestAt
        rw [nilR, nilR] at exec
        obtain ⟨dst,last,slots,done⟩ := tail.sound _ y (next y mid post)
          run valid ok (held.scratch mem) (range.reachesIn exec) tailAt hits adj
        exact ⟨dst,changes.trans first last,(Keeps.scratch mem).trans slots,
          Finishes.step exec le (done.mono (rt.allowedMono first))⟩⟩

private def abort {op : L.Eff A .zero} {k : Consumer L .zero D Δ}
    (safe : SpillSafe rt 64) (arg : Read ops p (c.split pl).1 0)
    (body : Fragment (0 + width A) none ⟨[],[]⟩) (gas : Option Nat)
    (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
      rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
      ∀ (s : List Nat), s.length = 0 → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
        ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
          ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
    Cmd rt ops ex n pl (.perform op p c k) :=
  ⟨n, Block.before arg.code arg.gas ⟨[],none,body,gas⟩, by
    intro ρ sent Q tot v
    refine Sim.feed (c := c) safe arg ?_
    cases v with
    | perform pre _ _ =>
      intro cd out st data run ref ok _ _ _ code pc stop placed _ _
      let x := p.evalVal V ops (c.split ρ).1
      change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (c.split ρ).2)
        (rt.machine (⟨op,x⟩,sent)) out at run
      cases step : rt.machine (⟨op,x⟩,sent) with
      | inr pair => exact PEmpty.elim pair.1
      | inl e =>
        rw [step] at run
        cases run.down.down
        have done := sound cd x pre step ok ref [] rfl placed
        rw [nilR] at done
        exact ⟨st,True.intro,Keeps.refl _ _ _,done⟩⟩

def request {α : Type} (safe : SpillSafe rt 64) {op : L.Eff A B}
    {k : Consumer L B D Δ} (arg : Read ops p (c.split pl).1 0)
    (u : EffectCode (rt.protect 64) op 0)
    (next : (Take.{u,p,e,r,err,q} rt ops ex n (c.split pl).2 k → Search α) → Search α)
    (done : Cmd.{u,p,e,r,err,q} rt ops ex n pl (.perform op p c k) → Search α) : Search α :=
  match u.reply with
  | .fallible body gas sound stops =>
    .more fun _ => next fun tail => .more fun _ =>
      done (resume (c := c) safe arg body gas sound stops tail)
  | .abort body gas sound =>
    .more fun _ => done (abort (c := c) safe arg body gas sound)

/-- A memory-resident join requires no handler compilation when its
head has no predecessors. Here placement is already a simulation premise. -/
def bypassJoin {d : Command L (A :: D) Γ} {k : Consumer L A D Δ}
    (c : Cover Γ Δ Θ) (x : Cmd rt ops (ex.pin (c.split pl).2) n (c.split pl).1 d)
    (y : {y // Bypasses x.block y}) : Cmd rt ops ex n pl (.join d c k) :=
  ⟨x.slots,y.val,by
    intro ρ sent Q tot v
    cases v with
    | join _ first _ =>
      rintro cd out st data ⟨mid,path,rest⟩ ref ok held range a code pc stop placed hits _
      obtain ⟨p,h,fall,gas⟩ := y.property placed hits
      have step := x.sound _ first (data := data) path ref
      rw [← gas]
      cases mid with
      | inl e =>
        cases rest.down.down
        exact step ok (held.split c).1 range p h (fun no => False.elim (no fall))
      | inr z =>
        obtain ⟨result,t⟩ := z
        obtain ⟨dst,ch,keep,done⟩ := step True.intro (held.split c).1 range p h
          (fun no => False.elim (no fall))
        cases result with
        | inr _ => cases rest.down.down; exact ⟨dst,ch,keep,done⟩
        | inl _ =>
          obtain ⟨_,_,run⟩ := done
          exact False.elim (Nat.not_succ_le_self _ (reachedPC p run))⟩

/-- Body and handler use the same frontier. They can reuse one another's
temporary slots because their only shared bindings lie below that frontier. -/
def joinCut {d : Command L (A :: D) Γ} {k : Consumer L A D Δ}
    (c : Cover Γ Δ Θ) (x : Cmd rt ops (ex.pin (c.split pl).2) n (c.split pl).1 d)
    (handler : Take rt ops ex n (c.split pl).2 k) :
    Option (Cmd rt ops ex n pl (.join d c k)) := do
  let y ← connect x.block handler.block
  return ⟨maxNat x.slots handler.slots, y.val, by
    intro ρ sent Q tot v
    cases v with
    | join Mid first next =>
      rintro cd out st data ⟨mid,path,rest⟩ ref ok held range a code pc stop placed hits adj
      obtain ⟨b,_,l,hl,eq,le,live⟩ := y.property placed hits adj
      have pair := held.split c
      cases mid with
      | inl e =>
        cases rest.down.down
        obtain ⟨dst,ch,keep,done⟩ := x.sound _ first path ref ok pair.1 range l hl eq
        exact ⟨dst,ch,keep.widen (Nat.le_refl _) (maxL _ _),done.weaken le⟩
      | inr z =>
        obtain ⟨item,s⟩ := z
        obtain ⟨w,ch,keep,body⟩ := x.sound _ first (data := data) path ref True.intro pair.1
          range l hl eq
        have kept := keep.widen (Nat.le_refl n) (maxL x.slots handler.slots)
        cases item with
        | inr z =>
          cases rest.down.down
          exact ⟨w,ch,kept,body.weaken le⟩
        | inl v =>
          obtain ⟨g,bound,run⟩ := body
          change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc A v ++ [], w⟩ at run
          obtain ⟨_,handlerAt,hr,ha,resumeAt⟩ := live (reachedPC l run)
          rw [nilR] at run
          obtain ⟨dst,finish,high,done⟩ := handler.sound _ v (next v s (first.run rt.ev path))
            rest ch.1 ok (pair.2.keep keep (Nat.le_refl _)) (range.reachesIn run) handlerAt hr ha
          refine ⟨dst,changes.trans ch.2 finish,kept.trans (high.widen (Nat.le_refl _) (maxR _ _)),?_⟩
          obtain ⟨_,⟨g',limit,last⟩,lift⟩ := resumeAt
            ((encLength A v).trans (Nat.zero_add _).symm) bound
            (done.mono (rt.allowedMono ch.2))
          refine ⟨g+g',lift limit,?_⟩
          generalize result ex [] a data out = r at last ⊢
          cases r
          · exact run.ends last
          · exact run.trans last
          · exact run.ends last
          · exact fun k hit => run.trans (last k hit)⟩

end Sonatina.Typed.Lower.Spill
