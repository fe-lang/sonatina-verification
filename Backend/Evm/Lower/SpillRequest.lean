import Backend.Evm.Lower.Resident

/-!
# Effect requests with live spill slots

Every returning primitive supplies the protected transition in addition to
its runtime proof. This re-establishes the continuation's slot invariant
even when the operation uses scratch memory.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower.Spill
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {n h : Nat} {ex : Exits h Δ}
  {watch : E → Prop} {adj : Bool}

section
variable {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ} {pl : Placement Θ}

private def resume {k : Consumer L B Γ₁ X} {op : L.Eff A B} (safe : SpillSafe rt 64)
    (arg : MixedRead ops p (c.split pl).1 h)
    (body : Closed (h + width A) (h + width B)) (gas : Option Nat)
    (sound : Returns (rt.protect 64) op h body gas)
    (stops : Stops (rt.protect 64) op h body gas)
    (detect : Detects (rt.protect 64) watch op h body)
    (tail : Take rt ops ex ι n (c.split pl).2 k watch adj) : Cmd rt ops ex ι n pl (.perform op p c k) watch adj :=
  ⟨tail.slots, (tail.block.before body gas).before arg.code arg.gas, by
    intro F hf ρ sent Q tot v
    refine Sim.feed (c := c) safe hf arg ?_
    cases v with
    | perform pre _ next =>
      refine Implements.reply (k := k) (ops := ops) (ι := ι) (ρ := (c.split ρ).2)
        hf pre ?_ stops detect (fun y mid h => tail.sound hf _ y (next y mid h))
      intro cd x sent y mid w pre step ref
      obtain ⟨dst,valid,⟨ch,mem⟩,run⟩ := sound cd x pre step ref
      exact ⟨dst,valid,⟨ch,Keeps.scratch mem⟩,run⟩⟩

private def abort {op : L.Eff A .zero} {k : Consumer L .zero Γ₁ X}
    (safe : SpillSafe rt 64) (arg : MixedRead ops p (c.split pl).1 h)
    (body : Fragment (h + width A) none ⟨[],[]⟩) (gas : Option Nat)
    (detect : Detects (rt.protect 64) watch op h body)
    (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
      rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
      ∀ (s : List Nat), s.length = h → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
        ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
          ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
    Cmd rt ops ex ι n pl (.perform op p c k) watch adj :=
  ⟨n, Block.before arg.code arg.gas (Block.halt body gas), by
    intro F hf ρ sent Q tot v
    refine Sim.feed (c := c) safe hf arg ?_
    cases v with
    | perform pre _ _ =>
      exact Implements.abort (k := k) (ops := ops) (ι := ι) (ρ := (c.split ρ).2)
        hf pre detect sound⟩

def request {α : Type} (safe : SpillSafe rt 64) {op : L.Eff A B}
    {k : Consumer L B Γ₁ X} (arg : MixedRead ops p (c.split pl).1 h)
    (u : Observed (rt.protect 64) watch op h)
    (next : (Take.{u,p,e,r,err,q} rt ops ex ι n (c.split pl).2 k watch adj → Search α) → Search α)
    (done : Cmd.{u,p,e,r,err,q} rt ops ex ι n pl (.perform op p c k) watch adj → Search α) : Search α := by
  rcases u with ⟨rep,detect⟩
  cases rep with
  | fallible body gas sound stops =>
    exact .more fun _ => next fun tail => .more fun _ =>
      done (resume (c := c) safe arg body gas sound stops detect tail)
  | abort body gas sound =>
    exact .more fun _ => done (abort (c := c) safe arg body gas detect sound)

/-- Body and handler use the same frontier. They can reuse one another's
temporary slots because their only shared bindings lie below that frontier. -/
def joinCut {d : Command L Γ (A :: Y)} {k : Consumer L A Γ₁ Z}
    (wD : Cover Y Z X)
    (c : Cover Γ Γ₁ Θ) (x : Cmd rt ops (ex.push []) (.keep (wD.thinLeft.comp ι)) n (c.split pl).1 d watch true)
    (handler : Take rt ops ex (wD.thinRight.comp ι) n (c.split pl).2 k watch adj) :
    Cmd rt ops ex ι n pl (.join d c wD k) watch adj :=
  let y := connect x.block handler.block
  ⟨maxNat x.slots handler.slots, y.val, by
    intro F hf ρ sent Q tot v
    cases v with
    | join Mid first next =>
      exact Implements.bind (f := k.evalIn (ElgotModel.rel rt.machine ops) (wD.thinRight.comp ι) (c.split ρ).2)
        (v := k.evalIn (ElgotModel.fuel rt.machine ops) (wD.thinRight.comp ι) (c.split ρ).2) (j := bodyDepth k)
        (Γ₁ := []) (ρ := ⟨⟩) (left := frame F n x.slots (c.split pl).1 (c.split ρ).1)
        (right := frame F n handler.slots (c.split pl).2 (c.split ρ).2) hf
        ⟨⟨fun held => (Located.split held c).1,fun h => h,
          fun keep => Keeps.widen keep (Nat.le_refl n) (maxL x.slots handler.slots)⟩,
         ⟨fun held => (Located.split held c).2,fun h => h,
          fun keep => Keeps.widen keep (Nat.le_refl n) (maxR x.slots handler.slots)⟩⟩
        (d.relIffFuelIn rt.machine ops (.keep (wD.thinLeft.comp ι)) _) (x.sound hf _ first)
        (fun a mid path => handler.sound hf _ a (next a mid (first.run rt.ev path))) y.property⟩

end

/-- Only the state travels around the back-edge. Each iteration may reuse
the same slots above the captured frontier. -/
def iterate {k : Consumer L A Γ (A :: X)} {pl : Placement Γ}
    (child : Take rt ops (ex.push []) (.keep ι) n pl k watch false) :
    Take rt ops ex ι n pl (.loop k) watch adj :=
  ⟨child.slots,loopBlock child.block,by
    intro F hf ρ a sent Q tot v
    refine Implements.loop (Γ₁ := []) (captures := ⟨⟩) (body := child.block) hf v ?_
    intro val s Q' sub
    exact child.sound hf _ val sub⟩

end Sonatina.Typed.Lower.Spill
