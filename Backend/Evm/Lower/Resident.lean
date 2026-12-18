import Backend.Evm.Lower.Read
import Backend.Evm.Lower.Requests

/-!
# Simulation with pinned bindings

Every immutable binding names a stack suffix or a run of memory slots.
The suffix is shared by all children. A path may reuse the slots above
its frontier, so the larger footprint of two arms suffices. Range follows
from actual reachability, including after effectful operations.
-/

set_option autoImplicit false
namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

universe u p e r err q
variable {n slots h : Nat} {w t dst : World}

section
variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {R : Type r} {E : Type err} {rt : Runtime L R E}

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

end

namespace Spill
variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
    {ex : Exits h Δ} {sent : R} {watch : E → Prop} {adj : Bool} {F : List Nat}
    {f : Relational.Comp R E (ExitVal V Δ)} {fuel : Fuel.Run R E (ExitVal V Δ)} {depth : Nat}

structure Plan (h : Nat) (ps : List Nat) (adj : Bool) (spec : Nat → Block h ps adj → Prop) where
  slots : Nat
  block : Block h ps adj
  sound : spec slots block

def frame (F : List Nat) (n slots : Nat) (pl : Placement Γ) (ρ : Env V Γ) : FrameRule :=
  ⟨fun w => Located n w F ρ pl, StackRanged, Keeps n slots, Keeps.refl _ _,
    Keeps.trans, fun hold kept => hold.keep kept (Nat.le_refl _),
    fun range run => range.reachesIn run⟩

abbrev Sim {i : Nat} (rt : Runtime L R E) (ex : Exits h Δ) (F : List Nat) (n slots : Nat)
    (pl : Placement Γ) (ρ : Env V Γ) (x : Block i ex.ports adj) (s : List Nat) (sent : R)
    (f : Relational.Comp R E (ExitVal V Δ)) (u : Fuel.Run R E (ExitVal V Δ)) (depth : Nat)
    (watch : E → Prop) :=
  Implements rt ex F x s sent f u depth watch (frame F n slots pl ρ)

abbrev Cmd (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ) (n : Nat)
    (pl : Placement Γ) (d : Command L Γ X) (watch : E → Prop) (adj : Bool) :=
  Plan h ex.ports adj fun slots x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) {sent}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Command.VerifyIn ops rt.spec tot ι Q d ρ sent →
      Sim rt ex F n slots pl ρ x F sent (d.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (d.evalIn (ElgotModel.fuel rt.machine ops) ι ρ) (loopDepth d) watch

abbrev Take (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ) (n : Nat)
    (pl : Placement Γ) (k : Consumer L A Γ X) (watch : E → Prop) (adj : Bool) :=
  Plan (h + width A) ex.ports adj fun slots x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k ρ a sent →
      Sim rt ex F n slots pl ρ x (enc A a ++ F) sent (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ a) (bodyDepth k) watch

variable {pl : Placement Γ} {ρ : Env V Γ} {pl' : Placement Γ₁} {δ : Env V Γ₁}
    {i j : Nat} {x : Block j ex.ports adj} {s ys : List Nat}

/-- Re-index the same physical state, as for aliasing a tensor field. -/
theorem Sim.alias (next : Sim rt ex F n slots pl' δ x s sent f fuel depth watch)
    (ok : ∀ {w}, Located n w F ρ pl → Located n w F δ pl') :
    Sim rt ex F n slots pl ρ x s sent f fuel depth watch :=
  ⟨fun run ref good hold => next.run run ref good (ok hold),
   fun timeout ref hold => next.progress timeout ref (ok hold),
   fun run mark ref hold => next.trap run mark ref (ok hold)⟩

/-- Prefix a placement change once for normal, divergent and watched paths. -/
theorem Sim.before {p : Closed i j} {g : Option Nat} {m total : Nat}
    (next : Sim rt ex F m slots pl' δ x ys sent f fuel depth watch)
    (lo : n ≤ m) (hi : slots ≤ total)
    (run : ∀ {cd st}, rt.Refines sent cd st → Located n st F ρ pl → StackRanged s →
      ∃ dst, RunsWith p cd (rt.Allowed sent) s st ys dst g ∧ rt.Refines sent cd dst ∧
        rt.Change sent sent st dst ∧ Keeps n total st dst ∧ Located m dst F δ pl') :
    Sim rt ex F n total pl ρ (x.before p g) s sent f fuel depth watch := by
  constructor
  · intro cd out st data path ref ok hold range a code pc stop placed hits supply adj
    obtain ⟨_,start,tail⟩ := placed.before
    obtain ⟨w,go,valid,ch,keep,held⟩ := run ref hold range
    obtain ⟨_,le,step⟩ := go start
    obtain ⟨dst,change,kept,done⟩ := next.run path valid ok held
      (StackRanged.reachesIn (m := ⟨pc,s,st⟩) range step) tail hits supply adj
    exact ⟨dst,changes.trans ch change,keep.trans (kept.widen lo hi),Finishes.step step le done⟩
  · intro cd st k timeout ref hold range a code pc stop placed hits supply adj
    obtain ⟨_,start,tail⟩ := placed.before
    obtain ⟨_,go,valid,ch,_,held⟩ := run ref hold range
    obtain ⟨_,_,step⟩ := go start
    exact Spends.before step ((next.progress timeout valid held
      (StackRanged.reachesIn (m := ⟨pc,s,st⟩) range step) tail hits supply adj).mono (rt.allowedMono ch))
  · intro cd st e path mark ref hold range a code pc stop placed hits supply adj
    obtain ⟨_,start,tail⟩ := placed.before
    obtain ⟨_,go,valid,ch,_,held⟩ := run ref hold range
    obtain ⟨_,_,step⟩ := go start
    exact AtForbidden.before step ((next.trap path mark valid held
      (StackRanged.reachesIn (m := ⟨pc,s,st⟩) range step) tail hits supply adj).mono (rt.allowedMono ch))

/-- A return PC pushed above a pinned environment preserves every
binding. Reading the argument can expand active memory but preserves
the contents of every byte. -/
theorem argument {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ} {pl : Placement Θ}
    (arg : MixedRead ops p (c.split pl).1 (h+1)) {F : List Nat}
    (hf : F.length = h) (ret : Nat) {ρ : Env V Θ} {w : World} {n}
    (held : Located n w F ρ pl) (cd : CallData) (allowed : Access → Prop)
    {code pc stop} (atArg : Placed arg.code code pc stop ⟨⟩) :
    ∃ g w', Machine.ReachesIn cd code allowed ⟨pc,ret :: F,w⟩ g
        ⟨stop, enc A (p.evalVal V ops (c.split ρ).1) ++ ret :: F,w'⟩ ∧
      w'.memory = w.memory ∧ nonMemory w' = nonMemory w := by
  have ready : Located n w (ret :: F) (c.split ρ).1 (c.split pl).1 :=
    (held.split c).1.push [ret] (fun _ _ => rfl)
  obtain ⟨t,read,mem,stable⟩ := arg.run cd allowed (s := ret :: F) (congrArg Nat.succ hf) _ ready
  obtain ⟨g,_,run⟩ := read atArg
  exact ⟨g,t,run,mem,stable⟩

theorem Sim.feed {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ} {pl : Placement Θ} {ρ : Env V Θ}
    {x : Block (h+width A) ex.ports adj}
    (safe : SpillSafe rt 64) (hf : F.length = h) (arg : MixedRead ops p (c.split pl).1 h)
    (next : Sim rt ex F n slots (c.split pl).2 (c.split ρ).2 x
      (enc A (p.evalVal V ops (c.split ρ).1) ++ F) sent f fuel depth watch) :
    Sim rt ex F n slots pl ρ (x.before arg.code arg.gas) F sent f fuel depth watch := by
  refine next.before (Nat.le_refl _) (Nat.le_refl _) ?_
  intro cd st ref hold _
  have pair := hold.split c
  obtain ⟨w,read,mem,stable⟩ := arg.run cd (rt.Allowed sent) hf _ pair.1
  obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
  have keep : Keeps n slots st w := .scratch fun j _ => congrFun mem j
  exact ⟨w,read,valid,ch,keep,pair.2.keep keep (Nat.le_refl _)⟩

theorem Sim.extend {xs : List Nat} {l : Nat} (size : xs.length = l) (hf : F.length = h)
    (next : Sim rt (ex.lift l) (xs ++ F) n slots pl' δ x s sent f fuel depth watch)
    (ok : ∀ {w}, Located n w F ρ pl → Located n w (xs ++ F) δ pl') :
    Sim rt ex F n slots pl ρ x s sent f fuel depth watch := by
  refine ⟨?_,fun t r h => next.progress t r (ok h),fun p m r h => next.trap p m r (ok h)⟩
  intro cd out st data path ref good hold range a code pc stop placed hits supply adj
  obtain ⟨dst,change,kept,done⟩ := next.run path ref good (ok hold) range placed hits supply adj
  refine ⟨dst,change,kept,?_⟩
  cases out with
  | inl => exact done
  | inr pair =>
    obtain ⟨z,mid⟩ := pair
    dsimp only [result] at done ⊢
    rw [ex.exit_lift xs F a z size hf] at done
    exact done

end Spill
end Sonatina.Typed.Lower
