import Backend.Evm.Lower.Read
import Backend.Evm.Lower.Compile

/-!
# Simulation with memory-resident environments

The enclosing prefix contains suspended bindings. Each path may reuse the
space above its frontier, bounded by the largest allocation on either arm.
A simulation consumes an actual placement before invoking the next rule,
so word range follows from the prefix of the actual machine execution.
-/

set_option autoImplicit false
namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

universe u p e r err q

structure Keeps (n slots : Nat) (w t : World) : Prop where
  live : ∀ {i xs}, i + List.length xs ≤ n → Stored w i xs → Stored t i xs
  high : ∀ a, addr slots ≤ a → t.memory a = w.memory a

variable {n slots h : Nat} {w t dst : World}
theorem Keeps.save (pr : Preserves n slots w t) : Keeps n slots w t :=
  ⟨fun bound old => old.keep bound pr, fun a ha => pr a (.inr ha)⟩

theorem Keeps.scratch (pr : ∀ a, 64 ≤ a → t.memory a = w.memory a) : Keeps n slots w t :=
  ⟨fun _ old => old.scratch pr, fun a ha => pr a (Nat.le_trans (Nat.le_add_right _ _) ha)⟩

theorem Keeps.refl (n slots : Nat) (w : World) : Keeps n slots w w :=
  .save (.refl _ _ _)

theorem Keeps.trans (x : Keeps n slots w t) (y : Keeps n slots t dst) : Keeps n slots w dst :=
  ⟨fun b old => y.live b (x.live b old), fun a ha => (y.high a ha).trans (x.high a ha)⟩

theorem Keeps.widen {i j : Nat} (x : Keeps n slots w t) (lo : i ≤ n) (hi : slots ≤ j) :
    Keeps i j w t :=
  ⟨fun b => x.live (Nat.le_trans b lo),fun a ha => x.high a (Nat.le_trans (addr.mono hi) ha)⟩

theorem SlotsHold.keep {S : Type u} {Γ : Ctx S} {ρ : Env V Γ} {pl : Slots Γ}
    (h : SlotsHold n w ρ pl) (pr : Keeps n slots w t) {m : Nat} (le : n ≤ m) :
    SlotsHold m t ρ pl := by
  induction Γ with
  | nil => exact True.intro
  | cons A Γ ih =>
    exact ⟨pr.live (by rw [encLength]; exact h.2.1) h.1,Nat.le_trans h.2.1 le,ih h.2.2⟩

theorem Finishes.step {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
    {pc mid g : Nat} {s l : List Nat} {b cost : Option Nat} {r : Result}
    (run : Machine.ReachesIn cd code allowed ⟨pc,s,w⟩ g ⟨mid,l,t⟩) (le : Within cost g)
    (next : Finishes cd code allowed ⟨mid,l,t⟩ b r dst) :
    Finishes cd code allowed ⟨pc,s,w⟩ (plus cost b) r dst := by
  cases r <;> obtain ⟨a, bound, last⟩ := next <;> refine ⟨_,addBound le bound,?_⟩
  · exact run.ends last
  · exact run.trans last
  · exact run.ends last
  · exact fun k hit => run.trans (last k hit)

namespace Spill
variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
    {ex : Exits 0 Δ} {sent : R}

structure Plan (h : Nat) (spec : Nat → Block h → Prop) where
  slots : Nat
  block : Block h
  sound : spec slots block

structure SimAt (rt : Runtime L R E) (ex : Exits 0 Δ) (n slots : Nat) (entry : World → Prop)
    (x : Block h) (s : List Nat) (sent : R)
    (f : Relational.Comp R E (ExitVal V Δ)) (u : Fuel.Run R E (ExitVal V Δ)) (depth : Nat) : Prop where
  run : ∀ {cd out st data}, f sent out → rt.Refines sent cd st → good rt data out →
    entry st → StackRanged s →
    ∀ {a : Targets} {code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → (x.falls ≠ none → (a 0).2 = stop) →
      ∃ dst, changes rt cd sent st dst out ∧ Keeps n slots st dst ∧
        Finishes cd code (rt.Allowed sent) ⟨pc,s,st⟩ x.gas (result ex [] a data out) dst

  progress : ∀ {cd st k}, u sent (k + depth) = none → rt.Refines sent cd st →
    entry st → StackRanged s →
    ∀ {a : Targets} {code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → (x.falls ≠ none → (a 0).2 = stop) →
      Spends cd code (rt.Allowed sent) ⟨pc,s,st⟩ k

abbrev Sim (rt : Runtime L R E) (ex : Exits 0 Δ) (n slots : Nat) (pl : Slots Γ)
    (ρ : Env V Γ) (x : Block h) (s : List Nat) (sent : R)
    (f : Relational.Comp R E (ExitVal V Δ)) (u : Fuel.Run R E (ExitVal V Δ)) (depth : Nat) :=
  SimAt rt ex n slots (fun w => SlotsHold n w ρ pl) x s sent f u depth

abbrev Cmd (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits 0 Δ) (ι : Thin X Δ) (n : Nat)
    (pl : Slots Γ) (d : Command L Γ X) :=
  Plan 0 fun slots x =>
    ∀ (ρ : Env V Γ) {sent} {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Command.VerifyIn ops rt.spec tot ι Q d ρ sent →
      Sim rt ex n slots pl ρ x [] sent (d.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (d.evalIn (ElgotModel.fuel rt.machine ops) ι ρ) (loopDepth d)

abbrev Take (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits 0 Δ) (ι : Thin X Δ) (n : Nat)
    (pl : Slots Γ) (k : Consumer L A Γ X) :=
  Plan (0 + width A) fun slots x =>
    ∀ (ρ : Env V Γ) (a : Val V A) {sent} {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k ρ a sent →
      Sim rt ex n slots pl ρ x (enc A a) sent (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ a) (bodyDepth k)

theorem Sim.feed {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ} {pl : Slots Θ} {ρ : Env V Θ}
    {x : Block (0+width A)} {f : Relational.Comp R E (ExitVal V Δ)}
    {u : Fuel.Run R E (ExitVal V Δ)} {i : Nat}
    (safe : SpillSafe rt 64) (arg : Read ops p (c.split pl).1 0)
    (next : Sim rt ex n slots (c.split pl).2 (c.split ρ).2 x
      (enc A (p.evalVal V ops (c.split ρ).1)) sent f u i) :
    Sim rt ex n slots pl ρ (x.before arg.code arg.gas) [] sent f u i := by
  constructor
  · intro cd out st data path ref ok hold _ a code pc stop placed hits adj
    obtain ⟨_,start,tail⟩ := placed.before
    obtain ⟨w,read,mem,stable⟩ :=
      arg.sound cd (rt.Allowed sent) (s := []) rfl _ (hold.split c).1
    obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
    obtain ⟨g,le,run⟩ := read start
    rw [nilR] at run
    have keep : Keeps n slots st w := .scratch fun j _ => congrFun mem j
    obtain ⟨dst,change,kept,done⟩ := next.run path valid ok
      ((hold.split c).2.keep keep (Nat.le_refl _)) (StackRanged.nil.reachesIn run) tail hits adj
    exact ⟨dst,changes.trans ch change,keep.trans kept,Finishes.step run le done⟩
  · intro cd st k timeout ref hold _ a code pc stop placed hits adj
    obtain ⟨_,start,tail⟩ := placed.before
    obtain ⟨w,read,mem,stable⟩ :=
      arg.sound cd (rt.Allowed sent) (s := []) rfl _ (hold.split c).1
    obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
    obtain ⟨g,le,run⟩ := read start
    rw [nilR] at run
    have keep : Keeps n slots st w := .scratch fun j _ => congrFun mem j
    exact Spends.before run ((next.progress timeout valid
      ((hold.split c).2.keep keep (Nat.le_refl _)) (StackRanged.nil.reachesIn run) tail hits adj).mono
      (rt.allowedMono ch))

end Spill
end Sonatina.Typed.Lower
