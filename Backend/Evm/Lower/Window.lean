import Backend.Evm.Lower.Placement

/-! # Retaining a stack window at entry

Keep the longest suffix of whole values fitting the requested word budget.
Spill the prefix in one contiguous save. The scan carries the remaining
word count so each type contributes its width a constant number of times.
-/

set_option autoImplicit false
namespace Sonatina.Typed.Lower
open Prelude Sequent

universe u
variable {S : Type u} {Γ : Ctx S}

structure Window (Γ : Ctx S) where
  slots : Nat
  height : Nat
  pl : Placement Γ
  code : Closed (ctxWidth Γ) height
  gas : Nat
  sound : ∀ cd (allowed : Access → Prop) (w : World) (ρ : Env V Γ), StackRanged (stack ρ) →
    ∃ w' s, s.length = height ∧ RunsWith code cd allowed (stack ρ) w s w' gas ∧
      Located slots w' s ρ pl ∧ Preserves 0 slots w w' ∧
      nonMemory w' = nonMemory w

namespace Window

private def retained (n : Nat) : (Γ : Ctx S) → Placement Γ
  | [] => ⟨⟩
  | A :: Γ =>
    let below := n - width A
    (.onStack below, retained below Γ)

private theorem onStack (i : Nat) (w : World) (ρ : Env V Γ) :
    Located i w (stack ρ) ρ (retained (ctxWidth Γ) Γ) := by
  induction Γ with
  | nil => exact True.intro
  | cons A Γ ih =>
    change Located i w _ ρ (.onStack (ctxWidth Γ + width A - width A),
      retained (ctxWidth Γ + width A - width A) Γ)
    rw [minusTail]
    exact ⟨⟨[], stack ρ.2, stack_length _, rfl⟩,
      (ih ρ.2).push (enc A ρ.1) (fun _ _ => rfl)⟩

private structure Cut (i : Nat) (Γ : Ctx S) where
  count : Nat
  depth : Nat
  pl : Placement Γ
  size : depth + count = ctxWidth Γ
  split : ∀ ρ : Env V Γ, ∃ xs s : List Nat,
    stack ρ = xs ++ s ∧ xs.length = count ∧ s.length = depth ∧
    ∀ w, Stored w i xs → Located (i + count) w s ρ pl

private def keep (i : Nat) : Cut i Γ :=
  ⟨0,ctxWidth Γ,retained (ctxWidth Γ) Γ,rfl,fun ρ =>
    ⟨[],stack ρ,rfl,rfl,stack_length _,fun w _ => onStack i w ρ⟩⟩

private def prefixSlot {i : Nat} {A : Ty S} (tail : Cut (i + width A) Γ) :
    Cut i (A :: Γ) :=
  ⟨width A + tail.count, tail.depth, (.inMem i,tail.pl), by
    rw [Nat.add_comm (width A), ← Nat.add_assoc,tail.size]; rfl, by
    intro ρ
    obtain ⟨xs,s,eq,hx,hs,ok⟩ := tail.split ρ.2
    refine ⟨enc A ρ.1 ++ xs, s, ?_, by rw [len,encLength,hx],hs,?_⟩
    · rw [cat, ← eq]; rfl
    · intro w store
      obtain ⟨left,right⟩ := Stored.append.mp store
      rw [encLength] at right
      rw [← Nat.add_assoc]
      exact ⟨⟨left,by rw [encLength]; exact Nat.le_add_right _ _⟩,ok w right⟩⟩

private def scan (limit i n : Nat) : (Γ : Ctx S) → Cut i Γ
  | [] => keep i
  | A :: Γ =>
    if n ≤ limit then keep i
    else prefixSlot (scan limit (i + width A) (n - width A) Γ)

private theorem reindex {n m h : Nat} {f : Closed n h} {cd allow s w t v gas}
    (e : n = m) (run : RunsWith f cd allow s w t v gas) :
    RunsWith (cast (congrArg (fun k => Closed k h) e) f) cd allow s w t v gas := by
  cases e
  exact run

private def emit (cut : Cut 0 Γ) (p : Save 0 cut.count cut.depth) : Window Γ :=
  ⟨cut.count,cut.depth,cut.pl,cast (congrArg (fun n => Closed n cut.depth) cut.size) p.code,
    p.gas,by
      intro cd allowed w ρ ranged
      obtain ⟨xs,s,eq,hx,hs,ok⟩ := cut.split ρ
      rw [eq] at ranged ⊢
      obtain ⟨w',run,stored,pr,stable⟩ := p.sound hx hs ranged cd allowed w
      have valid := ok w' stored
      rw [Nat.zero_add] at valid pr
      exact ⟨w',s,hs,reindex cut.size run,valid,pr,stable⟩⟩

end Window

def window (limit : Nat) (Γ : Ctx S) : Option (Window Γ) :=
  let cut := Window.scan limit 0 (ctxWidth Γ) Γ
  (save 0 cut.count cut.depth).map (Window.emit cut)

end Sonatina.Typed.Lower
