import Backend.Evm.Lower.Slots
import Backend.Evm.Lower.Operands

/-!
# Placement of immutable bindings

An environment kept entirely on the stack has the implicit layout of
`stack`. When it is evacuated, its layout is an ordered environment of
first-slot indices. A shared occurrence projects the very same index
into both children. The frontier bounds every live slot, including
captures held across a call or a back-edge.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

universe u
variable {S : Type u} {Γ Δ Θ : Ctx S} {n m : Nat} {w t : World}

/-- Stack offsets count words below the binding. Slot indices count
from the start of the spill region, independent of stack height. -/
inductive Location where
  | onStack (below : Nat)
  | inMem (slot : Nat)

abbrev Placement (Γ : Ctx S) := All (fun _ => Location) Γ

def SlotsHold (next : Nat) (w : World) : {Γ : Ctx S} → Env V Γ → Slots Γ → Prop
  | [], _, _ => True
  | A :: _, ρ, pl => Stored w pl.1 (enc A ρ.1) ∧ pl.1 + width A ≤ next ∧
      SlotsHold next w ρ.2 pl.2

theorem SlotsHold.split {ρ : Env V Θ} {pl : Slots Θ}
    (h : SlotsHold n w ρ pl) {ov : Bool} (c : Sep ov Γ Δ Θ) :
    SlotsHold n w (c.split ρ).1 (c.split pl).1 ∧ SlotsHold n w (c.split ρ).2 (c.split pl).2 := by
  induction c with
  | nil => exact ⟨True.intro,True.intro⟩
  | left _ ih =>
    have tail := ih h.2.2
    exact ⟨⟨h.1,h.2.1,tail.1⟩,tail.2⟩
  | right _ ih =>
    have tail := ih h.2.2
    exact ⟨tail.1,h.1,h.2.1,tail.2⟩
  | both _ ih =>
    have tail := ih h.2.2
    exact ⟨⟨h.1,h.2.1,tail.1⟩,h.1,h.2.1,tail.2⟩

theorem SlotsHold.scratch {ρ : Env V Γ} {pl : Slots Γ} (h : SlotsHold n w ρ pl)
    (pr : ∀ a, 64 ≤ a → t.memory a = w.memory a) : SlotsHold n t ρ pl := by
  induction Γ with
  | nil => exact True.intro
  | cons A Γ ih => exact ⟨h.1.scratch pr,h.2.1,ih h.2.2⟩

/-- Fresh input slots, consecutively in ABI stack order. -/
def Slots.fresh (start : Nat) : (Γ : Ctx S) → Slots Γ
  | [] => ⟨⟩
  | A :: Γ => (start, fresh (start + width A) Γ)

theorem SlotsHold.fresh {w : World} {i n : Nat} {ρ : Env V Γ}
    (stored : Stored w i (stack ρ)) (bound : i + ctxWidth Γ ≤ n) :
    SlotsHold n w ρ (Slots.fresh i Γ) := by
  induction Γ generalizing i with
  | nil => exact True.intro
  | cons A Γ ih =>
    change Stored w i (enc A ρ.1 ++ stack ρ.2) at stored
    have pieces := Stored.append.mp stored
    rw [encLength] at pieces
    change i + (ctxWidth Γ + width A) ≤ n at bound
    rw [Nat.add_comm (ctxWidth Γ), ← Nat.add_assoc] at bound
    exact ⟨pieces.1,Nat.le_trans (Nat.le_add_right _ _) bound,ih pieces.2 bound⟩

end Sonatina.Typed.Lower
