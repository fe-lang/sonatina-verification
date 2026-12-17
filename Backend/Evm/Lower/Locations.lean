import Backend.Evm.Lower.Placement

/-!
# Physical locations of immutable operands

A stack location counts words below the payload. Pushing another operand
does not change the location. A memory location names the first slot.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

universe u
variable {S : Type u} {Γ Δ Θ : Ctx S} {n : Nat} {w t : World} {s : List Nat}

/-- Count the words above a suffix of known length. -/
theorem minusTail (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,Nat.succ_sub_succ,ih]

def Slots.place : {Γ : Ctx S} → Slots Γ → Placement Γ
  | [], _ => ⟨⟩
  | _ :: _, pl => (.inMem pl.1, Slots.place pl.2)

def Location.Holds (next : Nat) (w : World) (s xs : List Nat) : Location → Prop
  | .onStack b => ∃ l r : List Nat, r.length = b ∧ s = l ++ (xs ++ r)
  | .inMem i => Stored w i xs ∧ i + xs.length ≤ next

def Located (next : Nat) (w : World) (s : List Nat) :
    {Γ : Ctx S} → Env V Γ → Placement Γ → Prop
  | [], _, _ => True
  | A :: _, ρ, pl => Location.Holds next w s (enc A ρ.1) pl.1 ∧ Located next w s ρ.2 pl.2

theorem SlotsHold.located {ρ : Env V Γ} {pl : Slots Γ} (h : SlotsHold n w ρ pl)
    (s : List Nat) : Located n w s ρ (Slots.place pl) := by
  induction Γ with
  | nil => exact True.intro
  | cons A Γ ih => exact ⟨⟨h.1,by rw [encLength]; exact h.2.1⟩,ih h.2.2⟩

theorem Located.split {ρ : Env V Θ} {pl : Placement Θ}
    (h : Located n w s ρ pl) {ov : Bool} (c : Sep ov Γ Δ Θ) :
    Located n w s (c.split ρ).1 (c.split pl).1 ∧
    Located n w s (c.split ρ).2 (c.split pl).2 := by
  induction c with
  | nil => exact ⟨True.intro,True.intro⟩
  | left _ ih =>
    have tail := ih h.2
    exact ⟨⟨h.1,tail.1⟩,tail.2⟩
  | right _ ih =>
    have tail := ih h.2
    exact ⟨tail.1,h.1,tail.2⟩
  | both _ ih =>
    have tail := ih h.2
    exact ⟨⟨h.1,tail.1⟩,h.1,tail.2⟩

private theorem Location.Holds.push {xs : List Nat} {loc : Location}
    (h : Location.Holds n w s xs loc) (p : List Nat)
    (pr : ∀ a, 64 ≤ a → t.memory a = w.memory a) : Location.Holds n t (p ++ s) xs loc := by
  cases loc with
  | inMem => exact ⟨h.1.scratch pr,h.2⟩
  | onStack =>
    obtain ⟨l,r,e,hle⟩ := h
    exact ⟨p ++ l,r,e,by rw [cat,hle]⟩

theorem Located.push {ρ : Env V Γ} {pl : Placement Γ}
    (h : Located n w s ρ pl) (p : List Nat)
    (pr : ∀ a, 64 ≤ a → t.memory a = w.memory a) : Located n t (p ++ s) ρ pl := by
  induction Γ with
  | nil => exact True.intro
  | cons A Γ ih => exact ⟨h.1.push p pr,ih h.2⟩

end Sonatina.Typed.Lower
