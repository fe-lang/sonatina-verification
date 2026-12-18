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
namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

universe u
variable {S : Type u} {Γ Γ₁ Θ : Ctx S} {n : Nat} {w t : World} {s : List Nat}

/-- Stack offsets count words below the binding. Slot indices count
from the start of the spill region, independent of stack height. -/
inductive Location where
  | onStack (below : Nat)
  | inMem (slot : Nat)

abbrev Placement (Γ : Ctx S) := All (fun _ => Location) Γ

/-- Count the words above a suffix of known length. -/
theorem minusTail (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,Nat.succ_sub_succ,ih]

def Location.Holds (next : Nat) (w : World) (s xs : List Nat) : Location → Prop
  | .onStack b => ∃ l r : List Nat, r.length = b ∧ s = l ++ (xs ++ r)
  | .inMem i => Stored w i xs ∧ i + xs.length ≤ next

def Located (next : Nat) (w : World) (s : List Nat) :
    {Γ : Ctx S} → Env V Γ → Placement Γ → Prop
  | [], _, _ => True
  | A :: _, ρ, pl => Location.Holds next w s (enc A ρ.1) pl.1 ∧ Located next w s ρ.2 pl.2

theorem Located.split {ρ : Env V Θ} {pl : Placement Θ}
    (h : Located n w s ρ pl) {ov : Bool} (c : Sep ov Γ Γ₁ Θ) :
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

structure Keeps (n slots : Nat) (w t : World) : Prop where
  live : ∀ {i xs}, i + List.length xs ≤ n → Stored w i xs → Stored t i xs
  high : ∀ a, addr slots ≤ a → t.memory a = w.memory a

variable {slots : Nat} {dst : World}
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


theorem Located.keep {ρ : Env V Γ} {pl : Placement Γ} {m : Nat}
    (h : Located n w s ρ pl) (pr : Keeps n slots w t) (le : n ≤ m) :
    Located m t s ρ pl := by
  induction Γ with
  | nil => exact True.intro
  | cons A Γ ih =>
    refine ⟨?_,ih h.2⟩
    have head := h.1
    generalize pl.1 = loc at head ⊢
    cases loc with
    | onStack b => exact head
    | inMem i => exact ⟨pr.live head.2 head.1,Nat.le_trans head.2 le⟩

/-- Tensor locations project in opposite directions on the stack and in
memory. Destructuring an existing binding emits no instructions. -/
def Location.fields (A B : Ty S) : Location → Placement [A,B]
  | .onStack h => (.onStack (h + width B),.onStack h,⟨⟩)
  | .inMem i => (.inMem i,.inMem (i + width A),⟨⟩)

variable {A B : Ty S}

def Placement.fields (loc : Location) (mask : Thin Γ₁ [A,B]) (pl : Placement Γ) :
    Placement (Γ₁ ++ Γ) :=
  All.append (mask.select (loc.fields A B)) pl

private theorem Located.select {ρ : Env V Γ} {pl : Placement Γ} (hold : Located n w s ρ pl)
    (mask : Thin Γ₁ Γ) : Located n w s (mask.select ρ) (mask.select pl) := by
  induction mask with
  | nil => exact True.intro
  | keep _ ih => exact ⟨hold.1,ih hold.2⟩
  | skip _ ih => exact ih hold.2

private theorem Located.append {ρ : Env V Γ} {pl : Placement Γ} {δ : Env V Γ₁} {p : Placement Γ₁}
    (head : Located n w s δ p) (tail : Located n w s ρ pl) :
    Located n w s (All.append δ ρ) (All.append p pl) := by
  induction Γ₁ with
  | nil => exact tail
  | cons A Γ₁ ih => exact ⟨head.1,ih head.2⟩

theorem Located.fields {loc : Location} {ρ : Env V Γ} {pl : Placement Γ}
    {v : Val V (.tensor A B)} (mask : Thin Γ₁ [A,B])
    (head : Location.Holds n w s (enc (.tensor A B) v) loc) (tail : Located n w s ρ pl) :
    Located n w s (All.append (mask.select (v.1,v.2,⟨⟩)) ρ) (Placement.fields loc mask pl) := by
  refine append (select ?_ mask) tail
  cases loc with
  | inMem i =>
    obtain ⟨mem,bound⟩ := head
    have parts := Stored.append (xs := enc A v.1) (ys := enc B v.2) |>.mp mem
    rw [encLength] at parts bound
    refine ⟨⟨parts.1,?_⟩,⟨parts.2,?_⟩,True.intro⟩
    · rw [encLength]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) bound
    · rw [encLength,Nat.add_assoc]; exact bound
  | onStack h =>
    obtain ⟨l,r,hr,eq⟩ := head
    dsimp only [enc] at eq
    rw [cat (enc A v.1)] at eq
    exact ⟨⟨l,enc B v.2 ++ r,pushed (encLength B v.2) hr,eq⟩,
      ⟨l ++ enc A v.1,r,hr,eq.trans (cat _ _ _).symm⟩,True.intro⟩

end Sonatina.Typed.Lower
