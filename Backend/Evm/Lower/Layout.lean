import Backend.Evm.Steps
import Sonatina.Sequent.Verify
import Sonatina.Sequent.Fuel

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

abbrev V {B : Type u} (_ : B) := Nat
variable {S : Type u}

/-- First spill slot of each memory-resident occurrence in source order. -/
abbrev Slots (Γ : Ctx S) := All (fun _ => Nat) Γ

def width : Ty S → Nat
  | .zero | .one => 0
  | .base _ => 1
  | .sum A B => maxNat (width A) (width B) + 1
  | .tensor A B => width A + width B

def zeros : Nat → List Nat
  | 0 => []
  | n+1 => 0 :: zeros n

/-- The tag precedes padding and the active payload. JUMPI removes the tag
and the chosen arm can discard its padding without shuffling its payload. -/
def enc : (A : Ty S) → Val V A → List Nat
  | .zero, x => PEmpty.elim x
  | .one, _ => []
  | .base _, x => [x]
  | .tensor A B, x => enc A x.1 ++ enc B x.2
  | .sum A B, x =>
    Sum.elim (fun a => 0 :: (zeros (maxNat (width A) (width B) - width A) ++ enc A a))
      (fun b => 1 :: (zeros (maxNat (width A) (width B) - width B) ++ enc B b)) x

theorem zlen : ∀ n, (zeros n).length = n
  | 0 => rfl
  | n+1 => congrArg Nat.succ (zlen n)

theorem len (x y : List Nat) : (x ++ y).length = x.length + y.length := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons a x ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]

theorem cat (x y z : List Nat) : (x ++ y) ++ z = x ++ (y ++ z) := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (List.cons a) ih

theorem nilR (x : List Nat) : x ++ [] = x := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (List.cons a) ih

theorem maxL (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat; split
  · assumption
  · exact Nat.le_refl _

theorem maxR (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat; split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_le (by assumption)

theorem diffAdd {a b : Nat} (h : a ≤ b) : b - a + a = b := by
  obtain ⟨k,rfl⟩ := Nat.le.dest h
  clear h
  rw [Nat.add_comm a k]
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.add_succ k, Nat.succ_sub_succ]; exact congrArg Nat.succ ih

theorem encLength : (A : Ty S) → (x : Val V A) → (enc A x).length = width A
  | .zero, x => PEmpty.elim x
  | .one, _ => rfl
  | .base _, _ => rfl
  | .tensor A B, x => (len _ _).trans (congr (congrArg Nat.add (encLength A x.1)) (encLength B x.2))
  | .sum A B, .inl x => congrArg Nat.succ ((len _ _).trans (by
      rw [zlen, encLength A x]; exact diffAdd (maxL _ _)))
  | .sum A B, .inr x => congrArg Nat.succ ((len _ _).trans (by
      rw [zlen, encLength B x]; exact diffAdd (maxR _ _)))

theorem splitCat {p p' t t' : List Nat} (e : p ++ t = p' ++ t') (h : p.length = p'.length) :
    p = p' ∧ t = t' := by
  induction p generalizing p' with
  | nil => cases p' with | nil => exact ⟨rfl, e⟩ | cons => cases h
  | cons a p ih => cases p' with
    | nil => cases h
    | cons b q =>
      injection e with e1 e2
      obtain ⟨l, r⟩ := ih e2 (Nat.succ.inj h)
      exact ⟨by rw [e1, l], r⟩

theorem encInj : (A : Ty S) → (x y : Val V A) → enc A x = enc A y → x = y
  | .zero, x, _, _ => PEmpty.elim x
  | .base _, _, _, e => by injection e
  | .one, ⟨⟩, ⟨⟩, _ => rfl
  | .sum A _, .inl a, .inl b, e => by
      injection e with _ e
      exact congrArg Sum.inl (encInj A a b (List.append_cancel_left e))
  | .sum _ B, .inr a, .inr b, e => by
      injection e with _ e
      exact congrArg Sum.inr (encInj B a b (List.append_cancel_left e))
  | .sum _ _, .inl _, .inr _, e => by injection e with h _; cases h
  | .sum _ _, .inr _, .inl _, e => by injection e with h _; cases h
  | .tensor A B, x, y, e => by
      obtain ⟨l, r⟩ := splitCat e ((encLength A x.1).trans (encLength A y.1).symm)
      exact Prod.ext (encInj A _ _ l) (encInj B _ _ r)

/-- Size above a pinned suffix. -/
def height (n : Nat) : Ctx S → Nat
  | [] => n
  | A :: Γ => height n Γ + width A

abbrev ctxWidth : Ctx S → Nat := height 0

def stack : {Γ : Ctx S} → Env V Γ → List Nat
  | [], _ => []
  | A :: _, ρ => enc A ρ.1 ++ stack ρ.2

theorem pushed {n k : Nat} {s t : List Nat} (a : s.length = k) (b : t.length = n) :
    (s ++ t).length = n + k := by rw [len, a, b, Nat.add_comm]

theorem heightLen {n : Nat} {F : List Nat} (hf : F.length = n) :
    {Γ : Ctx S} → (ρ : Env V Γ) → (stack ρ ++ F).length = height n Γ
  | [], _ => hf
  | A :: Γ, ρ => by
    change ((enc A ρ.1 ++ stack ρ.2) ++ F).length = _
    rw [cat]
    exact pushed (encLength _ _) (heightLen hf ρ.2)

theorem stack_length {Γ : Ctx S} (ρ : Env V Γ) : (stack ρ).length = ctxWidth Γ := by
  have h := heightLen (F := []) rfl ρ
  rw [nilR] at h
  exact h

theorem heightWidth {S : Type u} (n : Nat) : (Γ : Ctx S) → height n Γ = n + ctxWidth Γ
  | [] => rfl
  | A :: Γ => (congrArg (· + width A) (heightWidth n Γ)).trans (Nat.add_assoc _ _ _)

end Sonatina.Typed.Lower
