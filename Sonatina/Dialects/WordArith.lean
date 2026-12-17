import Sonatina.Dialects.Word
import Sonatina.Sequent

/-! # Modular arithmetic at one selected base sort

The other sorts and their interpretations remain free. Comparisons produce
the structural sum of two units, with the right injection representing true. -/

set_option autoImplicit false
set_option genInjectivity false

universe s v

namespace Sonatina.Sequent

variable {Base : Type s}

inductive WordArith (w : Base) : Ty Base → Ty Base → Type where
  | zero : WordArith w .one (.base w)
  | one : WordArith w .one (.base w)
  | literal (n : Nat) : WordArith w .one (.base w)
  | add : WordArith w (.tensor (.base w) (.base w)) (.base w)
  | mul : WordArith w (.tensor (.base w) (.base w)) (.base w)
  | sub : WordArith w (.tensor (.base w) (.base w)) (.base w)
  | div : WordArith w (.tensor (.base w) (.base w)) (.base w)
  | mod : WordArith w (.tensor (.base w) (.base w)) (.base w)
  | lt : WordArith w (.tensor (.base w) (.base w)) (.sum .one .one)
  | gt : WordArith w (.tensor (.base w) (.base w)) (.sum .one .one)
  | eq : WordArith w (.tensor (.base w) (.base w)) (.sum .one .one)
  | iszero : WordArith w (.base w) (.sum .one .one)
  | pred : WordArith w (.base w) (.base w)

namespace WordArith

abbrev Bit : Ty Base := .sum .one .one

abbrev sig (w : Base) : Sig := ⟨Base, WordArith w, fun _ _ => Empty⟩

def prev (x : Nat) := match wrap256 x with
  | 0 => wordMod - 1
  | n+1 => n

/-- Only the designated word carrier needs a numeric interpretation. -/
def ops {w : Base} {V : Base → Type v} (iso : Prelude.Iso (V w) Nat) : PureOp (sig w) V
  | _, _, .zero, _ => iso.inv 0
  | _, _, .one, _ => iso.inv 1
  | _, _, .literal n, _ => iso.inv (wrap256 n)
  | _, _, .add, x => iso.inv (wrap256 (iso.to x.1 + iso.to x.2))
  | _, _, .mul, x => iso.inv (wrap256 (iso.to x.1 * iso.to x.2))
  | _, _, .sub, x => iso.inv (wrap256 (wordMod + wrap256 (iso.to x.1) - wrap256 (iso.to x.2)))
  | _, _, .div, x => iso.inv (wrap256 (iso.to x.1) / wrap256 (iso.to x.2))
  | _, _, .mod, x =>
    let b := wrap256 (iso.to x.2)
    iso.inv (if b = 0 then 0 else wrap256 (iso.to x.1) % b)
  | _, _, .lt, x => if wrap256 (iso.to x.1) < wrap256 (iso.to x.2) then .inr ⟨⟩ else .inl ⟨⟩
  | _, _, .gt, x => if wrap256 (iso.to x.2) < wrap256 (iso.to x.1) then .inr ⟨⟩ else .inl ⟨⟩
  | _, _, .eq, x => if wrap256 (iso.to x.1) = wrap256 (iso.to x.2) then .inr ⟨⟩ else .inl ⟨⟩
  | _, _, .iszero, x => if wrap256 (iso.to x) = 0 then .inr ⟨⟩ else .inl ⟨⟩
  | _, _, .pred, x => iso.inv (prev (iso.to x))

private def ofEq {A : Type} (h : A = Nat) : Prelude.Iso A Nat :=
  h.symm ▸ (⟨id, id, fun _ => rfl, fun _ => rfl⟩ : Prelude.Iso Nat Nat)

/-- With a natural-number carrier the conversions reduce to the identity. -/
abbrev nat {w : Base} {V : Base → Type} (h : V w = Nat) : PureOp (sig w) V :=
  ops (ofEq h)

end WordArith

end Sonatina.Sequent
