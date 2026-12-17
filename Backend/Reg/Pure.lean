import Backend.Reg.Interface
import Backend.Reg.Primitives

/-! # Tagged register primitives

A compiler proves its interpretation on well-tagged inputs. Raw instructions
are total even on ill-tagged registers, which lowering excludes. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg
open Prelude Sequent

universe u v e e₁ e₂ p₁ p₂

def silent (L : Sig) (V : L.Base → Type v) : Backend.Runtime regMachine L V Unit Unit where
  machine := fun _ => .inl ()
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines := fun _ _ _ => True
  Change := fun _ _ s t => t = s
  Reverts := fun _ _ => False
  Allowed := fun _ _ => False
  allowedMono _ _ h := h
  refl := rfl
  trans h k := k.trans h

variable {S : Type u}

def PureCompiler.sum {V : S → Type v} {enc : Encoding V}
    {P₁ : Ty S → Ty S → Type p₁} {P₂ : Ty S → Ty S → Type p₂}
    {E₁ : Ty S → Ty S → Type e₁} {E₂ : Ty S → Ty S → Type e₂}
    {F : Ty S → Ty S → Type e}
    {f : PureOp ⟨S,P₁,E₁⟩ V} {g : PureOp ⟨S,P₂,E₂⟩ V}
    (left : PureCompiler (L := ⟨S,P₁,E₁⟩) enc f)
    (right : PureCompiler (L := ⟨S,P₂,E₂⟩) enc g) :
    PureCompiler (L := ⟨S,(Sig.sum P₁ E₁ P₂ E₂).Pure,F⟩) enc (PureOp.sum f g)
  | _, _, .inl op => (left op).map fun p => ⟨p.run,p.sound⟩
  | _, _, .inr op => (right op).map fun p => ⟨p.run,p.sound⟩

set_option backward.match.sparseCases false in
def RegVal.num : RegVal → Nat
  | .nat n => n
  | _ => 0

set_option backward.match.sparseCases false in
def RegVal.flag : RegVal → Bool
  | .bool b => b
  | _ => false

set_option backward.match.sparseCases false in
private def RegVal.bin (f : Nat → Nat → RegVal) : RegVal → RegVal
  | .pair x y => f x.num y.num
  | _ => .unit

abbrev numeral {B : Type u} : B → Type := fun _ => Nat

abbrev numbers {B : Type u} : Encoding (numeral (B := B)) := fun _ => RegVal.nat

/-- Word operations use the chosen source modulus. Ordinary natural-number
registers impose no such modulus. -/
def compileWord {F : Ty S → Ty S → Type e} (w : S) :
    PureCompiler (L := ⟨S,WordArith w,F⟩) numbers (WordArith.nat (V := numeral) (w := w) rfl)
  | _, _, .zero => some ⟨fun _ => .nat 0,fun _ => rfl⟩
  | _, _, .one => some ⟨fun _ => .nat 1,fun _ => rfl⟩
  | _, _, .literal n => some ⟨fun _ => .nat (wrap256 n),fun _ => rfl⟩
  | _, _, .add => some ⟨RegVal.bin (fun x y => .nat (wrap256 (x+y))),fun _ => rfl⟩
  | _, _, .mul => some ⟨RegVal.bin (fun x y => .nat (wrap256 (x*y))),fun _ => rfl⟩
  | _, _, .sub => some ⟨RegVal.bin (fun x y =>
      .nat (wrap256 (wordMod + wrap256 x - wrap256 y))),fun _ => rfl⟩
  | _, _, .div => some ⟨RegVal.bin (fun x y => .nat (wrap256 x / wrap256 y)),fun _ => rfl⟩
  | _, _, .mod => some ⟨RegVal.bin (fun x y =>
      .nat (if wrap256 y = 0 then 0 else wrap256 x % wrap256 y)),fun _ => rfl⟩
  | _, _, .lt => some ⟨RegVal.bin (fun x y =>
      numbers.val (WordArith.Bit (Base := S))
        (if wrap256 x < wrap256 y then .inr () else .inl ())),fun _ => rfl⟩
  | _, _, .gt => some ⟨RegVal.bin (fun x y =>
      numbers.val (WordArith.Bit (Base := S))
        (if wrap256 y < wrap256 x then .inr () else .inl ())),fun _ => rfl⟩
  | _, _, .eq => some ⟨RegVal.bin (fun x y =>
      numbers.val (WordArith.Bit (Base := S))
        (if wrap256 x = wrap256 y then .inr () else .inl ())),fun _ => rfl⟩
  | _, _, .iszero => some ⟨fun x =>
      numbers.val (WordArith.Bit (Base := S))
        (if wrap256 x.num = 0 then .inr () else .inl ()),fun _ => rfl⟩
  | _, _, .pred => some ⟨fun x => .nat (WordArith.prev x.num),fun _ => rfl⟩

def tags : Encoding Value
  | .nat => RegVal.nat
  | .bool => RegVal.bool

def compileScalar {F : Ty Kind → Ty Kind → Type e} :
    PureCompiler (L := ⟨Kind,Scalar,F⟩) tags Scalar.ops
  | _, _, .constant n => some ⟨fun _ => .nat n,fun _ => rfl⟩
  | _, _, .pred => some ⟨fun x => .nat x.num.pred,fun _ => rfl⟩
  | _, _, .succ => some ⟨fun x => .nat x.num.succ,fun _ => rfl⟩
  | _, _, .iszero => some ⟨fun x =>
      tags.val (.sum .one .one) (Scalar.bit (Nat.beq x.num 0)),fun _ => rfl⟩
  | _, _, .test => some ⟨fun x =>
      tags.val (.sum .one .one) (Scalar.bit x.flag),fun _ => rfl⟩

end Sonatina.Reg
