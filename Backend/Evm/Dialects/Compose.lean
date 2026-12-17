import Backend.Evm.Lower.Interface
import Sonatina.Dialects.Compose

/-! # Compiling dialect sums

A component sees exactly the enclosing runtime restricted along its
injection. Both components therefore use the same world relation, access
policy and stop convention. Only the request and its contract are retagged. -/

set_option autoImplicit false
set_option genInjectivity false

universe u p p₁ p₂ e e₁ e₂ r err

namespace Sonatina.Typed.Lower
open Sequent

variable {B : Type u}
  {P₁ : Ty B → Ty B → Type p₁} {P₂ : Ty B → Ty B → Type p₂}
  {E₁ : Ty B → Ty B → Type e₁} {E₂ : Ty B → Ty B → Type e₂}
  {P : Ty B → Ty B → Type p} {F : Ty B → Ty B → Type e}
  {R : Type r} {E : Type err}

/-- A pure compiler can be combined independently of the effect vocabulary. -/
def PureCompiler.sum {f : PureOp ⟨B,P₁,E₁⟩ V} {g : PureOp ⟨B,P₂,E₂⟩ V}
    (left : PureCompiler (L := ⟨B,P₁,E₁⟩) f) (right : PureCompiler (L := ⟨B,P₂,E₂⟩) g) :
    PureCompiler (L := ⟨B, (Sig.sum P₁ E₁ P₂ E₂).Pure, F⟩)
      (PureOp.sum f g)
  | _, _, .inl op, h => (left op h).map fun p => ⟨p.code,p.gas,p.sound⟩
  | _, _, .inr op, h => (right op h).map fun p => ⟨p.code,p.gas,p.sound⟩

def Runtime.restrict (rt : Runtime ⟨B,P,F⟩ R E)
    (ι : {A C : Ty B} → E₁ A C → F A C) : Runtime ⟨B,P₁,E₁⟩ R E where
  machine a := rt.machine (⟨ι a.1.op,a.1.arg⟩,a.2)
  spec := ⟨fun a => rt.spec.Pre (⟨ι a.1.op,a.1.arg⟩,a.2),
           fun a => rt.spec.Post (⟨ι a.1.op,a.1.arg⟩,a.2)⟩
  ev a := rt.ev (⟨ι a.1.op,a.1.arg⟩,a.2)
  Refines := rt.Refines
  Change := rt.Change
  Reverts := rt.Reverts
  Allowed := rt.Allowed
  allowedMono := rt.allowedMono
  refl := rt.refl
  trans := rt.trans

private def Reply.inject (rt : Runtime ⟨B,P,F⟩ R E)
    (ι : {A C : Ty B} → E₁ A C → F A C) {h : Nat} :
    {A C : Ty B} → {op : E₁ A C} → Reply (rt.restrict (P₁ := P₁) ι) h op → Reply rt h (ι op)
  | _, _, _, .returning f g ok safe => .returning f g ok safe
  | _, _, _, .abort f g ok => .abort f g ok

def EffectCompiler.sum (rt : Runtime (Sig.sum P₁ E₁ P₂ E₂) R E)
    (left : EffectCompiler (rt.restrict (P₁ := P₁) (E₁ := E₁) Sum.inl))
    (right : EffectCompiler (rt.restrict (P₁ := P₂) (E₁ := E₂) Sum.inr)) :
    EffectCompiler rt
  | _, _, .inl op, h => (left op h).map fun p => ⟨p.reply.inject rt Sum.inl⟩
  | _, _, .inr op, h => (right op h).map fun p => ⟨p.reply.inject rt Sum.inr⟩

end Sonatina.Typed.Lower
