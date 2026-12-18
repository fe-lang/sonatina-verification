import Backend.Evm.Lower.Resident

/-! # Relative subroutines and open requests -/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower.Calls
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {R : Type r} {E : Type err}
  {rt : Runtime L R E} {watch : E → Prop} {op : L.Eff A B}

def resumeAt {S : Type u} {B : Ty S} (ret : Nat) (suffix : List Nat) (data : Bytes) :
    Relational.Out R E (Val V B) → Result
  | .inl _ => .abort data
  | .inr (x,_) => .resume ret (enc B x ++ suffix)

/-- Compiled once at relative depth zero. Stack headroom at the call
instruction justifies a placement over the entire caller suffix. -/
structure Routine (rt : Runtime L R E) (op : L.Eff A B) (watch : E → Prop := fun _ => False) where
  body : Fragment (1+width A) none ⟨[],[]⟩
  sound : ∀ {code pc stop n}, Placed (body.shift n) code pc stop ⟨⟩ →
    ∀ (ret : Nat) (suffix : List Nat), suffix.length = n →
    ∀ (x : Val V A) {cd sent w data out}, rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = out → rt.Refines sent cd w → good rt data out →
    ∃ dst, changes rt cd sent w dst out ∧
      Finishes cd code (rt.Allowed sent) ⟨pc,enc A x ++ ret :: suffix,w⟩ none
        (resumeAt (B := B) ret suffix data out) dst
  trap : ∀ {code pc stop n}, Placed (body.shift n) code pc stop ⟨⟩ →
    ∀ (ret : Nat) (suffix : List Nat), suffix.length = n →
    ∀ (x : Val V A) {cd sent w e}, rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = .inl e → rt.Refines sent cd w → watch e →
    AtForbidden cd code (rt.Allowed sent) ⟨pc,enc A x ++ ret :: suffix,w⟩

def Routine.entry (r : Routine rt op watch) : Entry := ⟨_,r.body⟩

end Sonatina.Typed.Lower.Calls
