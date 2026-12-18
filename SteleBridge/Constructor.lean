import SteleBridge.Certify

/-! # Deployment observations over an executable prefix and a byte suffix -/
set_option autoImplicit false
namespace SteleBridge.Ctor
open Sonatina EvmBridge

noncomputable def cd (x : Tx) (tail : Bytes) := { inputs x ∅ with codeTail := tail }
noncomputable def world (x : Tx) : World :=
  { World.entry (persistentAt x.σ x.I.codeOwner) with transient := transientAt x.σ x.I.codeOwner }

def Matched (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl) (args : List Stele.Value)
    (runtime : Stele.Store → ByteArray) : Prop :=
  Stele.typedConstructorRefinementFor cfg c args x.σ x.σ₀ x.gas x.A x.I runtime

variable {x : Tx} {cfg : Stele.Config} {c : Stele.ContractDecl} {args : List Stele.Value}
    {runtime : Stele.Store → ByteArray} {code : List Opcode} {tail : Bytes}
    {P : Access → Prop} {g : Nat}

private theorem small (bytes : x.I.code = image code tail) (size : x.I.code.size < wordMod) :
    (encode code).length < wordMod := by
  have n : (image code tail).data.toList.length < wordMod := by
    rw [← bytes, Array.length_toList]
    exact size
  rw [image_data, List.length_append] at n
  exact lt_of_le_of_lt (Nat.le_add_right _ _) n

private theorem rel (x : Tx) (tail : Bytes) : EnvRel (cd x tail) x.I (cd x tail).codeTail := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := frameData_rel x.I
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  repeat' first | exact rfl | constructor
  change valOf ∅ = fun _ => 0
  funext n
  change (Reasoning.Immutables.wordsOf ∅ n).toNat = 0
  simp [Reasoning.Immutables.wordsOf]

theorem success {st tr logs f s}
    (env : x.I.perm = true) (bytes : x.I.code = EvmBridge.image code tail)
    (size : x.I.code.size < wordMod)
    (run : ∃ v, (v = none ∨ v = some []) ∧
      Stele.steleCtorExec cfg c args x.σ x.σ₀ x.gas x.A x.I (.returned f s v))
    (fit : Stele.immutablesFit c f.immutables)
    (store : ExactAccount x.I.codeOwner x.σ (cd x tail).present st tr s.accountMap)
    (path : Machine.EndsIn (cd x tail) code P ⟨0,[],world x⟩ g
      (.returned (runtime f.immutables).data.toList st logs tr)) :
    Matched x cfg c args runtime := by
  have perm : PermRel P x.I := ⟨fun _ _ => env,fun _ => env,fun _ _ => env⟩
  rcases endsIn_to_Ξ_image (cd := cd x tail) x ⟨small bytes size, bytes, rel x tail⟩ (inputs_entry x ∅) (inputs_balance x ∅) perm path with
    ⟨_,low⟩ | ⟨_,_,_,res,_,_,acc,_⟩
  · exact .outOfGas low
  · obtain ⟨_,rfl|rfl,h⟩ := run
    · exact .execution rfl h (.success res rfl (acc.unique store) (by simp)) fit
    · exact .execution rfl h (.successVoidReturn res rfl (acc.unique store) (by simp)) fit

theorem failure
    (env : x.I.perm = true) (bytes : x.I.code = EvmBridge.image code tail)
    (size : x.I.code.size < wordMod)
    (run : Stele.steleCtorExec cfg c args x.σ x.σ₀ x.gas x.A x.I .reverted)
    (path : Machine.EndsIn (cd x tail) code P ⟨0,[],world x⟩ g (.reverted [])) :
    Matched x cfg c args runtime := by
  have perm : PermRel P x.I := ⟨fun _ _ => env,fun _ => env,fun _ _ => env⟩
  rcases endsIn_to_Ξ_image (cd := cd x tail) x ⟨small bytes size, bytes, rel x tail⟩ (inputs_entry x ∅) (inputs_balance x ∅) perm path with
    ⟨_,low⟩ | ⟨_,res,_⟩
  · exact .outOfGas low
  · exact .execution rfl run (.revert res rfl) trivial

theorem oog {m}
    (env : x.I.perm = true) (bytes : x.I.code = EvmBridge.image code tail)
    (size : x.I.code.size < wordMod)
    (path : Machine.ReachesIn (cd x tail) code P ⟨0,[],world x⟩ g m)
    (low : 22100 * x.gas.toNat < g) :
    Matched x cfg c args runtime := by
  have perm : PermRel P x.I := ⟨fun _ _ => env,fun _ => env,fun _ _ => env⟩
  exact .outOfGas (reachesIn_to_Ξ_oog_image (cd := cd x tail) x ⟨small bytes size, bytes, rel x tail⟩ (inputs_entry x ∅) (inputs_balance x ∅) perm path low)

end SteleBridge.Ctor
