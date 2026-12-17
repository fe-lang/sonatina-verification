import SteleBridge.Admission
import SteleBridge.Runtime
import EvmBridge.Prefix

/-!
# From finite source observations to quantified runtime refinement

The source obligation ranges over successful *fuel approximants*. It has no
gas parameter, code, PC, or assumption of termination. The backend accounts
for every missing limit by a family of confined prefixes.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele EvmBridge

abbrev Scalar := Command L [Pair] []
abbrev Reply := Relational.Out State Unit (ExitVal Frontend.Stele.V [Pair])

/-- The only source observations matched by a local empty revert. -/
inductive Failure : Stele.ExecResult → Prop
  | unmatched : Failure .noMatch
  | malformed : Failure .decodingFailed
  | guard : Failure .reverted

/-- An observation of a finite source run. The representation of storage
depends on whether there is an executing account. -/
def Observes (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (memory : Storage → Ethereum.AccountMap → Prop) : Reply → Prop
  | .inl _ => ∃ r abi, Stele.steleExec cfg c ∅ x.σ x.σ₀ x.gas x.A x.I r abi ∧ Failure r
  | .inr (z,t) => ∃ f s v abi,
    Stele.steleExec cfg c ∅ x.σ x.σ₀ x.gas x.A x.I (.returned f s v) abi ∧
    memory t.store s.accountMap ∧
    Stele.returnDataEquiv ⟨(encodePair (ExitVal.get z)).toArray⟩ v abi

def Corresponds (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (d : Scalar) (s : State) (memory : Storage → Ethereum.AccountMap → Prop) : Prop :=
  ∀ k out, d.eval (ElgotModel.fuel machine ops) ⟨⟩ s k = some out →
    Observes x cfg c memory out

variable {x : Tx} {c : Stele.ContractDecl} {layout : Layout}
  {cfg : Stele.Config} {code : List Opcode}

theorem failed {memory : Storage → Ethereum.AccountMap → Prop} {gas data}
    (obs : Observes x cfg c memory (.inl ()))
    (res : x.result = .ok (.revert gas data)) : x.Matched cfg c := by
  obtain ⟨r,abi,run,kind⟩ := obs
  refine ⟨r,abi,run,?_⟩
  cases kind with
  | unmatched => exact .noMatch res rfl
  | malformed => exact .decodingFailed res rfl
  | guard => exact .revert res rfl

theorem Tx.Matched.toRefinement (h : x.Matched cfg c) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  obtain ⟨_,_,run,eq⟩ := h
  exact .execution rfl run eq

noncomputable def initial (x : Tx) (st : Storage) (r w : Bool) : State :=
  ⟨callFields (frameData x.I),st,fun _ => r,fun _ => w,hashPair (frameData x.I),true⟩

def Watched (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (memory : Storage → Ethereum.AccountMap → Prop) : Static.Out → Prop
  | .inl true => ∃ abi, Stele.steleExec cfg c ∅ x.σ x.σ₀ x.gas x.A x.I .staticViolation abi
  | .inl false => Observes x cfg c memory (.inl ())
  | .inr p => Observes x cfg c memory (.inr p)

def Stored (cfg : Stele.Config) (c : Stele.ContractDecl) (d : Scalar) : Prop :=
  ∀ x : Tx, x.I.calldata.size < Ethereum.UInt256.size →
    ∀ st, ExactStorage x.I.codeOwner x.σ st x.σ →
    if x.I.perm then
      Corresponds x cfg c d (initial x st true true) (ExactStorage x.I.codeOwner x.σ)
    else ∀ k out,
      d.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ (initial x st true true) k = some out →
      Watched x cfg c (ExactStorage x.I.codeOwner x.σ) out

def Passive (cfg : Stele.Config) (c : Stele.ContractDecl) (d : Scalar) : Prop :=
  ∀ x : Tx, x.I.calldata.size < Ethereum.UInt256.size →
    if x.I.perm then
      Corresponds x cfg c d (initial x (fun _ => 0) false false) (fun _ σ => x.σ = σ)
    else ∀ k out,
      d.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ (initial x (fun _ => 0) false false) k = some out →
      Watched x cfg c (fun _ σ => x.σ = σ) out

/-- Execution either has a finite source observation or gives arbitrarily
long prefixes. This split requires no total contract for loop bodies. -/
theorem alternatives (d : Scalar) (s : State) :
    (∃ out, Nonempty (d.eval (ElgotModel.rel machine ops) ⟨⟩ s out)) ∨
    (∀ k, d.eval (ElgotModel.fuel machine ops) ⟨⟩ s k = none) := by
  by_cases term : ∃ out, Nonempty (d.eval (ElgotModel.rel machine ops) ⟨⟩ s out)
  · exact .inl term
  right
  intro k
  cases h : d.eval (ElgotModel.fuel machine ops) ⟨⟩ s k with
  | none => rfl
  | some z => exact (term ⟨z,(d.relIffFuel machine ops _ _ _).mpr ⟨k,h⟩⟩).elim

end SteleBridge
