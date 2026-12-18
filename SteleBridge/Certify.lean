import Reasoning.Immutables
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

noncomputable def Elab.TxData (x : Tx) : CallData :=
  { frameData x.I with selfbalance := ((x.σ.get? x.I.codeOwner).elim
      (⟨0⟩ : Ethereum.UInt256) (·.balance)).toNat }

noncomputable def valOf (imms : Stele.Store) (name : String) : Nat :=
  (Reasoning.Immutables.wordsOf imms name).toNat

noncomputable def runtimeCodeOf (code : List Opcode) (imms : Stele.Store) : ByteArray :=
  EvmBridge.codeBytes (resolveCode {CallData.basic 0 0 [] (fun _ => 0) with imm := valOf imms} code)

noncomputable def inputs (x : Tx) (imms : Stele.Store) : CallData :=
  { Elab.TxData x with imm := valOf imms, present := (x.σ.get? x.I.codeOwner).isSome }

noncomputable def entryWorld (x : Tx) : World :=
  { World.entry (persistentAt x.σ x.I.codeOwner) with transient := transientAt x.σ x.I.codeOwner }

theorem inputs_env (x : Tx) (imms : Stele.Store) (tail : Bytes := []) :
    EnvRel {inputs x imms with imm := fun _ => 0, codeTail := tail} x.I tail := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := frameData_rel x.I
  exact ⟨h₁,h₂,h₃,h₄,by repeat' first | exact rfl | constructor⟩

theorem inputs_balance (x : Tx) (imms : Stele.Store) :
    BalanceRel (inputs x imms) x.I.codeOwner x.σ := by
  let v := (x.σ.get? x.I.codeOwner).elim (⟨0⟩ : Ethereum.UInt256) (·.balance)
  exact congrArg Ethereum.UInt256.mk (Fin.ext (wrap256_of_lt v.val.isLt).symm)

theorem inputs_entry (x : Tx) (imms : Stele.Store) :
    ExactAccount x.I.codeOwner x.σ (inputs x imms).present
      (entryWorld x).storage (entryWorld x).transient x.σ :=
  ExactAccount.entry _ _

noncomputable def initial (x : Tx) (imms : Stele.Store) : State :=
  Static.input (inputs x imms) (entryWorld x).storage (entryWorld x).transient true

/-- The exact persistent and transient maps include the absence of a code owner. -/
def Observes (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (imms : Stele.Store) : Reply → Prop
  | .inl _ => ∃ r abi, Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I r abi ∧ Failure r
  | .inr (z,t) => ∃ f s v abi,
    Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I (.returned f s v) abi ∧
    ExactAccount x.I.codeOwner x.σ t.aux.present t.store t.aux.transient s.accountMap ∧
    Stele.returnDataEquiv ⟨(encodePair (ExitVal.get z)).toArray⟩ v abi

def Watched (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (imms : Stele.Store) : Static.Out → Prop
  | .inl true => ∃ abi, Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I .staticViolation abi
  | .inl false => Observes x cfg c imms (.inl ())
  | .inr p => Observes x cfg c imms (.inr p)

def Stored (cfg : Stele.Config) (c : Stele.ContractDecl) (d : Scalar) (imms : Stele.Store) : Prop :=
  ∀ x : Tx, x.I.calldata.size < Ethereum.UInt256.size →
    if x.I.perm then
      ∀ k out, d.eval (ElgotModel.fuel machine ops) ⟨⟩ (initial x imms) k = some out →
        Observes x cfg c imms out
    else ∀ k out,
      d.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ (initial x imms) k = some out →
        Watched x cfg c imms out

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
