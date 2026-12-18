import Reasoning.Immutables
import SteleBridge.Admission
import SteleBridge.Runtime
import EvmBridge.Prefix
import EvmBridge.Transcript

/-!
# From finite source observations to quantified runtime refinement

The source obligation ranges over successful *fuel approximants*. It has no
gas parameter, code, PC, or assumption of termination. The backend accounts
for every missing limit by a family of confined prefixes.
-/

set_option autoImplicit false
namespace SteleBridge
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele EvmBridge

abbrev Scalar := ScopedCmd L [] ABIExits
abbrev Reply := Relational.Out State Unit (ExitVal Frontend.Stele.V ABIExits)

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


noncomputable def session (x : Tx) : Session :=
  ⟨(script x).host x.σ₀ x.I,0,encodeToken x.σ⟩

noncomputable def entryWorld (x : Tx) : World :=
  { World.entry (persistentAt x.σ x.I.codeOwner) with transient := transientAt x.σ x.I.codeOwner, session := some (session x) }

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

noncomputable def initial (x : Tx) (imms : Stele.Store) (fs : List Frontend.Stele.Entry) : State :=
  { Static.input (inputs x imms) (entryWorld x).storage (entryWorld x).transient true fs with
    aux.host := sourceHost (session x).host, aux.token := encodeToken x.σ }

/-- The exact persistent and transient maps include the absence of a code owner. -/
def Observes (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (imms : Stele.Store) : Reply → Prop
  | .inl _ => ∃ r abi, Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I r abi ∧ Failure r
  | .inr (z,t) => ∃ f s v abi,
    Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I (.returned f s v) abi ∧
    ExactAccount x.I.codeOwner (decodeToken t.aux.token) t.aux.present t.store t.aux.transient s.accountMap ∧
    Stele.returnDataEquiv ⟨(encodeABI z).toArray⟩ v abi

def Watched (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (imms : Stele.Store) : Static.Out → Prop
  | .inl true => ∃ abi, Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I .staticViolation abi
  | .inl false => Observes x cfg c imms (.inl ())
  | .inr p => Observes x cfg c imms (.inr p)

def Stored (cfg : Stele.Config) (c : Stele.ContractDecl) (d : Scalar) (imms : Stele.Store)
    (fs : List Frontend.Stele.Entry) : Prop :=
  ∀ x : Tx, x.I.calldata.size < Ethereum.UInt256.size →
    if x.I.perm then
      ∀ k out, d.eval (ElgotModel.fuel machine ops) ⟨⟩ (initial x imms fs) k = some out →
        Observes x cfg c imms out
    else ∀ k out,
      d.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ (initial x imms fs) k = some out →
        Watched x cfg c imms out

/-- The monitor exposes one additional kind of stop, reachable only in a
static frame. Successful mutable runs and static observations otherwise agree. -/
def Observation (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl) (imms : Stele.Store) :
    Relational.Out Static.Frame Bool (ExitVal Frontend.Stele.V ABIExits) → Prop
  | .inl true => x.I.perm = false ∧ Watched x cfg c imms (.inl true)
  | .inl false => Observes x cfg c imms (.inl ())
  | .inr (z,_,t) => Observes x cfg c imms (.inr (z,t))

theorem Stored.observation {cfg c d imms fs} (sim : Stored cfg c d imms fs)
    (x : Tx) (size : x.I.calldata.size < Ethereum.UInt256.size) {k out}
    (finite : d.eval (ElgotModel.fuel Static.monitor ops) ⟨⟩ (x.I.perm,initial x imms fs) k =
      some out) : Observation x cfg c imms out := by
  have ok := sim x size
  split at ok
  · next enabled =>
      rw [enabled] at finite
      have lifted := (Static.mutable.command d.thin d.term ⟨⟩ (initial x imms fs) k).symm.trans finite
      obtain ⟨b,eq,rfl⟩ := Option.map_eq_some_iff.mp lifted
      have obs := ok k b eq
      rcases b with ⟨⟨⟩⟩ | ⟨z,t⟩ <;> exact obs
  · next disabled =>
      have h := Bool.eq_false_iff.mpr disabled
      rw [h] at finite
      have lifted := (Static.watching.command d.thin d.term ⟨⟩ (initial x imms fs) k).symm.trans finite
      obtain ⟨b,eq,rfl⟩ := Option.map_eq_some_iff.mp lifted
      have obs := ok k b eq
      rcases b with (_|_) | ⟨z,t⟩
      · exact obs
      · exact ⟨h,obs⟩
      · exact obs

end SteleBridge
