import SteleBridge.Elab
import SteleBridge.Certify

/-! # Contract between body simulation and the ABI decoder -/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open EvmBridge Sonatina Sonatina.Sequent Frontend.Stele Frontend.Stele.Internal

abbrev Result (p : Bool) := Relational.Out State (Stop p) (ExitVal V [Pair])

def Match (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl) (imms : Stele.Store) :
    (p : Bool) → Result p → Prop
  | true => Observes x cfg c imms
  | false => Watched x cfg c imms

def Invoke (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl)
    (imms args : Stele.Store) (t : Stele.TransitionDecl) : Prop :=
  ∀ {r}, Stele.ExecTransitionBody cfg c x.state args t.body r imms →
    Stele.steleExec cfg c imms x.σ x.σ₀ x.gas x.A x.I r (.abi t.returnType)

def BodySound (cfg : Stele.Config) (c : Stele.ContractDecl) (src : ContractDecl)
    (t : Stele.TransitionDecl) (ft : TransitionDecl) (imms : Stele.Store) : Prop :=
  ∀ (x : Tx) (p : Bool) (args : Stele.Store),
    (p = x.I.perm) → Invoke x cfg c imms args t →
    ∀ {Γ : Internal.Ctx} (s : Locals Γ) (ρ : Env V Γ), Sync s ρ ⟨args,imms⟩ →
    Names s → (∀ n er ty, args.get? n ≠ some (.storageRef er ty)) →
    ∀ {d}, body src ft.toFunctionDecl (.envelope ft.returnType .here) s = .ok (d : C [Pair] Γ) →
    ∀ k out, Builder.cmd (machineFor p) d ρ (initial x imms) k = some out →
    Match x cfg c imms p out

def Bodies (cfg : Stele.Config) (c : Stele.ContractDecl) (src : ExtendedDecl)
    (imms : Stele.Store) : Prop :=
  ∀ (t : Stele.TransitionDecl) (ft : TransitionDecl),
    Ingest.transitionIn (bindings src) t ft.selector = .ok ft →
    Admission.statementsIn (bindings src) ft.body = .ok () →
    BodySound cfg c src.toContractDecl t ft imms

end SteleBridge.Elab
