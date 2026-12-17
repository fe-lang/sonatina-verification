import SteleBridge.Elab
import SteleBridge.Certify

/-! # Contract between body simulation and the ABI decoder -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open EvmBridge Sonatina Sonatina.Sequent Frontend.Stele Frontend.Stele.Internal

abbrev Result (p : Bool) := Relational.Out State (Stop p) (ExitVal V [Pair])

def Match (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl) :
    (p : Bool) → Result p → Prop
  | true => Observes x cfg c
      (if c.storage.isEmpty then fun _ σ => x.σ = σ else ExactStorage x.I.codeOwner x.σ)
  | false => Watched x cfg c
      (if c.storage.isEmpty then fun _ σ => x.σ = σ else ExactStorage x.I.codeOwner x.σ)

def BodySound (cfg : Stele.Config) (c : Stele.ContractDecl) (src : ContractDecl)
    (t : Stele.TransitionDecl) (ft : TransitionDecl) : Prop :=
  ∀ (x : Tx) (p : Bool) (st : Storage) (args : Stele.Store),
    (p = x.I.perm) →
    (c.storage ≠ [] → ExactStorage x.I.codeOwner x.σ st x.σ) →
    Stele.selectorDispatchMsg c x.I.calldata = some t →
    cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
      (Stele.transitionSignature t).paramTypes x.I.calldata = some args →
    ∀ {Γ : Internal.Ctx} (s : Locals Γ) (ρ : Env V Γ), Sync s ρ args →
    Names s → (∀ n er ty, args.get? n ≠ some (.storageRef er ty)) →
    ∀ {d}, body src ft.toFunctionDecl (.envelope ft.returnType .here) s = .ok (d : C [Pair] Γ) →
    ∀ k out, Builder.cmd (machineFor p) d ρ
      (initial x st (!c.storage.isEmpty) (!c.storage.isEmpty)) k = some out →
    Match x cfg c p out

end SteleBridge.Elab
