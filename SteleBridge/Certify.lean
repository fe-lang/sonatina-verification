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
  ⟨callFields (frameData x.I),st,fun _ => r,fun _ => w⟩

abbrev Passive (layout : Layout) (c : Stele.ContractDecl) (d : Scalar) : Prop :=
  ∀ x : Tx, x.I.calldata.size < Ethereum.UInt256.size →
    Corresponds x layout.cfg c d (initial x (fun _ => 0) false false) (fun _ σ => x.σ = σ)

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

theorem finitePassive {a : Compiled} (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes a.code)
    (safe : Grants.safe false false a.source = true)
    (sim : Corresponds x cfg c a.source (initial x (fun _ => 0) false false) (fun _ σ => x.σ = σ))
    {out : Reply} (path : a.source.eval (ElgotModel.rel machine ops)
      ⟨⟩ (initial x (fun _ => 0) false false) out) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  let s := initial x (fun _ => 0) false false
  obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl⟩ safe
  obtain ⟨k,eq⟩ := (a.source.relIffFuel machine ops _ _ _).mp ⟨path⟩
  have obs := sim k out eq
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  have deny : ∀ q, permits s q → False := by intro q h; cases q <;> cases h
  have ref : rt.Refines s (frameData x.I) (World.entry (fun _ => 0)) := ⟨rfl,rfl⟩
  cases out with
  | inl e =>
    obtain ⟨g,_,run⟩ := p.abort asm (frameData x.I) ok path (data := []) rfl ref
    rcases endsIn_to_Ξ_readOnly x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _)
      (run.mono deny) with ⟨_,oog⟩ | ⟨gas,rev,_⟩
    · exact .outOfGas oog
    · exact (failed obs rev).toRefinement
  | inr pair =>
    obtain ⟨z,t⟩ := pair
    obtain ⟨g,_,_,run,_,_⟩ := p.sound asm (frameData x.I) ok path ref
    rcases endsIn_to_Ξ_readOnly x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _)
      (run.mono deny) with ⟨_,oog⟩ | ⟨gas,A,res,_⟩
    · exact .outOfGas oog
    · obtain ⟨_,_,_,_,src,eq,data⟩ := obs
      exact .execution rfl src (.success res rfl eq data)

theorem passiveRun {a : Compiled} (small : (encode a.code).length < wordMod)
    (safe : Grants.safe false false a.source = true)
    (sim : Passive layout c a.source) : Stele.runtimeRefinement layout.cfg
      (EvmBridge.codeBytes a.code) c := by
  constructor
  intro σ σ₀ gas A I bytes size
  let x : Tx := ⟨σ,σ₀,gas,A,I⟩
  let s := initial x (fun _ => 0) false false
  rcases alternatives a.source s with ⟨_,⟨path⟩⟩ | div
  · exact finitePassive (a := a) small bytes safe (sim x size) path
  obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl⟩ safe
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  have deny : ∀ q, permits s q → False := by intro q h; cases q <;> cases h
  have ref : rt.Refines s (frameData I) (World.entry (fun _ => 0)) := ⟨rfl,rfl⟩
  obtain ⟨g,m,low,path⟩ := p.diverges asm (frameData I) ok ref div (gas.toNat + 1)
  exact .outOfGas (reachesIn_to_Ξ_oog_readOnly σ σ₀ gas A I small bytes (frameData_rel I)
    (path.mono deny) low)

/-- The finite simulation obligation concerns the elaborated command alone. -/
theorem compile_of_passive {src : Frontend.Stele.ContractDecl} {d : Scalar}
    (empty : c.storage = [])
    (ingested : Ingest.contract c layout.storage layout.selectors = .ok src)
    (elaborated : elaborateABI src = .ok d) (sim : Passive layout c d)
    (ok : compile layout c = .ok code) :
    Stele.runtimeRefinement layout.cfg (EvmBridge.codeBytes code) c := by
  obtain ⟨src',a,ing,_,el,rfl,len,hs,hg,_⟩ := compile_ok ok
  cases Except.ok.inj (ingested.symm.trans ing)
  cases Except.ok.inj (elaborated.symm.trans el)
  rw [hs,empty] at hg
  exact passiveRun (a := a) len hg sim

end SteleBridge
