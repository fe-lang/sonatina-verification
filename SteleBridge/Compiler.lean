import SteleBridge.Stateful
import SteleBridge.Apply
import SteleBridge.ElabABI
import SteleBridge.Statements

/-! # Runtime certificates for parameterized code

Layout agreement relates selectors and both storage namespaces to the
configured Solidity layout. A single proof covers every valuation of the
immutable declarations. No termination witness or gas budget is required.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Frontend.Stele Sonatina EvmBridge

variable {cfg : Stele.Config} {layout : Layout} {c : Stele.ContractDecl} {code : List Opcode}
  {imms : Stele.Store}

/-- Every finite observation of the dispatcher has a corresponding
EquiVM execution. Static evaluation stops at the first forbidden effect. -/
theorem elaborateABI_sound {src : ExtendedDecl} {d : Scalar}
    (agree : layout.Agrees cfg c)
    (ing : Ingest.extended layout c = .ok src)
    (adm : admitExtended src = .ok ()) (el : elaborateExtended src = .ok d)
    (fit : Stele.immutablesFit c imms) : Stored cfg c d imms := by
  apply Elab.abi agree ing adm el
  intro t ft i a
  apply Elab.applyBody agree ing adm fit i
  intro u h
  refine Elab.statements_ok (u := u) ?_ t.body ?_ ?_
  · intro _ checked _ _ _ align _
    exact Elab.exprSourceSim align.ctx checked
  · rw [h]; exact (Ingest.transition_ok i).2.2.2.2
  · rw [h]; exact a

/-- All accounts, including an absent owner, and both permissions.
Only fixed-width immutable immediates vary across deployments. -/
theorem compile_refines (agree : layout.Agrees cfg c) (ok : compile layout c = .ok code)
    (fit : Stele.immutablesFit c imms) :
    Stele.runtimeRefinement cfg (runtimeCodeOf code imms) c imms := by
  obtain ⟨src,a,hi,adm,he,rfl,small,hg,hc⟩ := compile_ok ok
  exact storedRun (a := a) small hg hc (elaborateABI_sound agree hi adm he fit)

theorem runtimeCodeOf_empty (code : List Opcode) :
    runtimeCodeOf code ∅ = EvmBridge.codeBytes code := by
  unfold runtimeCodeOf EvmBridge.codeBytes
  rw [encode_resolveCode_zero]
  funext n
  simp [valOf,Reasoning.Immutables.wordsOf]

/-- Without immutable declarations the encoded template is executable as is. -/
theorem compile_refines_empty (agree : layout.Agrees cfg c) (empty : c.immutables = [])
    (ok : compile layout c = .ok code) :
    Stele.runtimeRefinement cfg (EvmBridge.codeBytes code) c := by
  rw [← runtimeCodeOf_empty]
  exact compile_refines agree ok (by intro d m; rw [empty] at m; cases m)

end SteleBridge
