import SteleBridge.Stateful
import SteleBridge.Apply
import SteleBridge.Statements
import SteleBridge.ElabExpr

/-! # Generating a runtime refinement certificate

Compilation checks the scalar syntax and the physical layout. Layout agreement
connects ABI selectors and physical mapping addresses to the source configuration. No termination witness or gas budget is required.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Frontend.Stele Sonatina EvmBridge

variable {cfg : Stele.Config} {layout : Layout} {c : Stele.ContractDecl} {code : List Opcode}

/-- Every finite observation of the elaborated ABI dispatcher has a
corresponding EquiVM execution. The static interpretation stops at the
first forbidden write or log, even when its continuation would diverge. -/
theorem elaborateABI_sound {src : ContractDecl} {d : Scalar}
    (agree : layout.Agrees cfg c)
    (ing : Ingest.contract c layout.storage layout.selectors = .ok src)
    (adm : admit src = .ok ()) (el : elaborateABI src = .ok d) :
    if c.storage.isEmpty then Passive cfg c d else Stored cfg c d := by
  apply Elab.abi agree ing adm el
  intro t ft i a
  apply Elab.applyBody agree ing adm i
  intro u _ _ _
  refine Elab.statements_ok (u := u) ?_ t.body (Ingest.transition_ok i).2.2.2.2 a
  intro _ checked _ _ _ h _
  exact Elab.exprSourceSim h.ctx checked

/-- No executing account is required if the contract has no storage. -/
theorem compile_refines_stateless (agree : layout.Agrees cfg c) (empty : c.storage = [])
    (ok : compile layout c = .ok code) :
    Stele.runtimeRefinement cfg (EvmBridge.codeBytes code) c := by
  obtain ⟨src,a,hi,adm,he,_⟩ := compile_ok ok
  have sim := elaborateABI_sound agree hi adm he
  simp only [empty,List.isEmpty,↓reduceIte] at sim
  exact compile_of_passive empty hi he sim ok

/-- Full-word scalar storage requires an executing account. Its initial
values, calldata, call value, available gas and permissions are arbitrary. -/
theorem compile_refines (agree : layout.Agrees cfg c) (ok : compile layout c = .ok code) :
    Stele.runtimeRefinementWithWF ownerPresent Stele.noGasBound cfg
      (EvmBridge.codeBytes code) c := by
  by_cases empty : c.storage = []
  · obtain ⟨h⟩ := compile_refines_stateless agree empty ok
    exact .intro fun σ σ₀ gas A I bytes size _ _ => h σ σ₀ gas A I bytes size
  obtain ⟨src,a,hi,adm,he,_⟩ := compile_ok ok
  have sim := elaborateABI_sound agree hi adm he
  rw [if_neg (by simpa using empty)] at sim
  exact compile_of_stored empty hi he sim ok

end SteleBridge
