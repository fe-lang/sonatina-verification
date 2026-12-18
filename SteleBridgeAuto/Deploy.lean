import SteleBridgeAuto.Constructor.Source
import SteleBridge.Compiler

/-! # Generic constructor and runtime refinement

Compilation checks each symbolic relocation against the declared immutables.
Consequently the patched runtime observes exactly the immutable store that
the contract semantics exposes, even if an initializer retains other names.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Creation

variable {layout : Layout} {cfg : Stele.Config} {c : Stele.ContractDecl} {initcode : ByteArray}

theorem compileContract_refines (agree : layout.Agrees cfg c)
    (dep : cfg.selfDeployment = Stele.genSolidityConstructorDeployment c.ctor.params)
    (ok : compileContract layout c = .ok initcode) :
    Stele.contractRefinement cfg initcode c := by
  unfold compileContract at ok
  cases h : Creation.build layout c <;> rw [h] at ok
  · contradiction
  cases ok
  obtain ⟨src,ps,body,code,d,img,ing,adm,rc,params,pub,declared,parsed,safe,el,grants,normal,rfl⟩ :=
    Creation.build_ok h
  refine Stele.contractRefinement.of_runtime
    (Creation.constructor agree dep ing adm params pub parsed safe el grants normal img) ?_
  intro imms fit
  have keys : ∀ site ∈ (Template.relocations code).sites,
      site.2.2 ∈ c.immutables.map Stele.ImmutableDecl.name := by
    intro site m
    obtain ⟨v,mv,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp declared site m)
    exact List.mem_map.mpr ⟨v,mv,eq_of_beq eq⟩
  have same : runtimeCodeOf code (Stele.restrictImmutables c imms) = runtimeCodeOf code imms := by
    have r := Reasoning.Immutables.Layout.deployed_restrict (contract := c) (layout := Template.relocations code)
      (template := Template.image code) (imms := imms) keys
    rw [Template.deployed _ _ (Sonatina.CallData.basic 0 0 [] (fun _ => 0)),
      Template.deployed _ _ (Sonatina.CallData.basic 0 0 [] (fun _ => 0))] at r
    exact r
  rw [← same]
  apply compile_refines agree rc
  intro d m
  obtain ⟨v,hv,ok⟩ := fit d m
  exact ⟨v,(Reasoning.Immutables.restrictImmutables_get? (List.mem_map.mpr ⟨d,m,rfl⟩)).trans hv,ok⟩

end SteleBridge
