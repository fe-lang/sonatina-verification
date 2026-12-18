import SteleBridge.Certify
import SteleBridge.Relocation

/-! # Refinement of a runtime image

Each static execution stops at its first forbidden store or log. Earlier
reads and ordinary reverts have the same observation as in a mutable frame.
Both modes use the exact persistent and transient account representation,
including absent owners, and the same relocation proof for every prefix.
-/

set_option autoImplicit false
namespace SteleBridge
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele EvmBridge

variable {x : Tx} {c : Stele.ContractDecl} {imms : Stele.Store}
  {cfg : Stele.Config} {code : List Opcode} {a : Compiled}

private theorem sizeOfImage (small : (encode code).length < wordMod) (cd : CallData) :
    (encode (resolveCode cd code)).length < wordMod := by
  rw [length_resolveCode]
  exact small

private theorem specialized (bytes : x.I.code = runtimeCodeOf code imms) :
    x.I.code = EvmBridge.image (resolveCode (inputs x imms) code) [] := by
  refine bytes.trans ?_
  exact congrArg EvmBridge.codeBytes (Template.resolveCode_eq code rfl)

private theorem storedReturn {g z t logs P} (small : (encode code).length < wordMod)
    (bytes : x.I.code = runtimeCodeOf code imms) (perm : PermRel P x.I)
    (obs : Observes x cfg c imms (.inr (z,t)))
    (present : t.aux.present = (inputs x imms).present)
    (run : Machine.EndsIn (inputs x imms) code P ⟨0,[],entryWorld x⟩ g
      (.returned (encodePair (ExitVal.get z)) t.store logs t.aux.transient)) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms := by
  rcases endsIn_to_Ξ_image (cd := {inputs x imms with imm := fun _ => 0})
      x ⟨sizeOfImage small (inputs x imms), specialized bytes, inputs_env x imms⟩ (inputs_entry x imms) (inputs_balance x imms) perm run.resolve with
    ⟨_,oog⟩ | ⟨_,_,_,res,_,_,world,_⟩
  · exact .outOfGas oog
  · obtain ⟨_,_,_,_,src,eq,data⟩ := obs
    rw [present] at eq
    exact .execution rfl src (.success res rfl (world.unique eq) data)

private theorem storedRevert {g P} (small : (encode code).length < wordMod)
    (bytes : x.I.code = runtimeCodeOf code imms) (perm : PermRel P x.I)
    (obs : Observes x cfg c imms (.inl ()))
    (run : Machine.EndsIn (inputs x imms) code P ⟨0,[],entryWorld x⟩ g (.reverted [])) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms := by
  rcases endsIn_to_Ξ_image (cd := {inputs x imms with imm := fun _ => 0})
      x ⟨sizeOfImage small (inputs x imms), specialized bytes, inputs_env x imms⟩ (inputs_entry x imms) (inputs_balance x imms) perm run.resolve with
    ⟨_,oog⟩ | ⟨_,rev,_⟩
  · exact .outOfGas oog
  · obtain ⟨r,abi,src,kind⟩ := obs
    refine .execution rfl src ?_
    cases kind with
    | unmatched => exact .noMatch rev rfl
    | malformed => exact .decodingFailed rev rfl
    | guard => exact .revert rev rfl

private theorem storedOog {g m P} (small : (encode code).length < wordMod)
    (bytes : x.I.code = runtimeCodeOf code imms) (perm : PermRel P x.I)
    (run : Machine.ReachesIn (inputs x imms) code P ⟨0,[],entryWorld x⟩ g m)
    (low : 22100 * x.gas.toNat < g) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms :=
  .outOfGas (reachesIn_to_Ξ_oog_image (cd := {inputs x imms with imm := fun _ => 0})
    x ⟨sizeOfImage small (inputs x imms), specialized bytes, inputs_env x imms⟩ (inputs_entry x imms) (inputs_balance x imms) perm run.resolve low)

/-- The permission tag belongs to the initial provider state. Both cases,
including timeouts, use the same lowered and assembled monitored fragment. -/
theorem storedRun (small : (encode a.code).length < wordMod)
    (sim : Stored cfg c a.source imms) :
    Stele.runtimeRefinement cfg (runtimeCodeOf a.code imms) c imms := by
  constructor
  intro σ σ₀ gas A I bytes size
  let x : Tx := ⟨σ,σ₀,gas,A,I⟩
  let s := (x.I.perm,initial x imms)
  let cd := inputs x imms
  let budget := 22100 * x.gas.toNat + 1
  have perm : PermRel (Static.runtime.Allowed s) x.I := ⟨fun _ h => h,id,fun _ h => h⟩
  have ref : Static.runtime.Refines s cd (entryWorld x) :=
    ⟨⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,rfl⟩
  have ok := Command.Verify.trivial (E := Bool) ops a.source ⟨⟩ s
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  cases eq : a.source.eval (ElgotModel.fuel Static.monitor ops) ⟨⟩ s (budget + loopDepth a.source) with
  | none =>
    obtain ⟨g,m,low,path⟩ := p.progress asm cd ok ref eq
    exact storedOog small bytes perm path low
  | some out =>
    have obs := sim.observation x size eq
    obtain ⟨path⟩ := (a.source.relIffFuel Static.monitor ops _ _ _).mpr ⟨_,eq⟩
    rcases out with (_|_) | ⟨z,_,t⟩
    · obtain ⟨g,_,run⟩ := p.abort asm cd ok path (data := []) ⟨rfl,rfl⟩ ref
      exact storedRevert small bytes perm obs run
    · obtain ⟨disabled,_,src⟩ := obs
      obtain ⟨_,_,_,before,step,hit⟩ := p.trap asm cd ok path rfl ref
      rcases reachesIn_to_Ξ_static_image (cd := {cd with imm := fun _ => 0})
          x ⟨sizeOfImage small cd, specialized bytes, inputs_env x imms⟩
          (inputs_entry x imms) (inputs_balance x imms) perm disabled
          before.resolve ((Machine.step_resolve _ _ _).trans step)
          (by rw [Machine.access_resolve]; exact hit) with oog | halt
      · exact .outOfGas oog
      · exact .execution rfl src (.staticHalt halt rfl)
    · obtain ⟨g,w,_,run,last,_⟩ := p.sound asm cd ok path ref
      apply storedReturn (z := z) (t := t) (g := g) (logs := w.logs) small bytes perm obs last.1.2.2.2.1
      have hs : t.store = w.storage := last.1.2.1
      have ht : t.aux.transient = w.transient := (last.1.2.2.2.2 last.2).2.1
      rw [hs,ht]
      exact run

end SteleBridge
