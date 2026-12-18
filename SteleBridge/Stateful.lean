import SteleBridge.Certify
import SteleBridge.Relocation

/-! # Refinement of a runtime image

Each static execution stops at its first forbidden store, log or value send. Earlier
reads and ordinary reverts have the same observation as in a mutable frame.
Both modes use the exact persistent and transient account representation,
including absent owners, and the same relocation proof for every prefix.
-/

set_option autoImplicit false
namespace SteleBridge
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele EvmBridge

variable {x : Tx} {c : Stele.ContractDecl} {imms : Stele.Store}
  {cfg : Stele.Config} {code : List Opcode} {fs : List Frontend.Stele.Entry}
  {a : Sonatina.Typed.Driver.Artifact (Static.target fs)}

private theorem sizeOfImage (small : (encode code).length < wordMod) (cd : CallData) :
    (encode (resolveCode cd code)).length < wordMod := by
  rw [length_resolveCode]
  exact small

private theorem specialized (bytes : x.I.code = runtimeCodeOf code imms) :
    x.I.code = EvmBridge.image (resolveCode (inputs x imms) code) [] := by
  refine bytes.trans ?_
  exact congrArg EvmBridge.codeBytes (Template.resolveCode_eq code rfl)

private noncomputable def frame (x : Tx) (code : List Opcode) (imms : Stele.Store) : Invocation :=
  ⟨x,{ inputs x imms with imm := fun _ => 0 },resolveCode (inputs x imms) code, Static.allowed x.I.perm⟩

private theorem ready (small : (encode code).length < wordMod)
    (bytes : x.I.code = runtimeCodeOf code imms) : (frame x code imms).Ready :=
  ⟨⟨sizeOfImage small (inputs x imms),specialized bytes,inputs_env x imms⟩,rfl,
    inputs_balance x imms,⟨fun _ h => h,id,fun _ h => h⟩,
    fun _ allow ne => Or.resolve_left allow ne⟩

private theorem storedReturn {g z t logs} (h : (frame x code imms).Ready)
    (obs : Observes x cfg c imms (.inr (z,t)))
    (run : Machine.EndsIn (inputs x imms) code (Static.allowed x.I.perm) ⟨0,[],entryWorld x⟩ g
      (.returned (encodeABI z) t.store logs t.aux.transient (some t.aux.token))) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms := by
  rcases h.ends run.resolve with oog | ⟨_,_,_,_,_,res,eq,world⟩
  · exact .outOfGas oog
  · obtain ⟨_,_,_,_,src,store,data⟩ := obs
    cases eq
    exact .execution rfl src (.success res rfl (world.agree store) data)

private theorem storedRevert {g} (h : (frame x code imms).Ready)
    (obs : Observes x cfg c imms (.inl ()))
    (run : Machine.EndsIn (inputs x imms) code (Static.allowed x.I.perm)
      ⟨0,[],entryWorld x⟩ g (.reverted [])) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms := by
  rcases h.ends run.resolve with oog | ⟨_,rev⟩
  · exact .outOfGas oog
  · obtain ⟨r,abi,src,kind⟩ := obs
    refine .execution rfl src ?_
    cases kind with
    | unmatched => exact .noMatch rev rfl
    | malformed => exact .decodingFailed rev rfl
    | guard => exact .revert rev rfl

/-- The permission tag belongs to the initial provider state. Both cases,
including timeouts, use the same lowered and assembled monitored fragment. -/
theorem storedRun (small : (encode a.code).length < wordMod)
    (sim : Stored cfg c a.source imms fs) :
    Stele.runtimeRefinement cfg (runtimeCodeOf a.code imms) c imms := by
  constructor
  intro σ σ₀ gas A I bytes size
  let x : Tx := ⟨σ,σ₀,gas,A,I⟩
  let s := (x.I.perm,initial x imms fs)
  let cd := inputs x imms
  let budget := wordMod * x.gas.toNat + 1
  have h := ready (x := x) (imms := imms) small bytes
  have ref : (Static.runtime fs).Refines s cd (entryWorld x) :=
    ⟨⟨rfl,rfl,rfl,rfl,(fun _ => ⟨fun _ => rfl,rfl,rfl⟩),rfl⟩,rfl,_,rfl,rfl,rfl,rfl⟩
  have ok := Command.VerifyIn.trivial (E := Bool) ops a.source.thin a.source.term ⟨⟩ s
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  cases eq : a.source.eval (ElgotModel.fuel Static.monitor ops) ⟨⟩ s (budget + loopDepth a.source.term) with
  | none =>
    obtain ⟨g,m,low,path⟩ := p.progress asm cd ok ref eq
    exact .outOfGas (h.oog path.resolve low)
  | some out =>
    have obs := sim.observation x size eq
    obtain ⟨path⟩ := (a.source.term.relIffFuelIn Static.monitor ops a.source.thin _ _ _).mpr ⟨_,eq⟩
    rcases out with (_|_) | ⟨z,_,t⟩
    · obtain ⟨g,_,run⟩ := p.abort asm cd ok path (data := []) ⟨rfl,rfl⟩ ref
      exact storedRevert h obs run
    · obtain ⟨disabled,_,src⟩ := obs
      obtain ⟨_,_,_,before,step,hit⟩ := p.trap asm cd ok path rfl ref
      rcases h.static disabled before.resolve ((Machine.step_resolve _ _ _).trans step)
          (by simp only [frame,Machine.access_resolve]; exact hit) with oog | halt
      · exact .outOfGas oog
      · exact .execution rfl src (.staticHalt halt rfl)
    · obtain ⟨g,w,_,run,last,_⟩ := p.sound asm cd ok path ref
      apply storedReturn (z := z) (t := t) (g := g) (logs := w.logs) h obs
      have hs : t.store = w.storage := last.1.2.1
      have ht : t.aux.transient = w.transient := (last.1.2.2.2.2.1 last.2.1).2.1
      obtain ⟨u,active,_,_,token⟩ := last.2.2
      have snap : some t.aux.token = w.snapshot := by
        rw [World.snapshot,active,token]; rfl
      rw [hs,ht,snap]
      exact run

end SteleBridge
