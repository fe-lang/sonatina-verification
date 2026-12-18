import SteleBridge.Certify
import SteleBridge.Relocation

/-! # Refinement of a runtime image

Each static execution stops at its first forbidden store or log. Earlier
reads and ordinary reverts have the same observation as in a mutable frame.
Both modes use the exact persistent and transient account representation,
including absent owners, and the same relocation proof for every prefix.
-/

set_option autoImplicit false
set_option genInjectivity false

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
      x.σ x.σ₀ x.gas x.A x.I (sizeOfImage small (inputs x imms)) (specialized bytes)
      (inputs_env x imms) (inputs_entry x imms) (inputs_balance x imms) perm run.resolve with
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
      x.σ x.σ₀ x.gas x.A x.I (sizeOfImage small (inputs x imms)) (specialized bytes)
      (inputs_env x imms) (inputs_entry x imms) (inputs_balance x imms) perm run.resolve with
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
    x.σ x.σ₀ x.gas x.A x.I (sizeOfImage small (inputs x imms)) (specialized bytes)
    (inputs_env x imms) (inputs_entry x imms) (inputs_balance x imms) perm run.resolve low)

private theorem mutableRun (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = runtimeCodeOf a.code imms)
    (safe : Grants.safe true true a.source = true)
    (enabled : x.I.perm = true)
    (sim : ∀ k out, a.source.eval (ElgotModel.fuel machine ops) ⟨⟩ (initial x imms) k = some out →
        Observes x cfg c imms out) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms := by
  let s := initial x imms
  obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl,rfl,rfl⟩ safe
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  have perm : PermRel (rt.Allowed s) x.I :=
    ⟨fun _ _ => enabled,fun _ => enabled,fun _ _ => enabled⟩
  have ref : rt.Refines s (inputs x imms) (entryWorld x) :=
    ⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  rcases alternatives a.source s with ⟨out,⟨path⟩⟩ | div
  · obtain ⟨k,eq⟩ := (a.source.relIffFuel machine ops _ _ _).mp ⟨path⟩
    have obs := sim k out eq
    rcases out with ⟨⟨⟩⟩ | ⟨z,t⟩
    · obtain ⟨g,_,run⟩ := p.abort asm (inputs x imms) ok path (data := []) rfl ref
      exact storedRevert small bytes perm obs run
    · obtain ⟨g,w,_,run,last,ch⟩ := p.sound asm (inputs x imms) ok path ref
      apply storedReturn (g := g) (logs := w.logs) small bytes perm obs last.2.2.2.1
      have en : t.aux.enabled = true := ch.2.2.2.2.2.1.symm
      rw [last.2.1,(last.2.2.2.2 en).2.1]
      exact run
  · obtain ⟨g,m,low,path⟩ := p.diverges asm (inputs x imms) ok ref div (22100 * x.gas.toNat + 1)
    exact storedOog small bytes perm path low

private theorem staticFrame (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = runtimeCodeOf a.code imms)
    (checked : Static.checked a.source a.code true = true)
    (disabled : x.I.perm = false)
    (sim : ∀ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩
        (initial x imms) k = some out → Watched x cfg c imms out) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I imms := by
  let s := initial x imms
  have perm : PermRel (Static.reads true) x.I :=
    ⟨fun _ h => False.elim h,fun h => False.elim h,fun _ h => False.elim h⟩
  by_cases term : ∃ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = some out
  · obtain ⟨k,out,eq⟩ := term
    have obs := sim k out eq
    obtain ⟨path⟩ := (a.source.relIffFuel Static.machine ops _ _ _).mpr ⟨k,eq⟩
    have run := Static.staticRun (cd := inputs x imms) (st := (entryWorld x).storage)
      (tr := (entryWorld x).transient) checked path
    rcases out with (_|_) | ⟨z,t⟩
    · obtain ⟨_,run⟩ := run
      exact storedRevert small bytes perm obs run
    · obtain ⟨_,_,_,before,step,hit⟩ := run
      rcases reachesIn_to_Ξ_static_image (cd := {inputs x imms with imm := fun _ => 0})
          x.σ x.σ₀ x.gas x.A x.I (sizeOfImage small (inputs x imms)) (specialized bytes)
          (inputs_env x imms) (inputs_entry x imms) (inputs_balance x imms) perm disabled
          before.resolve ((Machine.step_resolve _ _ _).trans step)
          (by rw [Machine.access_resolve]; exact hit) with oog | halt
      · exact .outOfGas oog
      · obtain ⟨_,src⟩ := obs
        exact .execution rfl src (.staticHalt halt rfl)
    · obtain ⟨present,_,run⟩ := run
      exact storedReturn (z := z) (t := t) small bytes perm obs present run
  · have div (k : Nat) : a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = none := by
      cases eq : a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k with
      | none => rfl
      | some out => exact (term ⟨k,out,eq⟩).elim
    obtain ⟨g,m,low,path⟩ := Static.diverges (cd := inputs x imms) (st := (entryWorld x).storage)
      (tr := (entryWorld x).transient) checked div (22100 * x.gas.toNat + 1)
    exact storedOog small bytes perm path low

theorem storedRun (small : (encode a.code).length < wordMod)
    (safe : Grants.safe true true a.source = true) (checked : Static.checked a.source a.code true = true)
    (sim : Stored cfg c a.source imms) :
    Stele.runtimeRefinement cfg (runtimeCodeOf a.code imms) c imms := by
  constructor
  intro σ σ₀ gas A I bytes size
  let x : Tx := ⟨σ,σ₀,gas,A,I⟩
  have finite := sim x size
  split at finite
  · next perm => exact mutableRun (x := x) (a := a) small bytes safe perm finite
  · next perm =>
      exact staticFrame (x := x) (a := a) small bytes checked (Bool.eq_false_iff.mpr perm) finite

end SteleBridge
