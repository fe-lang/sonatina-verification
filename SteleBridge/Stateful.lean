import SteleBridge.Certify
import SteleBridge.Static
import EvmBridge.Multi

/-!
# Stateful finite observations

The static interpreter stops at the first forbidden write. Earlier reads and
ordinary reverts have the same observation as in a mutable frame. Both
interpreters use the exact account representation, including zero deletion.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele EvmBridge

def Watched (x : Tx) (cfg : Stele.Config) (c : Stele.ContractDecl) : Static.Out → Prop
  | .inl true => ∃ abi, Stele.steleExec cfg c ∅ x.σ x.σ₀ x.gas x.A x.I .staticViolation abi
  | .inl false => Observes x cfg c (ExactStorage x.I.codeOwner x.σ) (.inl ())
  | .inr p => Observes x cfg c (ExactStorage x.I.codeOwner x.σ) (.inr p)

def Stored (layout : Layout) (c : Stele.ContractDecl) (d : Scalar) : Prop :=
  ∀ x : Tx, x.I.calldata.size < Ethereum.UInt256.size →
    ∀ st, ExactStorage x.I.codeOwner x.σ st x.σ →
    if x.I.perm then
      Corresponds x layout.cfg c d (initial x st true true) (ExactStorage x.I.codeOwner x.σ)
    else ∀ k out,
      d.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ (initial x st true true) k = some out →
      Watched x layout.cfg c out

variable {x : Tx} {c : Stele.ContractDecl} {layout : Layout}
  {cfg : Stele.Config} {code : List Opcode} {st : Storage} {a : Compiled}

private theorem storedReturn {g z t logs P} (small : (encode code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes code)
    (store : ExactStorage x.I.codeOwner x.σ st x.σ) (perm : PermRel P x.I)
    (obs : Observes x cfg c (ExactStorage x.I.codeOwner x.σ) (.inr (z,t)))
    (run : Machine.EndsIn (frameData x.I) code P ⟨0,[],World.entry st⟩ g
      (.returned (encodePair (ExitVal.get z)) t.store logs)) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  rcases endsIn_to_Ξ_exact x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _) store perm run with
    ⟨_,oog⟩ | ⟨_,_,_,res,_,_,world,_⟩
  · exact .outOfGas oog
  · obtain ⟨_,_,_,_,src,eq,data⟩ := obs
    exact .execution rfl src (.success res rfl (world.unique eq) data)

private theorem storedRevert {g P} (small : (encode code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes code)
    (store : ExactStorage x.I.codeOwner x.σ st x.σ) (perm : PermRel P x.I)
    (obs : Observes x cfg c (ExactStorage x.I.codeOwner x.σ) (.inl ()))
    (run : Machine.EndsIn (frameData x.I) code P ⟨0,[],World.entry st⟩ g (.reverted [])) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  rcases endsIn_to_Ξ_exact x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _) store perm run with
    ⟨_,oog⟩ | ⟨_,rev,_⟩
  · exact .outOfGas oog
  · exact (failed obs rev).toRefinement

private theorem mutableRun (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes a.code)
    (safe : Grants.safe true true a.source = true)
    (store : ExactStorage x.I.codeOwner x.σ st x.σ) (enabled : x.I.perm = true)
    (sim : Corresponds x cfg c a.source (initial x st true true) (ExactStorage x.I.codeOwner x.σ)) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  let s := initial x st true true
  obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl⟩ safe
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  have perm : PermRel (rt.Allowed s) x.I := ⟨fun _ _ => enabled,fun _ => enabled⟩
  have ref : rt.Refines s (frameData x.I) (World.entry st) := ⟨rfl,rfl⟩
  rcases alternatives a.source s with ⟨out,⟨path⟩⟩ | div
  · obtain ⟨k,eq⟩ := (a.source.relIffFuel machine ops _ _ _).mp ⟨path⟩
    have obs := sim k out eq
    rcases out with ⟨⟨⟩⟩ | ⟨z,t⟩
    · obtain ⟨g,_,run⟩ := p.abort asm (frameData x.I) ok path (data := []) rfl ref
      exact storedRevert small bytes store perm obs run
    · obtain ⟨g,w,_,run,last,_⟩ := p.sound asm (frameData x.I) ok path ref
      apply storedReturn (g := g) (logs := w.logs) small bytes store perm obs
      rw [last.2]
      exact run
  · obtain ⟨g,m,low,path⟩ := p.diverges asm (frameData x.I) ok ref div (22100 * x.gas.toNat + 1)
    exact .outOfGas (reachesIn_to_Ξ_oog x.σ x.σ₀ x.gas x.A x.I small bytes
      (frameData_rel _) store.toStorageRel perm path low)

private theorem staticFrame (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes a.code)
    (checked : Static.checked a.source a.code = true)
    (store : ExactStorage x.I.codeOwner x.σ st x.σ) (disabled : x.I.perm = false)
    (sim : ∀ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩
        (initial x st true true) k = some out → Watched x cfg c out) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  let s := Static.input (frameData x.I) st
  have perm : PermRel Static.reads x.I := ⟨fun _ h => False.elim h,fun h => False.elim h⟩
  by_cases term : ∃ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = some out
  · obtain ⟨k,out,eq⟩ := term
    have obs := sim k out eq
    obtain ⟨path⟩ := (a.source.relIffFuel Static.machine ops _ _ _).mpr ⟨k,eq⟩
    have run := Static.staticRun (cd := frameData x.I) (st := st) checked path
    rcases out with (_|_) | ⟨z,t⟩
    · obtain ⟨_,run⟩ := run
      exact storedRevert small bytes store perm obs run
    · obtain ⟨_,_,_,_,before,step,hit⟩ := run
      rcases reachesIn_to_Ξ_static x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _)
          store.toStorageRel perm disabled before step hit with oog | halt
      · exact .outOfGas oog
      · obtain ⟨_,src⟩ := obs
        exact .execution rfl src (.staticHalt halt rfl)
    · obtain ⟨_,run⟩ := run
      exact storedReturn (z := z) (t := t) small bytes store perm obs run
  · have div (k : Nat) : a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = none := by
      cases eq : a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k with
      | none => rfl
      | some out => exact (term ⟨k,out,eq⟩).elim
    obtain ⟨g,m,low,path⟩ := Static.diverges (cd := frameData x.I) (st := st) checked div
      (22100 * x.gas.toNat + 1)
    exact .outOfGas (reachesIn_to_Ξ_oog x.σ x.σ₀ x.gas x.A x.I small bytes
      (frameData_rel _) store.toStorageRel perm path low)

theorem storedRun (small : (encode a.code).length < wordMod)
    (safe : Grants.safe true true a.source = true) (checked : Static.checked a.source a.code = true)
    (sim : Stored layout c a.source) :
    Stele.runtimeRefinementWithWF ownerPresent Stele.noGasBound layout.cfg
      (EvmBridge.codeBytes a.code) c := by
  constructor
  intro σ σ₀ gas A I bytes size owner _
  obtain ⟨acc,present⟩ := owner
  let x : Tx := ⟨σ,σ₀,gas,A,I⟩
  have store := ExactStorage.entry present
  have finite := sim x size _ store
  split at finite
  · next perm => exact mutableRun (x := x) (a := a) small bytes safe store perm finite
  · next perm =>
      exact staticFrame (x := x) (a := a) small bytes checked store (Bool.eq_false_iff.mpr perm) finite

theorem compile_of_stored {src : Frontend.Stele.ContractDecl} {d : Scalar}
    (nonempty : c.storage ≠ [])
    (ingested : Ingest.contract c layout.storage layout.selectors = .ok src)
    (elaborated : elaborateABI src = .ok d) (sim : Stored layout c d)
    (ok : compile layout c = .ok code) :
    Stele.runtimeRefinementWithWF ownerPresent Stele.noGasBound layout.cfg
      (EvmBridge.codeBytes code) c := by
  obtain ⟨src',a,ing,_,el,rfl,len,hs,hg,hc⟩ := compile_ok ok
  cases Except.ok.inj (ingested.symm.trans ing)
  cases Except.ok.inj (elaborated.symm.trans el)
  have h : c.storage.isEmpty = false := by simpa using nonempty
  rw [hs,h] at hg
  exact storedRun (a := a) len hg (hc.resolve_left (by simp [h])) sim

end SteleBridge
