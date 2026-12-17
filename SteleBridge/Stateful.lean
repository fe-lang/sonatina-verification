import SteleBridge.Certify
import SteleBridge.Static
import EvmBridge.Multi

/-!
# Stateful finite observations

The static interpreter stops at the first forbidden store or log. Earlier reads and
ordinary reverts have the same observation as in a mutable frame. Both
interpreters use the exact account representation, including zero deletion.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele EvmBridge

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
  obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl,rfl⟩ safe
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  have perm : PermRel (rt.Allowed s) x.I := ⟨fun _ _ => enabled,fun _ => enabled⟩
  have ref : rt.Refines s (frameData x.I) (World.entry st) := ⟨rfl,rfl,rfl⟩
  rcases alternatives a.source s with ⟨out,⟨path⟩⟩ | div
  · obtain ⟨k,eq⟩ := (a.source.relIffFuel machine ops _ _ _).mp ⟨path⟩
    have obs := sim k out eq
    rcases out with ⟨⟨⟩⟩ | ⟨z,t⟩
    · obtain ⟨g,_,run⟩ := p.abort asm (frameData x.I) ok path (data := []) rfl ref
      exact storedRevert small bytes store perm obs run
    · obtain ⟨g,w,_,run,last,_⟩ := p.sound asm (frameData x.I) ok path ref
      apply storedReturn (g := g) (logs := w.logs) small bytes store perm obs
      rw [last.2.1]
      exact run
  · obtain ⟨g,m,low,path⟩ := p.diverges asm (frameData x.I) ok ref div (22100 * x.gas.toNat + 1)
    exact .outOfGas (reachesIn_to_Ξ_oog x.σ x.σ₀ x.gas x.A x.I small bytes
      (frameData_rel _) store.toStorageRel perm path low)

private theorem staticFrame (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes a.code)
    (checked : Static.checked a.source a.code = true)
    (store : ExactStorage x.I.codeOwner x.σ st x.σ) (disabled : x.I.perm = false)
    (sim : ∀ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩
        (initial x st true true) k = some out → Watched x cfg c (ExactStorage x.I.codeOwner x.σ) out) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  let s := Static.input (frameData x.I) st true
  have perm : PermRel (Static.reads true) x.I := ⟨fun _ h => False.elim h,fun h => False.elim h⟩
  by_cases term : ∃ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = some out
  · obtain ⟨k,out,eq⟩ := term
    have obs := sim k out eq
    obtain ⟨path⟩ := (a.source.relIffFuel Static.machine ops _ _ _).mpr ⟨k,eq⟩
    have run := Static.staticRun (cd := frameData x.I) (st := st) checked path
    rcases out with (_|_) | ⟨z,t⟩
    · obtain ⟨_,run⟩ := run
      exact storedRevert small bytes store perm obs run
    · obtain ⟨_,_,_,before,step,hit⟩ := run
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
    (sim : Stored cfg c a.source) :
    Stele.runtimeRefinementWithWF ownerPresent Stele.noGasBound cfg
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
    (elaborated : elaborateABI src = .ok d) (sim : Stored cfg c d)
    (ok : compile layout c = .ok code) :
    Stele.runtimeRefinementWithWF ownerPresent Stele.noGasBound cfg
      (EvmBridge.codeBytes code) c := by
  obtain ⟨src',a,ing,_,el,rfl,len,hs,hg,hc⟩ := compile_ok ok
  cases Except.ok.inj (ingested.symm.trans ing)
  cases Except.ok.inj (elaborated.symm.trans el)
  have h : c.storage.isEmpty = false := by simpa using nonempty
  rw [hs,h] at hg
  exact storedRun (a := a) len hg (by simpa [h] using hc) sim

theorem finitePassive {a : Compiled} (small : (encode a.code).length < wordMod)
    (bytes : x.I.code = EvmBridge.codeBytes a.code)
    (enabled : x.I.perm = true)
    (safe : Grants.safe false false a.source = true)
    (sim : Corresponds x cfg c a.source (initial x (fun _ => 0) false false) (fun _ σ => x.σ = σ))
    {out : Reply} (path : a.source.eval (ElgotModel.rel machine ops)
      ⟨⟩ (initial x (fun _ => 0) false false) out) :
    Stele.runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  let s := initial x (fun _ => 0) false false
  obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl,rfl⟩ safe
  obtain ⟨k,eq⟩ := (a.source.relIffFuel machine ops _ _ _).mp ⟨path⟩
  have obs := sim k out eq
  obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
  have deny : ∀ q, permits s q → q = .log := by intro q h; cases q <;> first | rfl | cases h
  have ref : rt.Refines s (frameData x.I) (World.entry (fun _ => 0)) := ⟨rfl,rfl,rfl⟩
  cases out with
  | inl e =>
    obtain ⟨g,_,run⟩ := p.abort asm (frameData x.I) ok path (data := []) rfl ref
    rcases endsIn_to_Ξ_logs x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _) enabled
      (run.mono deny) with ⟨_,oog⟩ | ⟨gas,rev,_⟩
    · exact .outOfGas oog
    · exact (failed obs rev).toRefinement
  | inr pair =>
    obtain ⟨z,t⟩ := pair
    obtain ⟨g,_,_,run,_,_⟩ := p.sound asm (frameData x.I) ok path ref
    rcases endsIn_to_Ξ_logs x.σ x.σ₀ x.gas x.A x.I small bytes (frameData_rel _) enabled
      (run.mono deny) with ⟨_,oog⟩ | ⟨gas,A,res,_⟩
    · exact .outOfGas oog
    · obtain ⟨_,_,_,_,src,eq,data⟩ := obs
      exact .execution rfl src (.success res rfl eq data)

theorem passiveRun (small : (encode a.code).length < wordMod)
    (safe : Grants.safe false false a.source = true)
    (checked : Static.checked a.source a.code false = true)
    (sim : Passive cfg c a.source) : Stele.runtimeRefinement cfg
      (EvmBridge.codeBytes a.code) c := by
  constructor
  intro σ σ₀ gas A I bytes size
  let x : Tx := ⟨σ,σ₀,gas,A,I⟩
  let s := initial x (fun _ => 0) false false
  have h := sim x size
  split at h
  · rename_i enabled
    rcases alternatives a.source s with ⟨_,⟨path⟩⟩ | div
    · exact finitePassive (x := x) (a := a) small bytes enabled safe h path
    obtain ⟨ok⟩ := Grants.verify a.source ⟨⟩ s ⟨rfl,rfl,rfl⟩ safe
    obtain ⟨p,_,asm,_,_,_⟩ := a.assembled
    have deny : ∀ q, permits s q → q = .log := by intro q h; cases q <;> first | rfl | cases h
    have ref : rt.Refines s (frameData I) (World.entry (fun _ => 0)) := ⟨rfl,rfl,rfl⟩
    obtain ⟨g,m,low,path⟩ := p.diverges asm (frameData I) ok ref div (gas.toNat + 1)
    exact .outOfGas (reachesIn_to_Ξ_oog_logs σ σ₀ gas A I small bytes (frameData_rel I)
      enabled (path.mono deny) low)
  · rename_i no
    have disabled : I.perm = false := Bool.eq_false_iff.mpr no
    by_cases term : ∃ k out, a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = some out
    · obtain ⟨k,out,eq⟩ := term
      have obs := h k out eq
      obtain ⟨path⟩ := (a.source.relIffFuel Static.machine ops _ _ _).mpr ⟨k,eq⟩
      have run := Static.staticRun (cd := frameData I) (st := fun _ => 0) checked path
      rcases out with (_|_) | ⟨z,t⟩
      · obtain ⟨_,run⟩ := run
        rcases endsIn_to_Ξ_readOnly σ σ₀ gas A I small bytes (frameData_rel _)
          (run.mono Static.reads_false) with ⟨_,oog⟩ | ⟨gas,rev,_⟩
        · exact .outOfGas oog
        · exact (failed (x := x) (memory := fun _ σ => x.σ = σ) obs rev).toRefinement
      · obtain ⟨_,_,_,before,step,hit⟩ := run
        rcases reachesIn_to_Ξ_static_readOnly σ σ₀ gas A I small bytes (frameData_rel _)
            disabled (before.mono Static.reads_false) step hit with oog | halt
        · exact .outOfGas oog
        · obtain ⟨_,src⟩ := obs
          exact .execution rfl src (.staticHalt halt rfl)
      · obtain ⟨_,run⟩ := run
        rcases endsIn_to_Ξ_readOnly σ σ₀ gas A I small bytes (frameData_rel _)
          (run.mono Static.reads_false) with ⟨_,oog⟩ | ⟨gas,A,res,_⟩
        · exact .outOfGas oog
        · obtain ⟨_,_,_,_,src,eq,data⟩ := obs
          exact .execution rfl src (.success res rfl eq data)
    · have div (k : Nat) : a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k = none := by
        cases eq : a.source.eval (ElgotModel.fuel Static.machine ops) ⟨⟩ s k with
        | none => rfl
        | some out => exact (term ⟨k,out,eq⟩).elim
      obtain ⟨g,m,low,path⟩ := Static.diverges (cd := frameData I) (st := fun _ => 0) checked div
        (gas.toNat + 1)
      exact .outOfGas (reachesIn_to_Ξ_oog_readOnly σ σ₀ gas A I small bytes (frameData_rel I)
        (path.mono Static.reads_false) low)

theorem compile_of_passive {src : Frontend.Stele.ContractDecl} {d : Scalar}
    (empty : c.storage = [])
    (ingested : Ingest.contract c layout.storage layout.selectors = .ok src)
    (elaborated : elaborateABI src = .ok d) (sim : Passive cfg c d)
    (ok : compile layout c = .ok code) :
    Stele.runtimeRefinement cfg (EvmBridge.codeBytes code) c := by
  obtain ⟨src',a,ing,_,el,rfl,len,hs,hg,hc⟩ := compile_ok ok
  cases Except.ok.inj (ingested.symm.trans ing)
  cases Except.ok.inj (elaborated.symm.trans el)
  rw [hs,empty] at hg
  exact passiveRun (a := a) len hg (by simpa [empty] using hc) sim

end SteleBridge
