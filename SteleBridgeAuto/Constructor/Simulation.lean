import SteleBridgeAuto.Constructor.Loader
import SteleBridgeAuto.Constructor.Publish

/-! # Open-block constructor simulation

The same verified sequent lowering supplies all three outcomes. The
argument load runs before every path. Only a normal fallthrough executes
the publisher. Back-edges retain the backend's confined-prefix theorem.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open SonatinaExamples.Stele SonatinaExamples.Stele.Constructor
open Frontend.Stele Frontend.Stele.Constructor
open Reasoning.Theory

variable {decl : Decl} {outs : List Param} {d : Constructor.Term decl outs}
  {args : Bytes} {sites : List Nat} {runtime : ByteArray}
  {w : World} {cd : CallData} {s : State}

abbrev env (d : Constructor.Term decl outs) (args : Bytes) :=
  d.thin.select (initial (wordAt args) decl.inputs)

def Simulation (img : Image d runtime.size sites)
    (cd : CallData) (w : World) (args : Bytes) (s : State) : Prop :=
  ((∀ n, d.term.eval (ElgotModel.fuel machine ops) (env d args) s n = none) →
    ∀ k, Spends cd img.ops (permits s) ⟨0,[],w⟩ k) ∧
  (d.term.eval (ElgotModel.rel machine ops) (env d args) s (.inl ()) →
    ∃ g, Machine.EndsIn cd img.ops (permits s) ⟨0,[],w⟩ g (.reverted [])) ∧
  ∀ {x t}, d.term.eval (ElgotModel.rel machine ops) (env d args) s (.inr (.inl x,t)) →
    ∀ words : List (Nat × Ethereum.UInt256), sites = words.map Prod.fst →
    enc (Internal.frame outs) x = words.map (fun p => p.2.toNat) →
    t.aux.present = cd.present ∧ ∃ g logs, Machine.EndsIn cd img.ops (permits s) ⟨0,[],w⟩ g
      (.returned (writeCascade runtime words).data.toList t.store logs t.aux.transient)

theorem simulation (img : Image d runtime.size sites)
    (tail : cd.codeTail = runtime.data.toList ++ args) (ref : refines s cd w)
    (enabled : s.aux.enabled = true)
    (verify : Command.Verify ops spec false (fun _ => Unit) d.term (env d args) s) :
    Simulation (runtime := runtime) img cd w args s := by
  have sim := @img.lowered.sound [] rfl (env d args) s (fun _ => Unit) false verify
  rw [nilR] at sim
  obtain ⟨pc,load,placed⟩ := Placed.before (assemble_placed img.placement)
  rw [← img.size] at load
  have len : runtime.data.toList.length = runtime.size := Array.length_toList
  have valid := valid_input decl ((encode img.ops).length + runtime.data.toList.length)
    (by rw [img.size,len]; exact img.fits)
  obtain ⟨_,dst,start,st,tr,_⟩ := loader_run (allowed := permits s) (w := w)
    decl.inputs tail valid d.thin (by rw [len]; exact load)
  have agree : rt.Refines s cd dst := by
    show refines s cd dst
    exact ⟨ref.1,ref.2.1.trans st.symm,ref.2.2.1,ref.2.2.2.1,
      fun h => ⟨(ref.2.2.2.2 h).1,(ref.2.2.2.2 h).2.1.trans tr.symm,(ref.2.2.2.2 h).2.2⟩⟩
  let a : Targets := fun _ => (0,0)
  obtain ⟨b,_,p,hits,adj,_,jump⟩ := img.object.links (a := a) placed True.intro
    (fun bad => False.elim (bad rfl))
  refine ⟨?_, ?_, ?_⟩
  · intro timeout k
    exact Spends.before start (sim.progress (timeout _) agree p hits adj)
  · intro path
    obtain ⟨_,_,run⟩ := sim.run (data := []) path agree rfl
    obtain ⟨_,_,done⟩ := run (pushTarget b a) p hits adj
    exact ⟨_,start.ends done⟩
  · intro x t path words loc data
    obtain ⟨mid,ch,done⟩ := sim.run (data := []) path agree True.intro
    obtain ⟨_,_,go⟩ := done (pushTarget b a) p hits adj
    change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc (Internal.frame outs) x ++ [], mid⟩ at go
    rw [data,List.append_nil] at go
    obtain ⟨_,handler,_,_,enter,_⟩ := jump (reachedPC p go)
    obtain ⟨_,toHandler⟩ := enter (s := words.map (fun q => q.2.toNat))
      (by rw [loc]; simp) cd mid (permits s)
    change Placed (publish img.head runtime.size sites) _ _ _ ⟨⟩ at handler
    have bounds : ∀ p ∈ words, p.1 + 32 ≤ runtime.size := by
      intro q member
      have safe := img.bounded
      rw [loc] at safe
      exact of_decide_eq_true (List.all_eq_true.mp safe _ (List.mem_map.mpr ⟨q,member,rfl⟩))
    have short : (encode img.ops).length < 65536 := by
      have fit := img.fits
      rw [img.size]
      omega
    subst sites
    rw [← img.size] at handler
    obtain ⟨_,finish⟩ := publish_run (allowed := permits s) words mid handler tail short img.limit bounds
    have aux := ch.2.2.2.2.2.2.1.symm.trans enabled
    rw [← ch.1.2.1,← (ch.1.2.2.2.2 aux).2.1] at finish
    exact ⟨ch.1.2.2.2.1,_,mid.logs,((start.trans go).trans toHandler).ends finish⟩

end SteleBridge.Creation
