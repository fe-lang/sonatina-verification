import SteleBridge.Admission
import SteleBridge.ABI

/-! Selector tables use the first matching four-byte prefix. Arguments may
overlap the first word load, and are irrelevant to this comparison. -/

set_option autoImplicit false

namespace SteleBridge
open EvmBridge Sonatina Stele

set_option backward.match.sparseCases false in
def pick (msg : CallData) : List TransitionDecl → List Nat → Option TransitionDecl
  | t :: ts, n :: ns =>
    if 4 ≤ msg.size ∧ readBE 4 msg.bytes = n then some t else pick msg ts ns
  | _, _ => none

private theorem sigMatch (I : Ethereum.ExecutionEnv) (n : Nat) (bound : n < 2^32) :
    ((ByteArray.mk (beBytes 4 n).toArray) == I.calldata.extract 0 4) = true ↔
      4 ≤ (frameData I).size ∧ readBE 4 (frameData I).bytes = n := by
  apply selectorEq
  · simp [length_beBytes]
  · simp only [readBE_beBytes]
    exact Nat.mod_eq_of_lt bound

private noncomputable def table (ts : List TransitionDecl) :=
  (((ts.map (fun t => (t, transitionSigStr t))).map
    (Prod.map id (Ethereum.KEC ∘ String.toByteArray))).map
    (Prod.map id (fun b => b.extract 0 4)))

private theorem tablePick (I : Ethereum.ExecutionEnv) (ts : List TransitionDecl) (ids : List Nat)
    (bounds : ∀ i ∈ ids, i < 2^32)
    (eq : ts.map (fun t =>
      (Ethereum.KEC (String.toByteArray (transitionSigStr t))).extract 0 4) =
      ids.map (fun sel => ByteArray.mk (beBytes 4 sel).toArray)) :
    ((table ts).find? (fun p => p.2 == I.calldata.extract 0 4)).map Prod.fst =
      pick (frameData I) ts ids := by
  induction ts generalizing ids with
  | nil => cases ids <;> rfl
  | cons t ts ih =>
    cases ids with
    | nil => cases eq
    | cons i ids =>
      obtain ⟨first,rest⟩ := List.cons.inj eq
      have tail := ih ids (fun j h => bounds j (List.mem_cons_of_mem _ h)) rest
      have m := sigMatch I i (bounds i (by simp))
      simp only [table,List.map_cons,Prod.map_apply,id_eq,Function.comp_apply,
        first,List.find?_cons,pick] at *
      split
      · rw [if_pos (m.mp (by assumption))]; rfl
      · rename_i miss
        rw [if_neg (fun h => Bool.false_ne_true (miss.symm.trans (m.mpr h)))]
        exact tail

theorem Layout.dispatch {layout : Layout} {c : ContractDecl} {cfg : Stele.Config} (agree : layout.Agrees cfg c)
    (bounds : ∀ i ∈ layout.selectors, i < 2^32) (I : Ethereum.ExecutionEnv) :
    selectorDispatchMsg c I.calldata =
      pick (frameData I) c.transitions layout.selectors := by
  rw [← tablePick I _ _ bounds agree.1]
  unfold selectorDispatchMsg
  dsimp only
  unfold table
  split <;> rename_i h <;> rw [h] <;> rfl

theorem noFallback {c : ContractDecl} {I : Ethereum.ExecutionEnv}
    (fb : c.fallback = none) (rc : c.receive = none)
    (miss : selectorDispatchMsg c I.calldata = none) :
    dispatchMsg c I.calldata = none := by
  simp [dispatchMsg,miss,receiveDispatchMsg,rc,fb]

end SteleBridge
