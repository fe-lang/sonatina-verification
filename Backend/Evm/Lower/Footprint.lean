import Backend.Evm.EvmMachine

/-!
# Bytecode-level memory frame

The compiler writes fixed offsets by placing a literal immediately before
MSTORE. Only JUMPDEST can be entered by a taken branch, so the literal
determines the address at every reachable store, even on a back-edge.
-/

set_option autoImplicit false
namespace Sonatina.Typed.Lower

set_option backward.match.sparseCases false in
private def safeAddress (endByte : Nat) : Opcode → Bool
  | .push0 => decide (32 ≤ endByte)
  | .push w x => decide (x % 256 ^ (w.val + 1) + 32 ≤ endByte)
  | _ => false

set_option backward.match.sparseCases false in
private def storeOp : Opcode → Bool
  | .mstore => true
  | _ => false

set_option backward.match.sparseCases false in
private def dynamicWrite : Opcode → Bool
  | .codecopy | .host _ => true
  | _ => false

private def scanStores (endByte : Nat) : Bool → List Opcode → Bool
  | _, [] => true
  | ready, o :: os =>
    if dynamicWrite o || (storeOp o && !ready) then false else scanStores endByte (safeAddress endByte o) os

/-- Every MSTORE has a preceding literal addressing a whole word below
the exclusive limit, counting the encoded PUSH immediate at its actual width.
CODECOPY has a stack-supplied length, so this fixed-word policy rejects it. -/
def writesBelow (endByte : Nat) (code : List Opcode) : Bool :=
  scanStores endByte false code

variable {endByte : Nat} {code : List Opcode} {ready : Bool} {pc : Nat} {op : Opcode}
    {cd : CallData} {m n : Machine} {g : Nat}

private theorem scanHead (ok : scanStores endByte ready code = true)
    (head : nth? code 0 = some .mstore) : ready = true := by
  cases code with
  | nil => cases head
  | cons o os =>
    cases head
    cases ready with
    | false => cases ok
    | true => rfl

private theorem scanNext (ok : scanStores endByte ready code = true)
    (here : nth? code pc = some op) (next : nth? code (pc+1) = some .mstore) :
    safeAddress endByte op = true := by
  induction code generalizing ready pc with
  | nil => cases here
  | cons o os ih =>
    rw [scanStores] at ok
    split at ok
    · cases ok
    cases pc with
    | zero => cases here; exact scanHead ok next
    | succ i => exact ih ok here next

private theorem noCopy {o : Opcode} (bad : dynamicWrite o = true) (ok : scanStores endByte ready code = true)
    (here : nth? code pc = some o) : False := by
  induction code generalizing pc ready with
  | nil => cases here
  | cons o os ih =>
    cases pc with
    | zero => cases here; rw [scanStores,bad] at ok; cases ok
    | succ i =>
      rw [scanStores] at ok
      split at ok
      · cases ok
      exact ih ok here

private def Ready (endByte : Nat) (code : List Opcode) (m : Machine) : Prop :=
  nth? code m.pc = some .mstore →
    ∃ a t, m.stack = a :: t ∧ a + 32 ≤ endByte

private theorem jumpReady {a k : Nat} (hit : jumpTarget code a = some k) (s : List Nat)
    (w : World) : Ready endByte code ⟨k,s,w⟩ := by
  intro eq
  have h := (jumpTarget_spec hit).2
  cases h.symm.trans eq

private theorem stepBelow (ok : writesBelow endByte code = true)
    (step : m.step cd code = some (.next n)) (pre : Ready endByte code m) :
    Ready endByte code n ∧ ∀ i, endByte ≤ i → n.world.memory i = m.world.memory i := by
  obtain ⟨op,_,here,exec,hb⟩ := Machine.step_eq_some step
  obtain ⟨rfl,_⟩ := Machine.bounded_next hb
  have next := scanNext ok here
  have other : safeAddress endByte op = false → ∀ s w,
      Ready endByte code ⟨m.pc+1,s,w⟩ := by
    intro h s w hit
    cases h.symm.trans (next hit)
  cases op with
  | stop => cases exec
  | ret | revert => rw [Machine.exec] at exec; split at exec <;> cases exec
  | jump =>
    obtain ⟨_,_,_,_,hit,e⟩ := Machine.jump_eq_some exec
    cases e
    exact ⟨jumpReady hit _ _, fun _ _ => rfl⟩
  | jumpi =>
    obtain ⟨_,_,_,_,e⟩ := Machine.jumpi_eq_some exec
    rcases e with ⟨_,e⟩ | ⟨_,_,hit,e⟩ <;> cases e
    · exact ⟨other rfl _ _, fun _ _ => rfl⟩
    · exact ⟨jumpReady hit _ _, fun _ _ => rfl⟩
  | pushSymbol => cases exec; exact ⟨other rfl _ _, fun _ _ => rfl⟩
  | push0 | push =>
    cases exec
    exact ⟨fun h => ⟨_,_,rfl,of_decide_eq_true (next h)⟩,fun _ _ => rfl⟩
  | codecopy | host => exact (noCopy rfl ok here).elim
  | jumpdest | codesize | selfbalance => cases exec; exact ⟨other rfl _ _,fun _ _ => rfl⟩
  | plain o =>
    rw [Machine.exec] at exec
    cases h : o.eval cd m.stack <;> rw [h] at exec <;> cases exec
    exact ⟨other rfl _ _,fun _ _ => rfl⟩
  | swap i =>
    rw [Machine.exec] at exec
    cases h : exchange m.stack i.val <;> rw [h] at exec <;> cases exec
    exact ⟨other rfl _ _,fun _ _ => rfl⟩
  | dup i =>
    rw [Machine.exec] at exec
    cases h : nth? m.stack i.val <;> rw [h] at exec <;> cases exec
    exact ⟨other rfl _ _,fun _ _ => rfl⟩
  | sload | mload | sstore | keccak256 | exp | tload | tstore =>
    rw [Machine.exec] at exec
    split at exec <;> cases exec
    exact ⟨other rfl _ _,fun _ _ => rfl⟩
  | log =>
    rw [Machine.exec] at exec
    split at exec
    · split at exec <;> cases exec
      exact ⟨other rfl _ _,fun _ _ => rfl⟩
    · cases exec
    · cases exec
  | mstore =>
    obtain ⟨a,t,eq,bound⟩ := pre here
    rw [Machine.exec,eq] at exec
    cases t <;> cases exec
    exact ⟨other rfl _ _,fun _ hi => memWriteBytes_outside _ _ _ (.inr (by
      rw [length_beBytes]
      exact Nat.le_trans bound hi))⟩

private theorem pathBelow (ok : writesBelow endByte code = true)
    (run : Machine.Reaches cd code m g n) (pre : Ready endByte code m)
    (i : Nat) (hi : endByte ≤ i) : n.world.memory i = m.world.memory i := by
  induction run with
  | refl => rfl
  | step hs _ ih =>
    obtain ⟨next,prev⟩ := stepBelow ok hs pre
    exact (ih next).trans (prev i hi)

/-- The entire high-memory frame survives every reachable prefix, including
prefixes of executions which later revert or never terminate. -/
theorem writesBelow_sound {w : World} (checked : writesBelow endByte code = true)
    (run : Machine.Reaches cd code ⟨0, [], w⟩ g n) (i : Nat) (hi : endByte ≤ i) :
    n.world.memory i = w.memory i :=
  pathBelow checked run (fun head => nomatch scanHead checked head) i hi

end Sonatina.Typed.Lower
