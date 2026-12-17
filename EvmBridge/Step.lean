import EvmBridge.Arithmetic
import EvmBridge.Code
import EvmBridge.Control
import EvmBridge.MemoryStep
import EvmBridge.Run

/-! Opcode coverage for the Cancun core. The subset restriction is checked on
the emitted opcodes. No oracle-side step, decode or destination premises are
required of the client. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

theorem atStep (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (h : m.step cd code = some t) :
    ∃ o, AtStep cd code m s o t := by
  obtain ⟨o, u, atPC, exec, bounded⟩ := Machine.step_eq_some h
  have eq : u = t := by
    cases t with
    | next => exact (Machine.bounded_next bounded).1
    | halt =>
      cases u with
      | next => rw [Machine.bounded] at bounded; split at bounded <;> cases bounded
      | halt => exact Option.some.inj bounded
  subst u
  exact ⟨o, rel, atPC, by rw [rel.code_eq, rel.pc]; exact decode_offset len atPC, exec, h⟩

theorem core_sim {o : Opcode} (len : (encode code).length < wordMod)
    (b : B1 o) (a : AtStep cd code m s o t) :
    Sim code s (o.gasBound m.world.activeWords m.stack) t := by
  have valid : Destinations code := fun {_ _} => jump_mem len
  cases o with
  | plain => exact plain_sim b a
  | stop => exact stop_sim a
  | mload => exact mload_sim a
  | mstore => exact mstore_sim a
  | jump => exact jump_sim valid a
  | jumpi => exact jumpi_sim valid a
  | jumpdest => exact jumpdest_sim a
  | push0 => exact push0_sim a
  | push => exact push_sim a
  | dup => exact dup_sim a
  | swap => exact swap_sim a
  | ret => exact ret_sim a
  | revert => exact revert_sim a
  | log | keccak256 | sload | sstore => exact False.elim b

theorem step_sim
    (core : Core code) (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (h : m.step cd code = some t) :
    Sim code s (m.gasBound code) t := by
  obtain ⟨o, a⟩ := atStep len rel h
  delta Machine.gasBound
  rw [a.atPC]
  exact core_sim len (core _ _ a.atPC) a

end EvmBridge
