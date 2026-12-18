import Backend.Evm.EvmMachine
import EvmBridge.Op

/-! The forward simulation relates opcode indices to byte offsets. A step is
charged exactly, including memory expansion. Positive cost for continuing
instructions supplies the induction bound for the oracle's iterator. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

/-- The oracle's finite memory is implicitly zero beyond its last byte. -/
def MemRel (m : Sonatina.Memory) (a : ByteArray) : Prop :=
  ∀ i : Nat, a.data[i]?.getD 0 = m i

def Core (code : List Opcode) : Prop := ∀ i o, nth? code i = some o → B1 o

def image (code : List Opcode) : Sonatina.Bytes → ByteArray
  | [] => codeBytes code
  | b :: bs => ⟨(encode code ++ b :: bs).toArray⟩

theorem image_data (code : List Opcode) (suffix : Sonatina.Bytes) :
    (image code suffix).data.toList = encode code ++ suffix := by
  cases suffix with
  | nil =>
    change (encode code).toArray.toList = encode code ++ []
    simp
  | cons => simp [image]

def StateRel (code : List Opcode) (m : Machine) (s : State) (suffix : Sonatina.Bytes := []) : Prop :=
  m.Ranged ∧
  s.executionEnv.code = image code suffix ∧
  s.machineState.pc = UInt256.ofNat (offset code m.pc) ∧
  s.machineState.stack = m.stack.map UInt256.ofNat ∧
  MemRel m.world.memory s.machineState.memory ∧
  s.machineState.activeWords.toNat = m.world.activeWords

namespace StateRel

variable {suffix : Sonatina.Bytes} {code : List Opcode} {m : Machine} {s : State}

theorem ranged (h : StateRel code m s suffix) :
    m.Ranged := h.1

theorem code_eq (h : StateRel code m s suffix) :
    s.executionEnv.code = image code suffix := h.2.1

theorem pc (h : StateRel code m s suffix) :
    s.machineState.pc = UInt256.ofNat (offset code m.pc) := h.2.2.1

theorem stack (h : StateRel code m s suffix) :
    s.machineState.stack = m.stack.map UInt256.ofNat := h.2.2.2.1

theorem memory (h : StateRel code m s suffix) :
    MemRel m.world.memory s.machineState.memory := h.2.2.2.2.1

theorem active (h : StateRel code m s suffix) :
    s.machineState.activeWords.toNat = m.world.activeWords := h.2.2.2.2.2

end StateRel

def output : Outcome → HaltCause × ByteArray
  | .returned data _ _ _ _ => (.success, ⟨data.toArray⟩)
  | .reverted data => (.revert, ⟨data.toArray⟩)

def Sim (code : List Opcode) (s : State) (g : Nat) (t : Sonatina.Step)
    (suffix : Sonatina.Bytes := []) : Prop :=
  (s.machineState.gasAvailable.toNat < g ∧
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
  ∃ s' h, Xstep (D_J s.executionEnv.code 0) s = .ok (s', h) ∧
    s'.machineState.gasAvailable.toNat + g = s.machineState.gasAvailable.toNat ∧
    s'.executionEnv = s.executionEnv ∧ s'.accountMap = s.accountMap ∧
    s'.substate.logSeries = s.substate.logSeries ∧
    match t with
    | .next n => h = none ∧ 0 < g ∧ StateRel code n s' suffix
    | .halt o => h = some (output o)

def AtStep (cd : CallData) (code : List Opcode) (m : Machine) (s : State)
    (o : Opcode) (t : Sonatina.Step) (suffix : Sonatina.Bytes := []) : Prop :=
  StateRel code m s suffix ∧
  nth? code m.pc = some o ∧
  decode s.executionEnv.code s.machineState.pc = some (instruction o) ∧
  m.exec cd code o = some t ∧
  m.step cd code = some t

namespace AtStep

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State}
  {o : Opcode} {t : Sonatina.Step}

theorem rel (h : AtStep (suffix := suffix) cd code m s o t) :
    StateRel code m s suffix := h.1

theorem atPC (h : AtStep (suffix := suffix) cd code m s o t) :
    nth? code m.pc = some o := h.2.1

theorem decoded (h : AtStep (suffix := suffix) cd code m s o t) :
    decode s.executionEnv.code s.machineState.pc = some (instruction o) := h.2.2.1

theorem exec (h : AtStep (suffix := suffix) cd code m s o t) :
    m.exec cd code o = some t := h.2.2.2.1

theorem step (h : AtStep (suffix := suffix) cd code m s o t) :
    m.step cd code = some t := h.2.2.2.2

end AtStep

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m n : Machine} {s : State}
  {o : Opcode} {t : Sonatina.Step}

theorem AtStep.ranged (a : AtStep (suffix := suffix) cd code m s o (.next n)) : n.Ranged :=
  a.rel.ranged.step a.step

theorem word_add (a b : Nat) :
    UInt256.ofNat a + UInt256.ofNat b = UInt256.ofNat (a + b) := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a % UInt256.size + b % UInt256.size) % UInt256.size = (a + b) % UInt256.size
  exact (Nat.add_mod _ _ _).symm

theorem AtStep.advance (a : AtStep (suffix := suffix) cd code m s o t) (sz : o.size = 1) :
    s.machineState.pc + ⟨1⟩ = UInt256.ofNat (offset code (m.pc + 1)) := by
  rw [a.rel.pc, offset_succ _ _ _ a.atPC, sz]
  exact word_add _ 1

end EvmBridge
