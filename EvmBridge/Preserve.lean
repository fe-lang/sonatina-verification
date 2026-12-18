import EvmBridge.State
import Ethereum.Theory.StaticStorage

/-! # Frame-local preservation for passive steps

Neither the transaction-start map used for storage pricing nor the caller's
return buffer changes during a continuing instruction between messages. -/
set_option backward.match.sparseCases false

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

private def Keeps (op : Operation) :=
  ∀ ⦃cost : Nat⦄ ⦃arg : Option (UInt256 × Nat)⦄ ⦃s u : State⦄,
    step cost (op,arg) s = .ok u →
      u.σ₀ = s.σ₀ ∧ u.machineState.returnData = s.machineState.returnData

private theorem arithmetic (op : Operation.SAOp) (nz : Operation.StopArith op ≠ .STOP) :
    Keeps (.StopArith op) := by
  intro _ arg s u h
  cases op <;> try contradiction
  all_goals
    rw [step] at h; dsimp only [execBinOp,execTriOp] at h
    first
    | (cases hs : s.machineState.stack.pop2 <;> rw [hs] at h)
    | (cases hs : s.machineState.stack.pop3 <;> rw [hs] at h)
    all_goals cases h
    all_goals exact ⟨rfl,rfl⟩

private theorem comparisons (op : Operation.CBLOp) : Keeps (.CompBit op) := by
  intro _ arg s u h
  cases op
  all_goals
    rw [step] at h; dsimp only [execBinOp,execUnOp] at h
    first
    | (cases hs : s.machineState.stack.pop2 <;> rw [hs] at h)
    | (cases hs : s.machineState.stack.pop <;> rw [hs] at h)
    all_goals cases h
    all_goals exact ⟨rfl,rfl⟩

private theorem pushes (op : Operation.POp) : Keeps (.Push op) := by
  intro _ arg s u h
  cases op <;> rw [step] at h <;> dsimp only at h <;> cases arg <;> cases h <;> exact ⟨rfl,rfl⟩

private theorem dups (op : Operation.DOp) : Keeps (.Dup op) := by
  intro _ arg s u h
  cases op
  all_goals
    rw [step] at h; dsimp only [dup] at h
    split at h <;> cases h
    exact ⟨rfl,rfl⟩

private theorem swaps (op : Operation.ExOp) : Keeps (.Exchange op) := by
  intro _ arg s u h
  cases op
  all_goals
    rw [step] at h; dsimp only [swap] at h
    split at h <;> cases h
    exact ⟨rfl,rfl⟩

private theorem blocks (op : Operation.BOp) : Keeps (.Block op) := by
  intro _ arg s u h
  cases op
  all_goals
    rw [step] at h; dsimp only [unaryStateOp,unaryExecutionEnvOp,stateOp,executionEnvOp] at h
    first
    | (cases hs : s.machineState.stack.pop <;> rw [hs] at h)
    | skip
    all_goals cases h
    all_goals try exact ⟨rfl,rfl⟩

private theorem fieldStore (s : State) (k v : UInt256) :
    (s.sstore k v).σ₀ = s.σ₀ ∧
    (s.sstore k v).machineState.returnData = s.machineState.returnData := by
  unfold State.sstore
  dsimp only
  cases Std.ExtTreeMap.get! s.accountMap s.executionEnv.codeOwner
  cases s.lookupAccount s.executionEnv.codeOwner <;> exact ⟨rfl,rfl⟩

private theorem fieldTransient (s : State) (k v : UInt256) :
    (s.tstore k v).σ₀ = s.σ₀ ∧
    (s.tstore k v).machineState.returnData = s.machineState.returnData := by
  unfold State.tstore; dsimp only; cases s.lookupAccount s.executionEnv.codeOwner <;> exact ⟨rfl,rfl⟩

private theorem fieldHash (s : State) (a : UInt256) :
    (s.extCodeHash a).1.σ₀ = s.σ₀ ∧
    (s.extCodeHash a).1.machineState.returnData = s.machineState.returnData := by
  simp only [State.extCodeHash]; split <;> exact ⟨rfl,rfl⟩

private theorem flow (op : Operation.SMSFOp) : Keeps (.StackMemFlow op) := by
  intro _ arg s u h
  cases op
  all_goals
    rw [step] at h; dsimp only [unaryStateOp,binaryStateOp,machineStateOp,binaryMachineStateOp,
      ternaryMachineStateOp] at h
    first
    | (cases hs : s.machineState.stack.pop <;> rw [hs] at h)
    | (cases hs : s.machineState.stack.pop2 <;> rw [hs] at h)
    | (cases hs : s.machineState.stack.pop3 <;> rw [hs] at h)
    | skip
    all_goals cases h
    all_goals try exact ⟨rfl,rfl⟩

    all_goals first | apply fieldStore | apply fieldTransient

private theorem environment (op : Operation.EOp) : Keeps (.Env op) := by
  intro _ arg s u h
  cases op
  all_goals
    rw [step] at h; dsimp only [unaryStateOp,executionEnvOp,ternaryCopyOp,quaternaryCopyOp,
      machineStateOp] at h
    first
    | (cases hs : s.machineState.stack.pop <;> rw [hs] at h)
    | (cases hs : s.machineState.stack.pop3 <;> rw [hs] at h)
    | (cases hs : s.machineState.stack.pop4 <;> rw [hs] at h)
    | skip
    all_goals cases h
    all_goals try exact ⟨rfl,rfl⟩

    all_goals apply fieldHash

private theorem passive {o : Opcode}
    (notCall : o ≠ .call ∧ o ≠ .staticcall ∧ o ≠ .delegatecall)
    (notHalt : o ≠ .stop ∧ o ≠ .ret ∧ o ≠ .revert) : Keeps (operation o) := by
  have shape : operation o ≠ .STOP ∧ ∀ sy, operation o ≠ .System sy := by
    rcases notCall with ⟨c,x,d⟩
    rcases notHalt with ⟨st,ret,rev⟩
    cases o with
    | plain p | host p =>
      cases p <;> try contradiction
      all_goals exact ⟨nofun,fun _ => nofun⟩
    | log n =>
      have valid : ∀ i, operation (.log i) ≠ .STOP ∧ ∃ k, operation (.log i) = .Log k := by
        intro i
        obtain ⟨i,hi⟩ := i
        match i with
        | 0 | 1 | 2 | 3 | 4 => exact ⟨nofun,⟨_,rfl⟩⟩
        | i + 5 => omega
      obtain ⟨a,k,h⟩ := valid n; rw [h]; exact ⟨nofun,fun _ => nofun⟩
    | _ => first | contradiction | exact ⟨nofun,fun _ => nofun⟩
  generalize operation o = op at *
  cases op with
  | StopArith op => exact arithmetic op shape.1
  | CompBit op => exact comparisons op
  | Env op => exact environment op
  | Block op => exact blocks op
  | StackMemFlow op => exact flow op
  | Push op => exact pushes op
  | Dup op => exact dups op
  | Exchange op => exact swaps op
  | System op => exact (shape.2 op rfl).elim
  | Keccak op =>
    intro _ arg s u h
    cases op
    rw [step] at h; dsimp only [binaryMachineStateOp'] at h
    first
    | (cases hs : s.machineState.stack.pop2 <;> rw [hs] at h)
    all_goals cases h
    all_goals exact ⟨rfl,rfl⟩
  | Log op =>
    intro _ arg s u h
    cases op
    all_goals
      rw [step] at h; dsimp only [log0Op,log1Op,log2Op,log3Op,log4Op] at h
      first
      | (cases hs : s.machineState.stack.pop2 <;> rw [hs] at h)
      | (cases hs : s.machineState.stack.pop3 <;> rw [hs] at h)
      | (cases hs : s.machineState.stack.pop4 <;> rw [hs] at h)
      | (cases hs : s.machineState.stack.pop5 <;> rw [hs] at h)
      | (cases hs : s.machineState.stack.pop6 <;> rw [hs] at h)
      all_goals cases h
      all_goals exact ⟨rfl,rfl⟩

variable {cd : CallData} {code : List Opcode} {m n : Machine} {s u : State}
  {o : Opcode} {suffix : Sonatina.Bytes}

private theorem prepared {jumps : Array UInt256} {op : Operation} {g : Nat}
    (h : Z jumps op s = .ok (u,g)) :
    u.σ₀ = s.σ₀ ∧ u.machineState.returnData = s.machineState.returnData := by
  rw [(Z_ok_eq_charged_cost h).1]
  exact ⟨rfl,rfl⟩

theorem passiveFields (a : AtStep cd code m s o (.next n) suffix)
    (notCall : o ≠ .call ∧ o ≠ .staticcall ∧ o ≠ .delegatecall)
    (h : Xstep (D_J s.executionEnv.code 0) s = .ok (u,none)) :
    u.σ₀ = s.σ₀ ∧ u.machineState.returnData = s.machineState.returnData := by
  have ex := a.exec
  have exit : o ≠ .stop ∧ o ≠ .ret ∧ o ≠ .revert := by
    refine ⟨?_,?_,?_⟩ <;> intro ho <;> subst o <;> rw [Machine.exec] at ex
    · cases ex
    · split at ex <;> cases ex
    · split at ex <;> cases ex
  rw [Xstep] at h
  rw [a.decoded, Option.getD_some] at h
  dsimp only [bind, Except.bind] at h
  cases z : Z (D_J s.executionEnv.code 0) (instruction o).1 s with
  | error e => rw [z] at h; contradiction
  | ok charge =>
    rcases charge with ⟨paid,g⟩
    rw [z] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i stepped hs
      obtain ⟨pz,pd⟩ := prepared z
      obtain ⟨uz,ud⟩ := passive notCall exit (arg := (instruction o).2) hs
      split at h
      · cases h; exact ⟨uz.trans pz,ud.trans pd⟩
      · split at h <;> cases h

end EvmBridge
