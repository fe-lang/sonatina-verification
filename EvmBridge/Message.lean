import EvmBridge.Queries
import Ethereum.Theory.GasLemmas
import Ethereum.Theory.ReturnDataBound

/-! # Memory and gas at message-call boundaries

The stack operands determine the two memory windows. Both count for
expansion, but only the returned prefix overwrites the output window.
The recipient and inherited context depend on the call mode.
-/
set_option autoImplicit false

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

structure MessageFrame where
  op : HostOp
  gas : Nat
  target : Nat
  value : Nat
  inOffset : Nat
  inSize : Nat
  outOffset : Nat
  outSize : Nat
  rest : List Nat
  kind : op = .call ∨ ((op = .staticcall ∨ op = .delegatecall) ∧ value = 0)

namespace MessageFrame

variable (b : MessageFrame) {cd : CallData} {code : List Opcode} {m : Machine} {s : State}
  {t : Sonatina.Step} {h : Session} {suffix : Sonatina.Bytes}

def args : List Nat :=
  b.gas :: b.target :: (if b.op = .call then [b.value] else []) ++
    [b.inOffset,b.inSize,b.outOffset,b.outSize] ++ b.rest

set_option backward.match.sparseCases false in
def ofArgs (op : HostOp) (xs : List Nat) : Option MessageFrame :=
  match op, xs with
  | .call,g :: dst :: v :: i :: n :: o :: l :: ys =>
    some ⟨.call,g,dst,v,i,n,o,l,ys,.inl rfl⟩
  | .staticcall,g :: dst :: i :: n :: o :: l :: ys =>
    some ⟨.staticcall,g,dst,0,i,n,o,l,ys,.inr ⟨.inl rfl,rfl⟩⟩
  | .delegatecall,g :: dst :: i :: n :: o :: l :: ys =>
    some ⟨.delegatecall,g,dst,0,i,n,o,l,ys,.inr ⟨.inr rfl,rfl⟩⟩
  | _, _ => none

noncomputable def ofState (op : HostOp) (s : State) : Option MessageFrame :=
  ofArgs op (s.machineState.stack.map UInt256.toNat)

theorem ofState_eq (rel : StateRel code m s suffix) (stk : m.stack = b.args) :
    ofState b.op s = some b := by
  have words : s.machineState.stack.map UInt256.toNat = m.stack := by
    rw [rel.stack,List.map_map]
    conv => rhs; rw [← List.map_id (l := m.stack)]
    exact List.map_congr_left (fun x hx => UInt256.toNat_ofNat_of_lt (rel.ranged.stack_lt x hx))
  rw [ofState, words, stk]
  obtain ⟨op,g,dst,v,i,n,o,l,xs,hk⟩ := b
  rcases hk with rfl | ⟨rfl | rfl,rfl⟩ <;> rfl

theorem unpack {op : HostOp} (a : AtStep cd code m s (.host op) t suffix)
    (kind : op = .call ∨ op = .staticcall ∨ op = .delegatecall) :
    ∃ b : MessageFrame, ∃ h, op = b.op ∧ m.stack = b.args ∧ m.world.session = some h := by
  have he := a.exec
  rw [Machine.exec] at he
  unfold Machine.interact at he
  rcases kind with rfl | rfl | rfl
  all_goals
    split at he <;> try contradiction
    cases hs : m.world.session <;> rw [hs] at he <;> try contradiction
  · rename_i g dst v i n o l xs _ stk h
    exact ⟨⟨.call,g,dst,v,i,n,o,l,xs,.inl rfl⟩,h,rfl,stk,rfl⟩
  · rename_i g dst i n o l xs _ stk h
    exact ⟨⟨.staticcall,g,dst,0,i,n,o,l,xs,.inr ⟨.inl rfl,rfl⟩⟩,h,rfl,stk,rfl⟩
  · rename_i g dst i n o l xs _ stk h
    exact ⟨⟨.delegatecall,g,dst,0,i,n,o,l,xs,.inr ⟨.inr rfl,rfl⟩⟩,h,rfl,stk,rfl⟩

noncomputable def message (m : Machine) : Message :=
  ⟨b.gas, b.target % 2^160, b.value, memReadBytes m.world.memory b.inOffset b.inSize⟩

noncomputable def reply (cd : CallData) (m : Machine) (h : Session) : CallReply :=
  h.host.invoke h.index b.op (b.message m) (m.world.view cd)

def next (cd : CallData) (m : Machine) (h : Session) : Machine :=
  Machine.callStep cd m h b.op b.gas b.target b.value b.inOffset b.inSize b.outOffset b.outSize b.rest

def Permitted (s : State) : Prop :=
  ¬ (¬ s.executionEnv.perm ∧ (UInt256.ofNat b.value) ≠ ⟨0⟩)

noncomputable def charged (s : State) : State :=
  {s with machineState.gasAvailable :=
    s.machineState.gasAvailable.subNat (memoryExpansionCost s (operation (.host b.op)))
          machineState.execLength := s.machineState.execLength + 1}

noncomputable def cost (s : State) : Nat :=
  Ccall (AccountAddress.ofUInt256 (.ofNat b.target))
    (if b.op = .delegatecall then s.executionEnv.codeOwner else AccountAddress.ofUInt256 (.ofNat b.target))
    (.ofNat b.value) (.ofNat b.gas) s.accountMap (b.charged s).machineState s.substate

noncomputable def forwarded (s : State) : UInt256 :=
  .ofNat (Ccallgas (AccountAddress.ofUInt256 (.ofNat b.target))
    (AccountAddress.ofUInt256 (if b.op = .delegatecall then .ofNat s.executionEnv.codeOwner else .ofNat b.target))
    (.ofNat b.value) (.ofNat b.gas) s.accountMap (b.charged s).machineState s.substate)

noncomputable def warmed (s : State) : Substate :=
  (s.addAccessedAccount (AccountAddress.ofUInt256 (.ofNat b.target))).substate

noncomputable def invoke (s : State) : Except ExecutionException (UInt256 × State) :=
  Ethereum.EVM.call (b.cost s) (.ofNat b.gas)
    (if b.op = .delegatecall then .ofNat s.executionEnv.source else .ofNat s.executionEnv.codeOwner)
    (if b.op = .delegatecall then .ofNat s.executionEnv.codeOwner else .ofNat b.target)
    (.ofNat b.target) (.ofNat b.value)
    (if b.op = .delegatecall then s.executionEnv.weiValue else .ofNat b.value)
    (.ofNat b.inOffset) (.ofNat b.inSize) (.ofNat b.outOffset) (.ofNat b.outSize)
    (if b.op = .staticcall then false else s.executionEnv.perm) (b.charged s)

noncomputable def resume (flag : UInt256) (v : State) : State :=
  { v with machineState.stack := flag :: b.rest.map UInt256.ofNat
           machineState.pc := v.machineState.pc + ⟨1⟩ }

def Matches (cd : CallData) (m : Machine) (h : Session) (flag : UInt256) (v : State) : Prop :=
  flag = (if (b.reply cd m h).success then ⟨1⟩ else ⟨0⟩) ∧
  v.machineState.returnData.data.toList = (b.reply cd m h).data

noncomputable def outcome (s : State) : Except ExecutionException (State × Option (HaltCause × ByteArray)) :=
  if s.machineState.gasAvailable.toNat < memoryExpansionCost s (operation (.host b.op)) then
    .error .OutOfGass
  else if (b.charged s).machineState.gasAvailable.toNat < b.cost s then .error .OutOfGass
  else if ¬ s.executionEnv.perm ∧ (UInt256.ofNat b.value) ≠ ⟨0⟩ then .error .StaticModeViolation
  else (b.invoke s).map fun p => (b.resume p.1 p.2,none)

theorem oracle (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args) :
    Xstep (D_J s.executionEnv.code 0) s = b.outcome s := by
  have bound := a.rel.ranged.stack_len
  have stack := a.rel.stack.trans (congrArg (List.map UInt256.ofNat) stk)
  have d := a.decoded
  obtain ⟨op,g,dst,v,i,n,o,l,xs,hk⟩ := b
  rcases hk with rfl | ⟨rfl | rfl,rfl⟩
  all_goals
    first
    | rw [step_call s d]
    | rw [step_staticcall s d]
    | rw [step_delegatecall s d]
    rw [stack]
    rw [stk] at bound
    simp only [args, if_neg (show HostOp.staticcall ≠ .call by nofun), if_neg (show HostOp.delegatecall ≠ .call by nofun), ↓reduceIte,List.cons_append,List.nil_append,List.length_cons] at bound
    simp only [args, if_neg (show HostOp.staticcall ≠ .call by nofun), if_neg (show HostOp.delegatecall ≠ .call by nofun), ↓reduceIte,List.cons_append,List.nil_append,List.map_cons,List.length_cons,
      List.length_map]
    first
    | rw [if_neg (by omega : ¬ xs.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 + 1 > 1024)]
    | rw [if_neg (by omega : ¬ xs.length + 1 + 1 + 1 + 1 + 1 + 1 - 6 + 1 > 1024)]
    unfold outcome invoke
    try rw [if_neg (by exact fun h => h.2 rfl : ¬ (¬ s.executionEnv.perm ∧ UInt256.ofNat 0 ≠ ⟨0⟩))]
    rw [Ethereum.EVM.call.eq_1]
    rfl

/-- The caller's environment and instruction position survive entry into Θ.
A short reply leaves the remainder of the caller's buffer untouched. -/
def Delivered (b : MessageFrame) (s v : State) : Prop :=
  v.executionEnv = s.executionEnv ∧
  v.σ₀ = s.σ₀ ∧
  v.machineState.pc = s.machineState.pc ∧
  v.machineState.returnData.size < UInt256.size ∧
  v.machineState.memory = v.machineState.returnData.write 0 s.machineState.memory
    (UInt256.ofNat b.outOffset).toNat
    (min (UInt256.ofNat b.outSize) (UInt256.ofNat v.machineState.returnData.size)).toNat ∧
  v.machineState.activeWords = UInt256.ofNat
    (MachineState.M (MachineState.M s.machineState.activeWords.toNat
      (UInt256.ofNat b.inOffset).toNat (UInt256.ofNat b.inSize).toNat)
      (UInt256.ofNat b.outOffset).toNat (UInt256.ofNat b.outSize).toNat)

variable {flag : UInt256} {v : State}

theorem Delivered.env {b : MessageFrame} (h : Delivered b s v) : v.executionEnv = s.executionEnv := h.1

theorem Delivered.initial {b : MessageFrame} (h : Delivered b s v) : v.σ₀ = s.σ₀ := h.2.1

theorem delivered (run : b.invoke s = .ok (flag,v)) : Delivered b s v := by
  unfold invoke at run
  rw [Ethereum.EVM.call.eq_1] at run
  generalize result : (if UInt256.ofNat b.value ≤ ((b.charged s).accountMap.get? (b.charged s).executionEnv.codeOwner).option
      (⟨0⟩ : UInt256) (·.balance) ∧ (b.charged s).executionEnv.depth < 1024
      then Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ else _) = packet at run
  obtain ⟨σ,g,A,z,o⟩ := packet
  injection run with pair
  cases pair
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
  change o.size < UInt256.size
  split at result
  · exact theta_output_size_lt_uint256 result
      (Nat.lt_of_le_of_lt (ByteArray.readWithPadding_size_le ..) (UInt256.ofNat b.inSize).val.isLt)
  · cases result
    decide

private theorem minimum (a b : UInt256) : (min a b).toNat = min a.toNat b.toNat := by
  change (if a ≤ b then a else b).toNat = _
  split
  · exact (Nat.min_eq_left (by assumption : a ≤ b)).symm
  · rename_i h
    exact (Nat.min_eq_right (Nat.le_of_not_le h)).symm

private theorem expansionPair (w : UInt256) {i n o l : Nat}
    (hi : i < wordMod) (hn : n < wordMod) (ho : o < wordMod) (hl : l < wordMod) :
    (UInt256.ofNat (MachineState.M (MachineState.M w.toNat i n) o l)).toNat =
      maxNat (maxNat w.toNat (memWords i n)) (memWords o l) := by
  have inner : (UInt256.ofNat (MachineState.M w.toNat i n)).toNat = MachineState.M w.toNat i n := by
    rw [highWater w hi hn]
    cases n <;> simp [MachineState.M,memWords,maxNat,max_def]; omega
  have outer := highWater (UInt256.ofNat (MachineState.M w.toNat i n)) ho hl
  rw [inner] at outer
  rw [outer, ← inner, highWater w hi hn]

theorem localStep (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args)
    (session : m.world.session = some h) : t = .next (b.next cd m h) := by
  have exec := a.exec
  rw [Machine.exec] at exec
  unfold Machine.interact at exec
  rw [stk,session] at exec
  obtain ⟨op,g,dst,v,i,n,o,l,xs,hk⟩ := b
  rcases hk with rfl | ⟨rfl | rfl,rfl⟩ <;> exact (Option.some.inj exec).symm

theorem bounds (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args) :
    b.inOffset < wordMod ∧ b.inSize < wordMod ∧ b.outOffset < wordMod ∧ b.outSize < wordMod := by
  have words := a.rel.ranged.stack_lt
  rw [stk] at words
  obtain ⟨op,g,dst,v,i,n,o,l,xs,hk⟩ := b
  have windows : StackRanged (i :: n :: o :: l :: xs) := by
    rcases hk with rfl | ⟨rfl | rfl,rfl⟩
    · exact words.tail.tail.tail
    · exact words.tail.tail
    · exact words.tail.tail
  exact ⟨windows.head,windows.tail.head,windows.tail.tail.head,windows.tail.tail.tail.head⟩

theorem input (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args) :
    (b.charged s).machineState.memory.readWithPadding
      (UInt256.ofNat b.inOffset).toNat (UInt256.ofNat b.inSize).toNat =
        ⟨(b.message m).input.toArray⟩ := by
  obtain ⟨hi,hn,_⟩ := b.bounds a stk
  rw [UInt256.toNat_ofNat_of_lt hi,UInt256.toNat_ofNat_of_lt hn]
  exact a.rel.memory.read _ _

theorem related (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args)
    (session : m.world.session = some h) (run : b.invoke s = .ok (flag,v))
    (agree : b.Matches cd m h flag v) :
    StateRel code (b.next cd m h) (b.resume flag v) suffix := by
  obtain ⟨rfl⟩ := b.localStep a stk session
  obtain ⟨hi,hn,ho,hl⟩ := b.bounds a stk
  obtain ⟨env,_,pc,size,mem,active⟩ := b.delivered run
  obtain ⟨flagEq,bytes⟩ := agree
  refine ⟨a.ranged,env ▸ a.rel.code_eq,?_,?_,?_,?_⟩
  · change v.machineState.pc + ⟨1⟩ = _
    rw [pc]
    exact a.advance rfl
  · change flag :: b.rest.map UInt256.ofNat =
      ((if (b.reply cd m h).success then 1 else 0) :: b.rest).map UInt256.ofNat
    rw [flagEq]; split <;> rfl
  · change MemRel (memWriteBytes m.world.memory b.outOffset ((b.reply cd m h).data.take b.outSize))
      v.machineState.memory
    rw [mem, minimum, UInt256.toNat_ofNat_of_lt ho, UInt256.toNat_ofNat_of_lt hl,
        UInt256.toNat_ofNat_of_lt size]
    have len := congrArg List.length bytes
    rw [Array.length_toList, ByteArray.size_data] at len
    rw [len]
    have cp := a.rel.memory.copyWithin (src := 0) (dst := b.outOffset)
      (n := min b.outSize (b.reply cd m h).data.length) bytes (by simp)
    have cut (l : List UInt8) (n : Nat) : l.take (min n l.length) = l.take n := by
      by_cases fit : n ≤ l.length
      · rw [Nat.min_eq_left fit]
      · rw [Nat.min_eq_right (Nat.le_of_not_le fit),List.take_length,List.take_of_length_le (Nat.le_of_not_le fit)]
    rw [List.drop_zero, cut] at cp
    exact cp
  · change v.machineState.activeWords.toNat = _
    rw [active, UInt256.toNat_ofNat_of_lt hi, UInt256.toNat_ofNat_of_lt hn,
      UInt256.toNat_ofNat_of_lt ho, UInt256.toNat_ofNat_of_lt hl, expansionPair _ hi hn ho hl,
      a.rel.active]
    rfl

theorem message_static (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args)
    (denied : ¬ b.Permitted s) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  rw [b.oracle a stk]
  unfold Permitted at denied
  unfold outcome
  rw [if_pos (not_not.mp denied)]
  split <;> first | exact .inl rfl | split <;> simp

/-- A normal call supplies the exact state passed to the caller after
the return PC has been restored and the caller's stack has been updated. -/
theorem message_sim (a : AtStep cd code m s (.host b.op) t suffix) (stk : m.stack = b.args)
    (session : m.world.session = some h) (perm : b.Permitted s)
    (answer : ∀ flag v, b.invoke s = .ok (flag,v) → b.Matches cd m h flag v) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    ∃ n flag v δ, t = .next n ∧ b.invoke s = .ok (flag,v) ∧
      Xstep (D_J s.executionEnv.code 0) s = .ok (b.resume flag v,none) ∧
      0 < δ ∧ δ ≤ wordMod ∧ (b.resume flag v).machineState.gasAvailable.toNat + δ =
        s.machineState.gasAvailable.toNat ∧ StateRel code n (b.resume flag v) suffix := by
  have step := b.oracle a stk
  unfold outcome at step
  rw [if_neg perm] at step
  split at step
  · exact .inl step
  split at step
  · exact .inl step
  cases run : b.invoke s with
  | error =>
    unfold invoke at run
    rw [Ethereum.EVM.call.eq_1] at run
    generalize result : (if UInt256.ofNat b.value ≤ ((b.charged s).accountMap.get? (b.charged s).executionEnv.codeOwner).option
      (⟨0⟩ : UInt256) (·.balance) ∧ (b.charged s).executionEnv.depth < 1024
      then Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ else _) = packet at run
    obtain ⟨_,_,_,_,_⟩ := packet
    contradiction
  | ok p =>
    obtain ⟨flag,v⟩ := p
    rw [run] at step
    change Xstep _ s = .ok (b.resume flag v,none) at step
    have lower := Xstep_gas_decreases_of_continues step
    have upper : s.machineState.gasAvailable.toNat < wordMod := s.machineState.gasAvailable.isLt
    refine .inr ⟨_,flag,v,s.machineState.gasAvailable.toNat -
      (b.resume flag v).machineState.gasAvailable.toNat,b.localStep a stk session,rfl,step,?_,?_,?_,
      b.related a stk session run (answer _ _ run)⟩ <;> omega

end MessageFrame
end EvmBridge
