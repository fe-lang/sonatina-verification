import EvmBridge.CodeCopy

/-! # Oracle observations of a running call frame

Account queries warm the queried address. GAS returns the balance after
the charge. None of these observations writes storage or appends a log.
-/

set_option autoImplicit false

set_option backward.match.sparseCases false

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {m : Machine} {s : State}
  {t : Sonatina.Step} {op : HostOp} {suffix : Sonatina.Bytes} {bound : Nat}

/-- The precise debit may be less than the compiler's bound. -/
def ReadSim (code : List Opcode) (m : Machine) (s : State) (bound : Nat) (t : Sonatina.Step)
    (suffix : Sonatina.Bytes) : Prop :=
  ∃ n δ, t = .next n ∧ n.world.storage = m.world.storage ∧
    n.world.transient = m.world.transient ∧ n.world.logs = m.world.logs ∧
    0 < δ ∧ δ ≤ bound ∧ bound ≤ 22100 * δ ∧ Sim code s δ t suffix

theorem ReadSim.toWorld {view : Observation} {P : Access → Prop} {σ : AccountMap} {init : Option LogSeries}
    (h : ReadSim code m s bound t cd.codeTail)
    (sr : AccountRel view (current cd m.world) P σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    (lr : Journal s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim view (current cd m.world) P σ init code s bound t := by
  obtain ⟨n,δ,rfl,st,tr,ls,pos,le,cap,sim⟩ := h
  rcases sim with ⟨gas,err⟩ | ⟨s',halt,step,charge,env,accounts,logs,none,_,rel⟩
  · exact .inl ⟨Nat.lt_of_lt_of_le gas le,err⟩
  refine .inr ⟨s',halt,δ,step,le,charge,env,none,pos,cap,rel,?_⟩
  rw [st,tr,ls,accounts]
  exact ⟨sr,fun start e => logs.trans (lr start e)⟩

def IsQuery (op : HostOp) : Prop :=
  op = .gas ∨ op = .balance ∨ op = .extcodesize ∨ op = .extcodehash ∨ op = .blockhash

noncomputable def queryAnswer (s : State) (op : HostOp) (x : Nat) : UInt256 :=
  match op with
  | .gas => (s.machineState.gasAvailable.subNat 2).toUInt256
  | .balance => (s.balance (.ofNat x)).2
  | .extcodesize => (s.extCodeSize (.ofNat x)).2
  | .extcodehash => (s.extCodeHash (.ofNat x)).2
  | .blockhash => s.blockHash (.ofNat x)
  | _ => ⟨0⟩

def Answers (cd : CallData) (m : Machine) (s : State) (op : HostOp) : Prop :=
  ∀ h, m.world.session = some h → ∀ x, wrap256 (h.host.query h.index op x (m.world.view cd)) =
    (queryAnswer s op x).toNat

private noncomputable def debit (s : State) (op : HostOp) (x : Nat) : Nat :=
  match op with
  | .gas => 2
  | .blockhash => 20
  | _ => Caccess (AccountAddress.ofUInt256 (.ofNat x)) s.substate

private noncomputable def events (s : State) (op : HostOp) (x : Nat) : Substate :=
  match op with
  | .gas | .blockhash => s.substate
  | _ => {s.substate with accessedAccounts :=
      s.substate.accessedAccounts.insert (AccountAddress.ofUInt256 (.ofNat x))}

private noncomputable def readResult (s : State) (op : HostOp) (x : Nat) (rest : List Nat) :
    Except ExecutionException (State × Option (HaltCause × ByteArray)) :=
  if s.machineState.gasAvailable.toNat < debit s op x then .error .OutOfGass
  else .ok ({s with
    substate := events s op x
    machineState.stack := queryAnswer s op x :: rest.map UInt256.ofNat
    machineState.gasAvailable := s.machineState.gasAvailable.subNat (debit s op x)
    machineState.pc := s.machineState.pc + ⟨1⟩
    machineState.execLength := s.machineState.execLength + 1 }, none)

private theorem queryStep_sim {h : Session} {x : Nat} {rest : List Nat}
    (a : AtStep cd code m s (.host op) (.next (Machine.queryStep cd m h op x rest)) suffix)
    (kind : IsQuery op) (answer : Answers cd m s op) (session : m.world.session = some h)
    (oracle : rest.length + 1 ≤ 1024 →
      Xstep (D_J s.executionEnv.code 0) s = readResult s op x rest) :
    ReadSim code m s (op.gasBound m.world.activeWords m.stack)
      (.next (Machine.queryStep cd m h op x rest)) suffix := by
  have limits : 0 < debit s op x ∧ debit s op x ≤ op.gasBound m.world.activeWords m.stack ∧
      op.gasBound m.world.activeWords m.stack ≤ 22100 * debit s op x := by
    rcases kind with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [debit,HostOp.gasBound,Caccess]; first | decide | (split <;> decide)
  obtain ⟨pos,le,cap⟩ := limits
  refine ⟨_,_,rfl,rfl,rfl,rfl,pos,le,cap,?_⟩
  have eq := oracle a.ranged.stack_len
  unfold readResult at eq
  split at eq
  · exact .inl ⟨by assumption,eq⟩
  · rename_i enough
    refine .inr ⟨_,_,eq,Nat.sub_add_cancel (Nat.le_of_not_gt enough),rfl,rfl,?_,rfl,pos,
      a.ranged,a.rel.code_eq,?_,?_,a.rel.memory,a.rel.active⟩
    · cases op <;> rfl
    · exact a.advance rfl
    · change queryAnswer s op x :: rest.map UInt256.ofNat =
        (wrap256 (h.host.query h.index op x (m.world.view cd)) :: rest).map UInt256.ofNat
      rw [List.map_cons,answer h session]
      exact congrArg (fun v => v :: rest.map UInt256.ofNat)
        (congrArg UInt256.mk (Fin.ext (wrap256_of_lt (queryAnswer s op x).val.isLt).symm))

theorem query_sim (a : AtStep cd code m s (.host op) t suffix)
    (kind : IsQuery op) (answer : Answers cd m s op) :
    ReadSim code m s (op.gasBound m.world.activeWords m.stack) t suffix := by
  have exec := a.exec
  rw [Machine.exec] at exec
  unfold Machine.interact at exec
  rcases kind with rfl | rfl | rfl | rfl | rfl
  · cases session : m.world.session <;> rw [session] at exec <;> cases exec
    refine queryStep_sim a (.inl rfl) answer session ?_
    intro bound
    rw [step_gas s a.decoded, a.rel.stack, List.length_map, Nat.sub_zero, if_neg (Nat.not_lt.mpr bound)]
    rfl
  all_goals
    cases hs : m.stack with
    | nil => rw [hs] at exec; cases exec
    | cons x rest =>
      rw [hs] at exec
      cases session : m.world.session <;> rw [session] at exec <;> cases exec
      refine queryStep_sim a (by simp [IsQuery]) answer session ?_
      intro bound
      first
      | rw [step_balance s a.decoded]
      | rw [step_extcodesize s a.decoded]
      | rw [step_extcodehash s a.decoded]
      | rw [step_blockhash s a.decoded]
      rw [a.rel.stack,hs]
      simp only [List.map_cons, List.length_cons, List.length_map, Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero, if_neg (Nat.not_lt.mpr bound)]
      first
      | rfl
      | unfold readResult
        simp only [debit,queryAnswer,State.extCodeHash,State.dead,State.lookupAccount]
        rw [apply_ite Prod.snd]
        rfl

theorem returndatasize_sim (a : AtStep cd code m s .returndatasize t suffix)
    (data : s.machineState.returnData.data.toList = m.world.returnData) :
    ReadSim code m s 2 t suffix := by
  have exec := a.exec
  rw [Machine.exec] at exec
  unfold Machine.interact at exec
  cases session : m.world.session <;> rw [session] at exec <;> cases exec
  refine ⟨_,2,rfl,rfl,rfl,rfl,by decide,by decide,by decide,?_⟩
  refine stackSim (xs := wrap256 m.world.returnData.length :: m.stack) a rfl (by decide) rfl ?_
  intro bound
  have len := congrArg List.length data
  rw [Array.length_toList, ByteArray.size_data] at len
  rw [step_returndatasize s a.decoded, a.rel.stack, List.length_map, Nat.sub_zero,
    if_neg (Nat.not_lt.mpr (show m.stack.length + 1 ≤ 1024 from bound)), len]
  unfold stackResult
  simp only [List.map_cons,ofNat_wrap256]
  rfl

open private atWrite from EvmBridge.CodeCopy

/-- A valid RETURNDATACOPY reads the whole slice. Unlike CODECOPY it
cannot use padding to complete a short input. -/
theorem MemRel.copyWithin {mem : Sonatina.Memory} {a b : ByteArray}
    {data : Sonatina.Bytes} {src dst n : Nat}
    (h : MemRel mem b) (bytes : a.data.toList = data) (fit : src + n ≤ data.length) :
    MemRel (memWriteBytes mem dst ((data.drop src).take n)) (a.write src b dst n) := by
  have size : ((data.drop src).take n).length = n := by simp [List.length_drop]; omega
  intro i
  rw [atWrite, h]
  unfold memWriteBytes
  rw [nth?_eq_getElem?]
  by_cases start : dst ≤ i
  · rw [if_pos start]
    by_cases stop : i < dst + n
    · rw [if_pos ⟨start, stop⟩, List.getElem?_take, if_pos (by omega),
          List.getElem?_drop, ← bytes, Array.getElem?_toList,
          Array.getElem?_eq_getElem (by rw [← Array.length_toList,bytes]; omega)]
      rfl
    · rw [if_neg (by omega),List.getElem?_eq_none (by omega)]
  · rw [if_neg start, if_neg (by omega)]

theorem returndatacopy_sim (a : AtStep cd code m s .returndatacopy t suffix)
    (data : s.machineState.returnData.data.toList = m.world.returnData) :
    ReadSim code m s (HostOp.returndatacopy.gasBound m.world.activeWords m.stack) t suffix := by
  have he := a.exec
  rw [Machine.exec] at he
  unfold Machine.interact at he
  have stack : ∃ off src n tail, m.stack = off :: src :: n :: tail := by
    cases hs : m.stack with
    | nil => rw [hs] at he; contradiction
    | cons off rest =>
      rw [hs] at he
      cases hr : rest with
      | nil => rw [hr] at he; contradiction
      | cons src more =>
        rw [hr] at he
        cases hm : more with
        | nil => rw [hm] at he; contradiction
        | cons n tail => exact ⟨_,_,_,_,rfl⟩
  obtain ⟨off,src,n,tail,hs⟩ := stack
  rw [hs] at he
  dsimp only at he
  split at he <;> try contradiction
  rename_i fit
  cases session : m.world.session <;> rw [session] at he <;> cases he
  have bound : ¬ s.machineState.stack.length - 3 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl := wr.tail.tail.head
  have hs1 := UInt256.toNat_ofNat_of_lt wr.tail.head
  have hs2 := UInt256.toNat_ofNat_of_lt hl
  have charge : memoryExpansionCost s .RETURNDATACOPY = expansion m.world.activeWords off n := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho, hs2,
          expansion_eq _ wr.head hl]
    rw [a.rel.active]
  have hop := step_returndatacopy s a.decoded
  have len := congrArg List.length data
  rw [Array.length_toList, ByteArray.size_data] at len
  rw [hs]
  change ReadSim _ _ _ (3 + 3 * ((n+31)/32) + expansion m.world.activeWords off n) _ _
  refine ⟨_,_,rfl,rfl,rfl,rfl,?_,Nat.le_refl _,by omega,?_⟩
  · omega
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, Sat256.subNat_toNat, GasConstants.Gverylow,
    GasConstants.Gcopy, ho, hs1, hs2, len, if_neg (Nat.not_lt_of_ge fit)] at hop
  split at hop
  · exact .inl ⟨by omega,hop⟩
  · split at hop
    · exact .inl ⟨by omega,hop⟩
    · refine .inr ⟨_,_,hop,?_,rfl,rfl,rfl,rfl,by omega,a.ranged,a.rel.code_eq,a.advance rfl,
        rfl,a.rel.memory.copyWithin data fit,?_⟩
      · simp only [Sat256.subNat_toNat]
        omega
      · exact (highWater _ wr.head hl).trans (congrArg (fun n => maxNat n _) a.rel.active)

end EvmBridge
