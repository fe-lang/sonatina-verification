import EvmBridge.Scalar
import EvmBridge.State
import Ethereum.Theory.OpcodeLemmas
import Mathlib.Tactic.FinCases

/-! Stack-only instructions preserve the world and charge a fixed amount of gas. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM
open Ethereum.UInt256 (ofNat)

private theorem word_ext {x y : UInt256} (h : x.toNat = y.toNat) : x = y :=
  congrArg UInt256.mk (Fin.ext h)

private theorem add_word (a b : Nat) :
    ofNat a + ofNat b = ofNat (wrap256 (a + b)) := by
  apply word_ext
  change (a % wordMod + b % wordMod) % wordMod = wrap256 (wrap256 (a + b))
  rw [wrap256_idempotent]
  exact (Nat.add_mod a b wordMod).symm

private theorem mul_word (a b : Nat) :
    UInt256.mul (ofNat a) (ofNat b) = ofNat (wrap256 (a * b)) := by
  apply word_ext
  change ((a % wordMod) * (b % wordMod)) % wordMod = wrap256 (wrap256 (a * b))
  rw [wrap256_idempotent]
  exact (Nat.mul_mod a b wordMod).symm

private theorem sub_word (a b : Nat) :
    UInt256.sub (ofNat a) (ofNat b) = ofNat (wrap256 (wordMod + wrap256 a - wrap256 b)) := by
  apply word_ext
  change wrap256 (wordMod - wrap256 b + wrap256 a) = wrap256 (wrap256 _)
  rw [wrap256_idempotent, Nat.sub_add_comm (show wrap256 b ≤ wordMod from (ofNat b).val.isLt.le)]

private theorem div_word (a b : Nat) :
    UInt256.div (ofNat a) (ofNat b) = ofNat (wrap256 a / wrap256 b) := by
  apply word_ext
  exact (wrap256_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ofNat a).val.isLt)).symm

private theorem mod_word (a b : Nat) :
    UInt256.mod (ofNat a) (ofNat b) =
      ofNat (if wrap256 b = 0 then 0 else wrap256 a % wrap256 b) := by
  have hb : ((ofNat b).val == 0) = true ↔ wrap256 b = 0 := by
    rw [beq_iff_eq, Fin.ext_iff]; rfl
  unfold UInt256.mod
  split
  · rename_i h; rw [if_pos (hb.mp h)]; rfl
  · rename_i h; rw [if_neg (mt hb.mpr h)]
    apply word_ext
    exact (wrap256_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (ofNat a).val.isLt)).symm

private theorem lt_word (a b : Nat) :
    UInt256.lt (ofNat a) (ofNat b) =
      ofNat (if wrap256 a < wrap256 b then 1 else 0) := by
  have h : ofNat a < ofNat b ↔ wrap256 a < wrap256 b := Iff.rfl
  simp only [UInt256.lt, UInt256.fromBool, Bool.toUInt256, decide_eq_true_eq, h]
  rw [apply_ite ofNat]

private theorem gt_word (a b : Nat) :
    UInt256.gt (ofNat a) (ofNat b) =
      ofNat (if wrap256 b < wrap256 a then 1 else 0) :=
  lt_word b a

private theorem eq_word (a b : Nat) :
    UInt256.eq (ofNat a) (ofNat b) =
      ofNat (if wrap256 a = wrap256 b then 1 else 0) := by
  have h : ofNat a = ofNat b ↔ wrap256 a = wrap256 b :=
    ⟨congrArg UInt256.toNat, fun e => word_ext e⟩
  simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, decide_eq_true_eq, h]
  rw [apply_ite ofNat]

private theorem zero_word (a : Nat) :
    UInt256.isZero (ofNat a) = ofNat (if wrap256 a = 0 then 1 else 0) := by
  have h : ofNat a = ⟨0⟩ ↔ wrap256 a = 0 := ⟨congrArg UInt256.toNat, fun e => word_ext e⟩
  simp only [UInt256.isZero, UInt256.eq0, UInt256.fromBool, Bool.toUInt256, beq_iff_eq, h]
  rw [apply_ite ofNat]

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State}
  {o : Opcode} {t : Sonatina.Step}

noncomputable def stackResult (s : State) (g : Nat) (xs : List Nat) :
    Except ExecutionException (State × Option (HaltCause × ByteArray)) :=
  if s.machineState.gasAvailable.toNat < g then .error .OutOfGass
  else .ok ({s with
    machineState.stack := xs.map ofNat
    machineState.gasAvailable := s.machineState.gasAvailable.subNat g
    machineState.pc := s.machineState.pc + ⟨1⟩
    machineState.execLength := s.machineState.execLength + 1 }, none)

theorem stackSim {xs : List Nat} {g : Nat}
    (a : AtStep (suffix := suffix) cd code m s o t) (sz : o.size = 1) (pos : 0 < g)
    (out : t = m.advance xs)
    (run : xs.length ≤ 1024 → Xstep (D_J s.executionEnv.code 0) s = stackResult s g xs) :
    Sim (suffix := suffix) code s g t := by
  subst t
  have ranged := a.rel.ranged.step a.step
  have step := run ranged.stack_len
  unfold stackResult at step
  split at step
  · exact .inl ⟨by assumption, step⟩
  · rename_i h
    exact .inr ⟨_, _, step, Nat.sub_add_cancel (Nat.le_of_not_gt h), rfl, rfl, rfl, rfl, pos,
      ranged, a.rel.code_eq, a.advance sz, rfl, a.rel.memory, a.rel.active⟩

/-- Fixed-cost arithmetic, comparisons and POP. -/
theorem plain_sim {op : PlainOp} (b : B1 (.plain op)) (a : AtStep (suffix := suffix) cd code m s (.plain op) t) :
    Sim (suffix := suffix) code s ((Opcode.plain op).gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  change (op.eval cd m.stack).map m.advance = some t at he
  obtain ⟨xs, hx, ht⟩ := Option.map_eq_some_iff.mp he
  refine stackSim a rfl (by change 0 < op.gas; cases op <;> decide) ht.symm ?_
  intro bound
  cases op <;> try exact False.elim b
  all_goals
    have hd := a.decoded
    first
    | rw [step_add s hd]
    | rw [step_mul s hd]
    | rw [step_sub s hd]
    | rw [step_div s hd]
    | rw [step_mod s hd]
    | rw [step_lt s hd]
    | rw [step_gt s hd]
    | rw [step_eq s hd]
    | rw [step_iszero s hd]
    | rw [step_pop s hd]
    | rw [step_sdiv s hd]
    | rw [step_smod s hd]
    | rw [step_signextend s hd]
    | rw [step_slt s hd]
    | rw [step_sgt s hd]
    | rw [step_and s hd]
    | rw [step_or s hd]
    | rw [step_xor s hd]
    | rw [step_not s hd]
    | rw [step_byte s hd]
    | rw [step_shl s hd]
    | rw [step_shr s hd]
    | rw [step_sar s hd]
    rw [a.rel.stack]
    generalize m.stack = src at *
    cases src
    · cases hx
    rename_i x tail
    first | cases hx | (cases tail <;> cases hx)
    simp only [List.map_cons, List.length_cons, List.length_map, Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero, Nat.add_zero, add_word, mul_word, sub_word, div_word, mod_word,
      lt_word, gt_word, eq_word, zero_word, Words.sdiv_eq, Words.smod_eq, Words.signextend_eq,
      Words.slt_eq, Words.sgt_eq, Words.land_eq, Words.lor_eq, Words.xor_eq, Words.lnot_eq,
      Words.byteAt_eq, Words.shl_eq, Words.shr_eq, Words.sar_eq, Words.as_word]
    erw [if_neg (Nat.not_lt_of_ge bound)]
    rfl

/-- Expose a stack prefix once, including the word selected for copying or exchange. -/
private theorem expose {xs : List Nat} {n x : Nat} (h : nth? xs n = some x) :
    ∃ (p : Fin n → Nat) (tail : List Nat), xs = List.ofFn p ++ x :: tail := by
  rw [nth?_eq_getElem?] at h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have len : (xs.take n).length = n := List.length_take_of_le lt.le
  refine ⟨fun i => (xs.take n).get (i.cast len.symm), xs.drop (n + 1), ?_⟩
  have prefix_eq : ∀ l : List Nat, ∀ hl : l.length = n,
      List.ofFn (fun i : Fin n => l.get (i.cast hl.symm)) = l := by
    intro l hl
    generalize n = k at hl ⊢
    subst k
    exact List.ofFn_get l
  rw [prefix_eq _ len, ← List.drop_eq_getElem_cons lt, List.take_append_drop]

private theorem dupStep {n : Fin 16} {v : Nat} {p : Fin n.val → Nat} {tail : List Nat}
    (hd : decode s.executionEnv.code s.machineState.pc = some (instruction (.dup n)))
    (hs : s.machineState.stack = (List.ofFn p ++ v :: tail).map ofNat)
    (hl : ¬ s.machineState.stack.length - (n.val + 1) + (n.val + 2) > 1024) :
    Xstep (D_J s.executionEnv.code 0) s =
      stackResult s 3 (v :: (List.ofFn p ++ v :: tail)) := by
  fin_cases n
  all_goals
    first
    | rw [step_dup1 s hd]
    | rw [step_dup2 s hd]
    | rw [step_dup3 s hd]
    | rw [step_dup4 s hd]
    | rw [step_dup5 s hd]
    | rw [step_dup6 s hd]
    | rw [step_dup7 s hd]
    | rw [step_dup8 s hd]
    | rw [step_dup9 s hd]
    | rw [step_dup10 s hd]
    | rw [step_dup11 s hd]
    | rw [step_dup12 s hd]
    | rw [step_dup13 s hd]
    | rw [step_dup14 s hd]
    | rw [step_dup15 s hd]
    | rw [step_dup16 s hd]
    rw [hs] at hl ⊢
    simp only [List.ofFn_succ, List.ofFn_zero, List.nil_append, List.cons_append, List.map_cons] at hl ⊢
    erw [if_neg hl]
    rfl

theorem dup_sim {n : Fin 16} (a : AtStep (suffix := suffix) cd code m s (.dup n) t) :
    Sim (suffix := suffix) code s 3 t := by
  have he := a.exec
  rw [Machine.exec] at he
  obtain ⟨v, hv, ht⟩ := Option.map_eq_some_iff.mp he
  refine stackSim a rfl (by decide) ht.symm ?_
  intro bound
  obtain ⟨p, tail, hp⟩ := expose hv
  rw [hp] at bound ⊢
  have hs := a.rel.stack.trans (congrArg (List.map ofNat) hp)
  refine dupStep a.decoded hs ?_
  rw [hs]
  simp only [List.length_map, List.length_append, List.length_cons, List.length_ofFn] at bound ⊢
  omega

private theorem swapStep {n : Fin 16} {x v : Nat} {p : Fin n.val → Nat} {tail : List Nat}
    (hd : decode s.executionEnv.code s.machineState.pc = some (instruction (.swap n)))
    (hs : s.machineState.stack = (x :: (List.ofFn p ++ v :: tail)).map ofNat)
    (hl : ¬ s.machineState.stack.length - (n.val + 2) + (n.val + 2) > 1024) :
    Xstep (D_J s.executionEnv.code 0) s =
      stackResult s 3 (v :: (List.ofFn p ++ x :: tail)) := by
  fin_cases n
  all_goals
    first
    | rw [step_swap1 s hd]
    | rw [step_swap2 s hd]
    | rw [step_swap3 s hd]
    | rw [step_swap4 s hd]
    | rw [step_swap5 s hd]
    | rw [step_swap6 s hd]
    | rw [step_swap7 s hd]
    | rw [step_swap8 s hd]
    | rw [step_swap9 s hd]
    | rw [step_swap10 s hd]
    | rw [step_swap11 s hd]
    | rw [step_swap12 s hd]
    | rw [step_swap13 s hd]
    | rw [step_swap14 s hd]
    | rw [step_swap15 s hd]
    | rw [step_swap16 s hd]
    rw [hs] at hl ⊢
    simp only [List.ofFn_succ, List.ofFn_zero, List.nil_append, List.cons_append, List.map_cons] at hl ⊢
    erw [if_neg hl]
    rfl

theorem swap_sim {n : Fin 16} (a : AtStep (suffix := suffix) cd code m s (.swap n) t) :
    Sim (suffix := suffix) code s 3 t := by
  have he := a.exec
  rw [Machine.exec] at he
  cases h : m.stack with
  | nil => rw [h] at he; cases he
  | cons x src =>
    rw [h, exchange] at he
    obtain ⟨_, hex, ht⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hex
    refine stackSim a rfl (by decide) ht.symm ?_
    intro bound
    obtain ⟨p, tail, hp⟩ := expose hv
    rw [hp, List.set_append_right _ _ (List.length_ofFn.le), List.length_ofFn, Nat.sub_self] at bound ⊢
    have hs := a.rel.stack
    rw [h, hp] at hs
    refine swapStep a.decoded hs ?_
    rw [hs]
    simp only [List.length_map, List.length_append, List.length_cons, List.length_ofFn,
      List.set_cons_zero] at bound ⊢
    omega

theorem exp_sim (a : AtStep (suffix := suffix) cd code m s .exp t) :
    Sim (suffix := suffix) code s (Opcode.exp.gasBound m.world.activeWords m.stack) t := by
  have exec := a.exec
  rw [Machine.exec] at exec
  split at exec <;> try contradiction
  rename_i x y xs stack
  cases exec
  rw [stack]
  change Sim (suffix := suffix) code s (Scalar.expGas y) _
  refine stackSim a rfl (by unfold Scalar.expGas; split <;> omega) rfl ?_
  intro bound
  rw [step_exp s a.decoded,a.rel.stack,stack]
  simp only [List.map_cons,List.length_cons,List.length_map,Nat.succ_sub_succ_eq_sub,
    Nat.sub_zero, Words.exp_eq,Words.exp_charge]
  rw [Words.as_word (Scalar.exp _ _)]
  erw [if_neg (Nat.not_lt_of_ge bound)]
  rfl

end EvmBridge
