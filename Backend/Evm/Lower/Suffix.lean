import Backend.Evm.Lower.Progress

/-!
# Reusing a routine above an opaque caller stack

The callee's reference image ends in STOP at the return boundary. Every
continuing step and every clean revert must fetch the same instruction in
the linked image. Neither CODECOPY nor CODESIZE is local to the routine.
The stack bound covers every intermediate state, including the successor
of a monitored instruction.
-/

set_option autoImplicit false
namespace Sonatina.Typed.Lower

structure Suffix (cd : CallData) (sandbox code : List Opcode) (m : Machine) (xs : List Nat) : Prop where
  room : ∀ {t g}, Machine.Reaches cd sandbox m g t → t.stack.length + xs.length ≤ 1024
  fetch : ∀ {t g op}, Machine.Reaches cd sandbox m g t → nth? sandbox t.pc = some op →
    op ≠ .stop → nth? code t.pc = some op ∧ op ≠ .codesize ∧ op ≠ .codecopy
  target : ∀ {a k}, jumpTarget sandbox a = some k → jumpTarget code a = some k

namespace Suffix
open Machine

variable {cd : CallData} {sandbox code : List Opcode} {m n t : Machine} {xs : List Nat}
  {g : Nat} {P : Access → Prop}

private theorem after (s : Suffix cd sandbox code m xs) (h : m.step cd sandbox = some (.next n)) :
    Suffix cd sandbox code n xs where
  room run := s.room (.step h run)
  fetch run := s.fetch (.step h run)
  target := s.target

private theorem nthAppend {ys : List Nat} {i v : Nat} (h : nth? ys i = some v) (xs : List Nat) :
    nth? (ys ++ xs) i = some v ∧
    ∀ w, (ys ++ xs).set i w = ys.set i w ++ xs := by
  induction ys generalizing i with
  | nil => cases h
  | cons a ys ih =>
    cases i with
    | zero => exact ⟨h,fun _ => rfl⟩
    | succ i =>
      have ok := ih h
      exact ⟨ok.1,fun w => congrArg (List.cons a) (ok.2 w)⟩

private theorem logAppend {ys : List Nat} {i : Nat} (h : i ≤ ys.length) (xs : List Nat) :
    (ys ++ xs).take i = ys.take i ∧ (ys ++ xs).drop i = ys.drop i ++ xs := by
  induction i generalizing ys with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have ok := ih (ys := ys) (Nat.le_of_succ_le_succ h)
      exact ⟨congrArg (List.cons y) ok.1,ok.2⟩

private theorem plainAppend {op : PlainOp} {s t : List Nat} (xs : List Nat)
    (h : op.eval cd s = some t) : op.eval cd (s ++ xs) = some (t ++ xs) := by
  unfold PlainOp.eval at h ⊢
  cases e : op.table.action <;> rw [e] at h
  · cases h; rfl
  · cases s <;> cases h; rfl
  · cases s with
    | nil => cases h
    | cons _ t => cases t <;> cases h; rfl
  · cases s <;> cases h; rfl

private def pad (m : Machine) (xs : List Nat) : Machine := {m with stack := m.stack ++ xs}

private theorem hostAppend {op : HostOp} (xs : List Nat) (h : m.interact cd op = some n) :
    (pad m xs).interact cd op = some (pad n xs) ∧
    storageKey (.host op) (m.stack ++ xs) = storageKey (.host op) m.stack := by
  rcases m with ⟨pc,s,w⟩
  unfold interact at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals
    try split at h <;> try contradiction
  all_goals
    cases e : w.session <;> rw [e] at h <;> cases h
    refine ⟨?_,rfl⟩
    unfold pad interact
    dsimp only [List.cons_append]
    try rw [if_pos (by assumption)]
    rw [e]
    rfl

private theorem execAppend {op : Opcode} (s : Suffix cd sandbox code m xs)
    (size : op ≠ .codesize) (copy : op ≠ .codecopy) (h : m.exec cd sandbox op = some (.next n)) :
    (pad m xs).exec cd code op = some (.next (pad n xs)) ∧
    storageKey op (m.stack ++ xs) = storageKey op m.stack := by
  cases op with
  | codesize | codecopy => contradiction
  | stop => cases h
  | jump =>
    obtain ⟨a,t,k,stk,hit,eq⟩ := jump_eq_some h
    cases eq
    refine ⟨?_,rfl⟩
    rw [exec]
    dsimp only [pad]
    rw [stk,List.cons_append]
    dsimp only [jumpTo]
    rw [s.target hit]
    rfl
  | jumpi =>
    obtain ⟨a,b,t,stk,run⟩ := jumpi_eq_some h
    refine ⟨?_,rfl⟩
    rw [exec]
    dsimp only [pad]
    rw [stk,List.cons_append,List.cons_append]
    dsimp only
    rcases run with ⟨z,eq⟩ | ⟨nz,k,hit,eq⟩
    · cases eq
      rw [if_pos z]
      rfl
    · cases eq
      rw [if_neg nz]
      dsimp only [jumpTo]
      rw [s.target hit]
      rfl
  | host op =>
    rw [exec] at h ⊢
    cases e : interact cd m op <;> rw [e] at h <;> cases h
    have ok := hostAppend xs e
    rw [ok.1]
    exact ⟨rfl,ok.2⟩
  | plain op =>
    rw [exec] at h ⊢
    cases e : op.eval cd m.stack <;> rw [e] at h <;> cases h
    dsimp only [pad]
    rw [plainAppend xs e]
    exact ⟨rfl,rfl⟩
  | dup i =>
    rw [exec] at h ⊢
    cases e : nth? m.stack i.val <;> rw [e] at h <;> cases h
    dsimp only [pad]
    rw [(nthAppend e xs).1]
    exact ⟨rfl,rfl⟩
  | swap i =>
    rw [exec] at h ⊢
    rcases m with ⟨pc,st,w⟩
    cases st with
    | nil => cases h
    | cons a t =>
      dsimp only [exchange,pad,List.cons_append] at h ⊢
      cases e : nth? t i.val <;> rw [e] at h <;> cases h
      rw [(nthAppend e xs).1]
      dsimp only [Option.map,advance,pad,List.cons_append]
      rw [(nthAppend e xs).2]
      exact ⟨rfl,rfl⟩
  | log topics =>
    rcases m with ⟨pc,st,w⟩
    rw [exec] at h ⊢
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i a size t bound
    cases h
    have up := Nat.le_trans bound (Nat.le_add_right t.length xs.length)
    rw [← len] at up
    dsimp only [pad,List.cons_append]
    rw [if_pos up]
    have keep := logAppend bound xs
    rw [keep.1,keep.2]
    exact ⟨rfl,rfl⟩
  | exp | tload | tstore | mload | mstore | keccak256 | sload | sstore | ret | revert =>
    rcases m with ⟨pc,st,w⟩
    rw [exec] at h
    dsimp only at h
    split at h <;> cases h <;> exact ⟨rfl,rfl⟩
  | selfbalance | jumpdest | push0 | pushSymbol _ | push _ _ =>
    cases h
    exact ⟨rfl,rfl⟩

private theorem fits (s : Suffix cd sandbox code m xs) : (pad m xs).stack.length ≤ 1024 := by
  change (m.stack ++ xs).length ≤ 1024
  rw [len]
  exact s.room (.refl m)

private theorem next (s : Suffix cd sandbox code m xs) (h : m.step cd sandbox = some (.next n)) :
    (pad m xs).step cd code = some (.next (pad n xs)) ∧
    (pad m xs).access code = m.access sandbox := by
  obtain ⟨op,_,fetch,exec,ok⟩ := step_eq_some h
  obtain ⟨rfl,_⟩ := bounded_next ok
  obtain ⟨top,size,copy⟩ := s.fetch (.refl _) fetch (by intro e; cases e; cases exec)
  obtain ⟨eval,key⟩ := s.execAppend size copy exec
  have shifted : nth? code (pad m xs).pc = some op := top
  constructor
  · rw [step,if_pos s.fits,shifted,Option.bind_some,eval]
    exact if_pos (s.after h).fits
  · rw [access,access,shifted,fetch]
    exact key

/-- Preserve a complete confined prefix, including the caller's stack at
the local return point. -/
theorem reaches (s : Suffix cd sandbox code m xs)
    (path : Machine.ReachesIn cd sandbox P m g t) :
    ∃ g, Machine.ReachesIn cd code P {m with stack := m.stack ++ xs} g
      {t with stack := t.stack ++ xs} := by
  induction path with
  | refl => exact ⟨0,.refl _⟩
  | step h ok _ ih =>
    obtain ⟨run,eq⟩ := s.next h
    obtain ⟨_,last⟩ := ih (s.after h)
    exact ⟨_,.step run (fun _ ha => ok _ (eq.symm.trans ha)) last⟩

private theorem halt (s : Suffix cd sandbox code m xs) {data : Bytes}
    (h : m.step cd sandbox = some (.halt (.reverted data))) :
    (pad m xs).step cd code = some (.halt (.reverted data)) ∧
    (pad m xs).access code = none := by
  obtain ⟨op,st,fetch,exec,ok⟩ := step_eq_some h
  cases st with
  | next _ =>
    rw [bounded] at ok
    split at ok <;> cases ok
  | halt _ =>
    cases ok
    cases exec_reverted exec
    have shifted : nth? code (pad m xs).pc = some .revert :=
      (s.fetch (.refl _) fetch (fun h => nomatch h)).1
    constructor
    · rw [step,if_pos s.fits,shifted,Option.bind_some]
      rw [Machine.exec] at exec
      split at exec <;> cases exec
      rename_i a n t stk
      dsimp only [pad,Machine.exec]
      rw [stk]
      rfl
    · rw [access,shifted]
      rfl

/-- A revert has no stack result and returns the same payload at any depth. -/
theorem abort (s : Suffix cd sandbox code m xs) {data : Bytes}
    (path : Machine.EndsIn cd sandbox P m g (.reverted data)) :
    ∃ g, Machine.EndsIn cd code P {m with stack := m.stack ++ xs} g (.reverted data) := by
  generalize eq : Outcome.reverted data = out at path
  induction path with
  | halt h _ =>
    cases eq
    obtain ⟨run,eq⟩ := s.halt h
    exact ⟨_,.halt run (fun _ ha => nomatch eq.symm.trans ha)⟩
  | step h ok _ ih =>
    obtain ⟨run,acc⟩ := s.next h
    obtain ⟨_,last⟩ := ih (s.after h) eq
    exact ⟨_,.step run (fun _ ha => ok _ (acc.symm.trans ha)) last⟩

/-- The first forbidden operation is still executable and has the same
access kind and key, even when the routine is called above live locals. -/
theorem trap (s : Suffix cd sandbox code m xs) (path : AtForbidden cd sandbox P m) :
    AtForbidden cd code P {m with stack := m.stack ++ xs} := by
  obtain ⟨_,t,_,pre,h,access⟩ := path
  have fin : Suffix cd sandbox code t xs := {
    room := fun run => s.room (pre.toReaches.trans run)
    fetch := fun run => s.fetch (pre.toReaches.trans run)
    target := s.target }
  obtain ⟨_,lift⟩ := s.reaches pre
  obtain ⟨run,eq⟩ := fin.next h
  rw [← eq] at access
  exact ⟨_,_,_,lift,run,access⟩

end Suffix
end Sonatina.Typed.Lower
