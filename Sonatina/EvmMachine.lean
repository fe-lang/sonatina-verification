import Sonatina.EvmCode
import Sonatina.Word

/-!
# A machine for the opcodes of the backend

`Machine` is a configuration of a run of a program of opcodes: the number of the next opcode,
the stack of words, the words of the memory, and the storage of the contract. `Machine.step`
is one step of the run. The step has no result at a configuration with no rule: an opcode
number outside the program, a stack with too few words, a stack of more than 1024 words, a
jump to a position that is not a `JUMPDEST`, or a use of the memory outside the rules below.

- The memory is a list of words paired with an active-word count `activeWords` (`memory.length ≤
  activeWords`). `MLOAD` and `MSTORE` operate at word-aligned byte offsets (`32 * i`), zero-reading
  past the end of `memory`, zero-padding gaps on write, and updating `activeWords` to
  `maxNat activeWords (i + 1)`.
- `RETURN` ends the run with the word-aligned slice `[a / 32 .. a / 32 + b / 32)` of memory
  (zero-padded past `memory.length`). `STOP` ends the run with no words.
- `REVERT` ends the run with no data: its length is `0`.

`Machine.gasBound` is a bound of the gas of the next opcode. It is the gas of the opcode, with
the exception of `SLOAD` and `SSTORE`: their gas depends on the history of the accesses of the
transaction, and the bound is their largest gas.

`Machine.Reaches` and `Machine.Ends` are the runs of the machine, each with the sum of the
bounds of its steps. `Machine.run` is the run with a bound on the number of its steps.

References: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9 (the execution model) and Appendix G (the fee schedule).
The gas of `SLOAD` and `SSTORE`: Buterin and Swende, "EIP-2929: Gas cost increases for state
access opcodes", 2020.
-/

set_option autoImplicit false

namespace Sonatina

/-- The data of a call that a program reads: the value of the call, the number of the bytes of
its data, and for each position the word of the 32 bytes of the data from this position. -/
structure CallData where
  callvalue : Nat
  size : Nat
  word : Nat → Nat

/-- A configuration of a run. -/
structure Machine where
  pc : Nat
  stack : List Nat
  memory : List Nat
  activeWords : Nat
  storage : Nat → Nat

/-- The result of a step: the next configuration, the end of the run with returned words and
the storage, or the end of the run with a revert. -/
inductive Step where
  | next (m : Machine)
  | returned (data : List Nat) (storage : Nat → Nat)
  | reverted

/-- Maximum of two natural numbers. -/
def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

/-- The exchange of the first word of a stack with its word `n + 1`. -/
def exchange : List Nat → Nat → Option (List Nat)
  | [], _ => none
  | a :: t, n => (nth? t n).map fun v => v :: t.set n a

/-- Word `i` of memory `mem`, returning `0` beyond its end. -/
def memRead (mem : List Nat) (i : Nat) : Nat :=
  nthD mem i 0

/-- Write word `v` at slot `i` of memory `mem`, zero-padding any gap. -/
def memWrite (mem : List Nat) (i v : Nat) : List Nat :=
  if i < mem.length then mem.set i v
  else mem ++ List.replicate (i - mem.length) 0 ++ [v]

/-- Slice of `len` words starting at word offset `off`, zero-padded past `mem.length`. -/
def memSlice (mem : List Nat) (off : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => memRead mem off :: memSlice mem (off + 1) len

/-- The gas of a memory of `n` words. -/
def memoryGas (n : Nat) : Nat := 3 * n + n * n / 512

/-- A bound of the gas of an opcode at `words` active memory words and stack `st`. -/
def Opcode.gasBound (words : Nat) (st : List Nat) : Opcode → Nat
  | .stop => 0
  | .add => 3
  | .mul => 5
  | .sub => 3
  | .div => 5
  | .mod => 5
  | .lt => 3
  | .gt => 3
  | .eq => 3
  | .iszero => 3
  | .callvalue => 2
  | .calldataload => 3
  | .calldatasize => 2
  | .pop => 2
  | .mload =>
      match st with
      | a :: _ => 3 + (memoryGas (maxNat words (a / 32 + 1)) - memoryGas words)
      | [] => 0
  | .mstore =>
      match st with
      | a :: _ => 3 + (memoryGas (maxNat words (a / 32 + 1)) - memoryGas words)
      | [] => 0
  | .sload => 2100
  | .sstore => 22100
  | .jump => 8
  | .jumpi => 10
  | .jumpdest => 1
  | .push0 => 2
  | .push _ _ => 3
  | .dup _ => 3
  | .swap _ => 3
  | .ret =>
      match st with
      | a :: b :: _ =>
          if b = 0 then 0
          else memoryGas (maxNat words (a / 32 + b / 32)) - memoryGas words
      | [_] => 0
      | [] => 0
  | .revert => 0

namespace Machine

/-- The next configuration after an opcode with no jump: the next opcode and a new stack. -/
def advance (m : Machine) (stack : List Nat) : Step :=
  .next { m with pc := m.pc + 1, stack := stack }

/-- An opcode from one word to one word. -/
def unary (m : Machine) (f : Nat → Nat) : Option Step :=
  match m.stack with
  | a :: t => some (m.advance (f a :: t))
  | [] => none

/-- An opcode from two words to one word. The first word of the stack is the first argument. -/
def binary (m : Machine) (f : Nat → Nat → Nat) : Option Step :=
  match m.stack with
  | a :: b :: t => some (m.advance (f a b :: t))
  | [_] => none
  | [] => none

/-- A jump to the position `a`, with the stack `t` after it. -/
def jumpTo (m : Machine) (code : List Opcode) (a : Nat) (t : List Nat) : Option Step :=
  (jumpTarget code a).map fun k => .next { m with pc := k, stack := t }

/-- The step of an opcode. -/
def exec (cd : CallData) (code : List Opcode) (m : Machine) : Opcode → Option Step
  | .stop => some (.returned [] m.storage)
  | .add => m.binary fun a b => wrap256 (a + b)
  | .mul => m.binary fun a b => wrap256 (a * b)
  | .sub => m.binary fun a b => wrap256 (a + wordMod - b)
  | .div => m.binary fun a b => a / b
  | .mod => m.binary fun a b => if b = 0 then 0 else a % b
  | .lt => m.binary fun a b => if a < b then 1 else 0
  | .gt => m.binary fun a b => if b < a then 1 else 0
  | .eq => m.binary fun a b => if a = b then 1 else 0
  | .iszero => m.unary fun a => if a = 0 then 1 else 0
  | .callvalue => some (m.advance (wrap256 cd.callvalue :: m.stack))
  | .calldataload => m.unary fun a => wrap256 (cd.word a)
  | .calldatasize => some (m.advance (wrap256 cd.size :: m.stack))
  | .pop =>
      match m.stack with
      | _ :: t => some (m.advance t)
      | [] => none
  | .mload =>
      match m.stack with
      | a :: t =>
          if a % 32 = 0 then
            let i := a / 32
            some (.next { m with
              pc := m.pc + 1, stack := memRead m.memory i :: t,
              activeWords := maxNat m.activeWords (i + 1) })
          else none
      | [] => none
  | .mstore =>
      match m.stack with
      | a :: b :: t =>
          if a % 32 = 0 then
            let i := a / 32
            some (.next { m with
              pc := m.pc + 1, stack := t, memory := memWrite m.memory i b,
              activeWords := maxNat m.activeWords (i + 1) })
          else none
      | [_] => none
      | [] => none
  | .sload => m.unary m.storage
  | .sstore =>
      match m.stack with
      | k :: v :: t =>
          some (.next { m with
            pc := m.pc + 1, stack := t, storage := fun j => if j = k then v else m.storage j })
      | [_] => none
      | [] => none
  | .jump =>
      match m.stack with
      | a :: t => m.jumpTo code a t
      | [] => none
  | .jumpi =>
      match m.stack with
      | a :: b :: t => if b = 0 then some (m.advance t) else m.jumpTo code a t
      | [_] => none
      | [] => none
  | .jumpdest => some (m.advance m.stack)
  | .push0 => some (m.advance (0 :: m.stack))
  | .push w v => some (m.advance (v % 256 ^ (w.val + 1) :: m.stack))
  | .dup n => (nth? m.stack n.val).map fun v => m.advance (v :: m.stack)
  | .swap n => (exchange m.stack n.val).map m.advance
  | .ret =>
      match m.stack with
      | a :: b :: _ =>
          if a % 32 = 0 then
            if b % 32 = 0 then
              some (.returned (memSlice m.memory (a / 32) (b / 32)) m.storage)
            else none
          else none
      | [_] => none
      | [] => none
  | .revert =>
      match m.stack with
      | _ :: b :: _ => if b = 0 then some .reverted else none
      | [_] => none
      | [] => none

/-- A step is in the bound of the stack: the stack of a next configuration has at most 1024
words. -/
def bounded : Step → Option Step
  | .next m => if m.stack.length ≤ 1024 then some (.next m) else none
  | .returned data storage => some (.returned data storage)
  | .reverted => some .reverted

/-- One step of the run of a program. -/
def step (cd : CallData) (code : List Opcode) (m : Machine) : Option Step :=
  (nth? code m.pc).bind fun o => (m.exec cd code o).bind bounded

/-- A bound of the gas of the next opcode. -/
def gasBound (code : List Opcode) (m : Machine) : Nat :=
  match nth? code m.pc with
  | some o => o.gasBound m.activeWords m.stack
  | none => 0

/-- `Reaches cd code m g m'`: the program goes from `m` to `m'`, and `g` is the sum of the
bounds of the gas of the steps. -/
inductive Reaches (cd : CallData) (code : List Opcode) : Machine → Nat → Machine → Prop where
  | refl (m : Machine) : Reaches cd code m 0 m
  | step {m m' m'' : Machine} {g : Nat} :
      m.step cd code = some (.next m') → Reaches cd code m' g m'' →
      Reaches cd code m (m.gasBound code + g) m''

/-- `Ends cd code m g r`: the run of the program from `m` ends, and `g` is the sum of the
bounds of the gas of the steps. The end `some (data, storage)` has returned words and the
storage of the contract, and the end `none` is a revert. -/
inductive Ends (cd : CallData) (code : List Opcode) :
    Machine → Nat → Option (List Nat × (Nat → Nat)) → Prop where
  | returned {m : Machine} {data : List Nat} {storage : Nat → Nat} :
      m.step cd code = some (.returned data storage) →
      Ends cd code m (m.gasBound code) (some (data, storage))
  | reverted {m : Machine} :
      m.step cd code = some .reverted → Ends cd code m (m.gasBound code) none
  | step {m m' : Machine} {g : Nat} {r : Option (List Nat × (Nat → Nat))} :
      m.step cd code = some (.next m') → Ends cd code m' g r →
      Ends cd code m (m.gasBound code + g) r

theorem Reaches.trans {cd : CallData} {code : List Opcode} {m m' m'' : Machine} {g g' : Nat}
    (h : Reaches cd code m g m') (h' : Reaches cd code m' g' m'') :
    Reaches cd code m (g + g') m'' := by
  induction h with
  | refl m => rw [Nat.zero_add]; exact h'
  | step hs _ ih => rw [Nat.add_assoc]; exact .step hs (ih h')

theorem Reaches.ends {cd : CallData} {code : List Opcode} {m m' : Machine} {g g' : Nat}
    {r : Option (List Nat × (Nat → Nat))}
    (h : Reaches cd code m g m') (h' : Ends cd code m' g' r) : Ends cd code m (g + g') r := by
  induction h with
  | refl m => rw [Nat.zero_add]; exact h'
  | step hs _ ih => rw [Nat.add_assoc]; exact .step hs (ih h')

/-- The run of a program with at most `n` steps: the sum of the bounds of the gas, and the
end of the run. -/
def run (cd : CallData) (code : List Opcode) :
    Nat → Machine → Option (Nat × Option (List Nat × (Nat → Nat)))
  | 0, _ => none
  | n + 1, m =>
      match m.step cd code with
      | some (.next m') => (run cd code n m').map fun p => (m.gasBound code + p.1, p.2)
      | some (.returned data storage) => some (m.gasBound code, some (data, storage))
      | some .reverted => some (m.gasBound code, none)
      | none => none

theorem run_sound {cd : CallData} {code : List Opcode} :
    ∀ (n : Nat) (m : Machine) (g : Nat) (r : Option (List Nat × (Nat → Nat))),
      run cd code n m = some (g, r) → Ends cd code m g r
  | 0, _, _, _, h => by cases h
  | n + 1, m, g, r, h => by
      cases hs : m.step cd code with
      | none => simp only [run, hs] at h; cases h
      | some s =>
          cases s with
          | next m' =>
              cases hr : run cd code n m' with
              | none => simp only [run, hs, hr] at h; cases h
              | some p =>
                  simp only [run, hs, hr] at h
                  cases h
                  exact .step hs (run_sound n m' p.1 p.2 hr)
          | returned data storage => simp only [run, hs] at h; cases h; exact .returned hs
          | reverted => simp only [run, hs] at h; cases h; exact .reverted hs

/-! ## The cases of a step -/

theorem step_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.step cd code = some st) :
    ∃ o st', nth? code m.pc = some o ∧ m.exec cd code o = some st' ∧ bounded st' = some st := by
  unfold step at h
  cases ho : nth? code m.pc with
  | none => rw [ho] at h; cases h
  | some o =>
      rw [ho] at h
      change (m.exec cd code o).bind bounded = some st at h
      cases he : m.exec cd code o with
      | none => rw [he] at h; cases h
      | some st' => rw [he] at h; exact ⟨o, st', rfl, he, h⟩

theorem bounded_next {st : Step} {m' : Machine} (h : bounded st = some (.next m')) :
    st = .next m' ∧ m'.stack.length ≤ 1024 := by
  cases st with
  | next m'' =>
      by_cases hl : m''.stack.length ≤ 1024
      · rw [bounded, if_pos hl] at h; cases h; exact ⟨rfl, hl⟩
      · rw [bounded, if_neg hl] at h; cases h
  | returned d σ => cases h
  | reverted => cases h

theorem bounded_returned {st : Step} {d : List Nat} {σ : Nat → Nat}
    (h : bounded st = some (.returned d σ)) : st = .returned d σ := by
  cases st with
  | next m'' =>
      by_cases hl : m''.stack.length ≤ 1024
      · rw [bounded, if_pos hl] at h; cases h
      · rw [bounded, if_neg hl] at h; cases h
  | returned d σ => cases h; rfl
  | reverted => cases h

theorem bounded_reverted {st : Step} (h : bounded st = some .reverted) : st = .reverted := by
  cases st with
  | next m'' =>
      by_cases hl : m''.stack.length ≤ 1024
      · rw [bounded, if_pos hl] at h; cases h
      · rw [bounded, if_neg hl] at h; cases h
  | returned d σ => cases h
  | reverted => rfl

theorem binary_eq_some {m : Machine} {f : Nat → Nat → Nat} {st : Step}
    (h : m.binary f = some st) :
    ∃ a b t, m.stack = a :: b :: t ∧ st = m.advance (f a b :: t) := by
  unfold binary at h
  split at h
  · rename_i a b t hs; cases h; exact ⟨a, b, t, hs, rfl⟩
  · cases h
  · cases h

theorem unary_eq_some {m : Machine} {f : Nat → Nat} {st : Step} (h : m.unary f = some st) :
    ∃ a t, m.stack = a :: t ∧ st = m.advance (f a :: t) := by
  unfold unary at h
  split at h
  · rename_i a t hs; cases h; exact ⟨a, t, hs, rfl⟩
  · cases h

theorem pop_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .pop = some st) : ∃ a t, m.stack = a :: t ∧ st = m.advance t := by
  simp only [exec] at h
  split at h
  · rename_i a t hs; cases h; exact ⟨a, t, hs, rfl⟩
  · cases h

theorem mload_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .mload = some st) :
    ∃ a t, m.stack = a :: t ∧ a % 32 = 0 ∧
      st = .next { m with
        pc := m.pc + 1, stack := memRead m.memory (a / 32) :: t,
        activeWords := maxNat m.activeWords (a / 32 + 1) } := by
  simp only [exec] at h
  split at h
  · rename_i a t hs
    split at h
    · rename_i ha; cases h; exact ⟨a, t, hs, ha, rfl⟩
    · cases h
  · cases h

theorem mstore_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .mstore = some st) :
    ∃ a b t, m.stack = a :: b :: t ∧ a % 32 = 0 ∧
      st = .next { m with
        pc := m.pc + 1, stack := t, memory := memWrite m.memory (a / 32) b,
        activeWords := maxNat m.activeWords (a / 32 + 1) } := by
  simp only [exec] at h
  split at h
  · rename_i a b t hs
    split at h
    · rename_i ha; cases h; exact ⟨a, b, t, hs, ha, rfl⟩
    · cases h
  · cases h
  · cases h

theorem sstore_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .sstore = some st) :
    ∃ k v t, m.stack = k :: v :: t ∧
      st = .next { m with
        pc := m.pc + 1, stack := t, storage := fun j => if j = k then v else m.storage j } := by
  simp only [exec] at h
  split at h
  · rename_i k v t hs; cases h; exact ⟨k, v, t, hs, rfl⟩
  · cases h
  · cases h

theorem jumpTo_eq_some {code : List Opcode} {m : Machine} {a : Nat} {t : List Nat} {st : Step}
    (h : m.jumpTo code a t = some st) :
    ∃ k, jumpTarget code a = some k ∧ st = .next { m with pc := k, stack := t } := by
  unfold jumpTo at h
  cases hk : jumpTarget code a with
  | none => rw [hk] at h; cases h
  | some k => rw [hk] at h; cases h; exact ⟨k, rfl, rfl⟩

theorem jump_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .jump = some st) :
    ∃ a t k, m.stack = a :: t ∧ jumpTarget code a = some k ∧
      st = .next { m with pc := k, stack := t } := by
  simp only [exec] at h
  split at h
  · rename_i a t hs
    obtain ⟨k, hk, rfl⟩ := jumpTo_eq_some h
    exact ⟨a, t, k, hs, hk, rfl⟩
  · cases h

theorem jumpi_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .jumpi = some st) :
    ∃ a b t, m.stack = a :: b :: t ∧
      ((b = 0 ∧ st = m.advance t) ∨
        (b ≠ 0 ∧ ∃ k, jumpTarget code a = some k ∧ st = .next { m with pc := k, stack := t })) := by
  simp only [exec] at h
  split at h
  · rename_i a b t hs
    split at h
    · rename_i hb; cases h; exact ⟨a, b, t, hs, .inl ⟨hb, rfl⟩⟩
    · rename_i hb
      obtain ⟨k, hk, rfl⟩ := jumpTo_eq_some h
      exact ⟨a, b, t, hs, .inr ⟨hb, k, hk, rfl⟩⟩
  · cases h
  · cases h

theorem ret_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .ret = some st) :
    ∃ a b t, m.stack = a :: b :: t ∧ a % 32 = 0 ∧ b % 32 = 0 ∧
      st = .returned (memSlice m.memory (a / 32) (b / 32)) m.storage := by
  simp only [exec] at h
  split at h
  · rename_i a b t hs
    split at h
    · rename_i ha
      split at h
      · rename_i hb; cases h; exact ⟨a, b, t, hs, ha, hb, rfl⟩
      · cases h
    · cases h
  · cases h
  · cases h

theorem revert_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .revert = some st) :
    ∃ a b t, m.stack = a :: b :: t ∧ b = 0 ∧ st = .reverted := by
  simp only [exec] at h
  split at h
  · rename_i a b t hs
    split at h
    · rename_i hb; cases h; exact ⟨a, b, t, hs, hb, rfl⟩
    · cases h
  · cases h
  · cases h

theorem exec_returned {cd : CallData} {code : List Opcode} {m : Machine} {o : Opcode}
    {data : List Nat} {σ : Nat → Nat} (h : m.exec cd code o = some (.returned data σ)) :
    o = .stop ∨ o = .ret := by
  cases o with
  | stop => exact .inl rfl
  | ret => exact .inr rfl
  | add | mul | sub | div | mod | lt | gt | eq =>
      obtain ⟨_, _, _, _, h'⟩ := binary_eq_some h; cases h'
  | iszero | calldataload | sload => obtain ⟨_, _, _, h'⟩ := unary_eq_some h; cases h'
  | callvalue | calldatasize | jumpdest | push0 | push _ _ => cases h
  | pop => obtain ⟨_, _, _, h'⟩ := pop_eq_some h; cases h'
  | mload => obtain ⟨_, _, _, _, h'⟩ := mload_eq_some h; cases h'
  | mstore => obtain ⟨_, _, _, _, _, h'⟩ := mstore_eq_some h; cases h'
  | sstore => obtain ⟨_, _, _, _, h'⟩ := sstore_eq_some h; cases h'
  | jump => obtain ⟨_, _, _, _, _, h'⟩ := jump_eq_some h; cases h'
  | jumpi =>
      obtain ⟨_, _, _, _, h'⟩ := jumpi_eq_some h
      rcases h' with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
  | dup n =>
      simp only [exec] at h
      cases hv : nth? m.stack n.val <;> rw [hv] at h <;> cases h
  | swap n =>
      simp only [exec] at h
      cases hv : exchange m.stack n.val <;> rw [hv] at h <;> cases h
  | revert => obtain ⟨_, _, _, _, _, h'⟩ := revert_eq_some h; cases h'

theorem exec_reverted {cd : CallData} {code : List Opcode} {m : Machine} {o : Opcode}
    (h : m.exec cd code o = some .reverted) : o = .revert := by
  cases o with
  | revert => rfl
  | stop => cases h
  | ret => obtain ⟨_, _, _, _, _, _, h'⟩ := ret_eq_some h; cases h'
  | add | mul | sub | div | mod | lt | gt | eq =>
      obtain ⟨_, _, _, _, h'⟩ := binary_eq_some h; cases h'
  | iszero | calldataload | sload => obtain ⟨_, _, _, h'⟩ := unary_eq_some h; cases h'
  | callvalue | calldatasize | jumpdest | push0 | push _ _ => cases h
  | pop => obtain ⟨_, _, _, h'⟩ := pop_eq_some h; cases h'
  | mload => obtain ⟨_, _, _, _, h'⟩ := mload_eq_some h; cases h'
  | mstore => obtain ⟨_, _, _, _, _, h'⟩ := mstore_eq_some h; cases h'
  | sstore => obtain ⟨_, _, _, _, h'⟩ := sstore_eq_some h; cases h'
  | jump => obtain ⟨_, _, _, _, _, h'⟩ := jump_eq_some h; cases h'
  | jumpi =>
      obtain ⟨_, _, _, _, h'⟩ := jumpi_eq_some h
      rcases h' with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
  | dup n =>
      simp only [exec] at h
      cases hv : nth? m.stack n.val <;> rw [hv] at h <;> cases h
  | swap n =>
      simp only [exec] at h
      cases hv : exchange m.stack n.val <;> rw [hv] at h <;> cases h

end Machine

end Sonatina
