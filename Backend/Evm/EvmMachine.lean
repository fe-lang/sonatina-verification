import Backend.Evm.EvmCode
import Backend.Evm.Word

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
- Both storage operations address the low 256 bits of the key. A load returns the low
  256 bits of the stored word. A store normalizes only the value at the addressed slot.

`Machine.gasBound` is a bound of the gas of the next opcode. It is the gas of the opcode, with
the exception of `SLOAD` and `SSTORE`: their gas depends on the history of the accesses of the
transaction, and the bound is their largest gas.

`Machine.Reaches` and `Machine.Ends` are the runs of the machine, each with the sum of the
bounds of its steps. `Machine.run` is the run with a bound on the number of its steps.

The minimum fork for this subset is Shanghai because of `PUSH0`. See Wood,
*Ethereum Yellow Paper*, Shanghai edition `efc5f9a` (2025-02-04), §9 and Appendices
G–H, and Buterin and Swende, EIP-2929 (2020), for cold storage costs. The
refinement target is the Cancun semantics of EVMLean pinned in CITATIONS.md.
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
  else mem ++ (List.replicate (i - mem.length) 0 ++ [v])

/-- Take `len` words from a list, zero-padding past its end (tail-recursive). -/
def takePadAux : List Nat → Nat → List Nat → List Nat
  | _, 0, acc => acc.reverse
  | [], len + 1, acc => takePadAux [] len (0 :: acc)
  | x :: xs, len + 1, acc => takePadAux xs len (x :: acc)

/-- Slice of `len` words starting at word offset `off`, zero-padded past `mem.length`. -/
def memSlice (mem : List Nat) (off len : Nat) : List Nat :=
  takePadAux (mem.drop off) len []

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
      | a :: _ => 3 + (memoryGas (maxNat words ((a + 63) / 32)) - memoryGas words)
      | [] => 0
  | .mstore =>
      match st with
      | a :: _ :: _ => 3 + (memoryGas (maxNat words ((a + 63) / 32)) - memoryGas words)
      | [_] => 0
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
          else memoryGas (maxNat words ((a + b + 31) / 32)) - memoryGas words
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

/-- Update the addressed word and keep every other entry of the backing map verbatim. -/
def store (st : Nat → Nat) (k v : Nat) : Nat → Nat :=
  let key := wrap256 k
  let value := wrap256 v
  fun j => if j = key then value else st j

theorem store_same (st : Nat → Nat) (k v : Nat) :
    store st k v (wrap256 k) = wrap256 v :=
  if_pos rfl

theorem store_other (st : Nat → Nat) {k j : Nat} (ne : j ≠ wrap256 k) (v : Nat) :
    store st k v j = st j :=
  if_neg ne

/-- The step of an opcode. -/
def exec (cd : CallData) (code : List Opcode) (m : Machine) : Opcode → Option Step
  | .stop => some (.returned [] m.storage)
  | .add => m.binary fun a b => wrap256 (a + b)
  | .mul => m.binary fun a b => wrap256 (a * b)
  | .sub => m.binary fun a b => wrap256 (wordMod + wrap256 a - wrap256 b)
  | .div => m.binary fun a b => wrap256 a / wrap256 b
  | .mod => m.binary fun a b => if wrap256 b = 0 then 0 else wrap256 a % wrap256 b
  | .lt => m.binary fun a b => if wrap256 a < wrap256 b then 1 else 0
  | .gt => m.binary fun a b => if wrap256 b < wrap256 a then 1 else 0
  | .eq => m.binary fun a b => if wrap256 a = wrap256 b then 1 else 0
  | .iszero => m.unary fun a => if wrap256 a = 0 then 1 else 0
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
  | .sload => m.unary fun k => wrap256 (m.storage (wrap256 k))
  | .sstore =>
      match m.stack with
      | k :: v :: t =>
          some (.next { m with
            pc := m.pc + 1, stack := t, storage := store m.storage k v })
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
          if b = 0 then some (.returned [] m.storage)
          else if a % 32 = 0 then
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

/-- Check the entry stack before dispatch, including instructions that halt
or reduce the stack height. `bounded` checks the successor. -/
def step (cd : CallData) (code : List Opcode) (m : Machine) : Option Step :=
  if m.stack.length ≤ 1024 then
    (nth? code m.pc).bind fun o => (m.exec cd code o).bind bounded
  else none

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

theorem run_oversized_entry {cd : CallData} {code : List Opcode} {m : Machine}
    (fuel : Nat) (over : 1024 < m.stack.length) : run cd code fuel m = none := by
  cases fuel with
  | zero => rfl
  | succ n => rw [run, step, if_neg (Nat.not_le_of_lt over)]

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

/-! ## Intermediate storage accesses -/

set_option backward.match.sparseCases false in
/-- Only SLOAD and SSTORE use the head word as a storage address. -/
def storageKey (o : Opcode) (s : List Nat) : Option Nat :=
  match o with
  | .sload | .sstore => s.head?.map wrap256
  | _ => none

/-- The normalized storage address at the current instruction and stack. -/
def access (code : List Opcode) (m : Machine) : Option Nat :=
  (nth? code m.pc).bind fun o => storageKey o m.stack

/-- Termination within the step budget with every storage access allowed.
On straight-line code this reduces to one conjunct per load or store.
In particular a discarded read or restored write still requires permission. -/
def Confined (cd : CallData) (code : List Opcode) (allowed : Nat → Prop) :
    Nat → Machine → Prop
  | 0, _ => False
  | fuel + 1, m =>
    let tail := match m.step cd code with
      | some (.next n) => Confined cd code allowed fuel n
      | some (.returned _ _) | some .reverted => True
      | none => False
    match m.access code with
    | some k => allowed k ∧ tail
    | none => tail

/-- Every actual prefix, even one ending before a temporary change is
undone, has permission for the next accessed address. -/
theorem Confined.atReach {cd : CallData} {code : List Opcode} {allowed : Nat → Prop}
    {fuel g k : Nat} {m n : Machine} (safe : Confined cd code allowed fuel m)
    (path : Reaches cd code m g n) (next : n.access code = some k) : allowed k := by
  induction path generalizing fuel with
  | refl m =>
    cases fuel with
    | zero => exact False.elim safe
    | succ fuel =>
      rw [Confined, next] at safe
      exact safe.1
  | @step a b _ _ hs _ ih =>
    cases fuel with
    | zero => exact False.elim safe
    | succ fuel =>
      rw [Confined, hs] at safe
      apply ih (fuel := fuel) _ next
      cases ha : a.access code with
      | none => rw [ha] at safe; exact safe
      | some _ => rw [ha] at safe; exact safe.2

section ConfinedExecution

set_option genInjectivity false

/-- A prefix checks permission on the stack before each executed instruction.
The instruction at the endpoint belongs to the continuation. -/
inductive ReachesIn (cd : CallData) (code : List Opcode) (allowed : Nat → Prop) :
    Machine → Nat → Machine → Prop where
  | refl (m : Machine) : ReachesIn cd code allowed m 0 m
  | step {m m' m'' : Machine} {g : Nat} :
      m.step cd code = some (.next m') →
      (∀ k, m.access code = some k → allowed k) →
      ReachesIn cd code allowed m' g m'' →
      ReachesIn cd code allowed m (m.gasBound code + g) m''

/-- A terminating run checks all instructions, including the terminal step. -/
inductive EndsIn (cd : CallData) (code : List Opcode) (allowed : Nat → Prop) :
    Machine → Nat → Option (List Nat × (Nat → Nat)) → Prop where
  | returned {m : Machine} {data : List Nat} {storage : Nat → Nat} :
      m.step cd code = some (.returned data storage) →
      (∀ k, m.access code = some k → allowed k) →
      EndsIn cd code allowed m (m.gasBound code) (some (data, storage))
  | reverted {m : Machine} :
      m.step cd code = some .reverted →
      (∀ k, m.access code = some k → allowed k) →
      EndsIn cd code allowed m (m.gasBound code) none
  | step {m m' : Machine} {g : Nat} {r : Option (List Nat × (Nat → Nat))} :
      m.step cd code = some (.next m') →
      (∀ k, m.access code = some k → allowed k) →
      EndsIn cd code allowed m' g r →
      EndsIn cd code allowed m (m.gasBound code + g) r

variable {cd : CallData} {code : List Opcode} {allowed larger : Nat → Prop}
  {m n p : Machine} {g g' k : Nat} {r : Option (List Nat × (Nat → Nat))}

theorem ReachesIn.toReaches (h : ReachesIn cd code allowed m g n) : Reaches cd code m g n := by
  induction h with
  | refl => exact .refl _
  | step hs _ _ ih => exact .step hs ih

theorem EndsIn.toEnds (h : EndsIn cd code allowed m g r) : Ends cd code m g r := by
  induction h with
  | returned hs _ => exact .returned hs
  | reverted hs _ => exact .reverted hs
  | step hs _ _ ih => exact .step hs ih

theorem ReachesIn.trans (h : ReachesIn cd code allowed m g n)
    (tail : ReachesIn cd code allowed n g' p) : ReachesIn cd code allowed m (g + g') p := by
  induction h with
  | refl => rw [Nat.zero_add]; exact tail
  | step hs ok _ ih => rw [Nat.add_assoc]; exact .step hs ok (ih tail)

theorem ReachesIn.ends (h : ReachesIn cd code allowed m g n)
    (tail : EndsIn cd code allowed n g' r) : EndsIn cd code allowed m (g + g') r := by
  induction h with
  | refl => rw [Nat.zero_add]; exact tail
  | step hs ok _ ih => rw [Nat.add_assoc]; exact .step hs ok (ih tail)

theorem ReachesIn.mono (h : ReachesIn cd code allowed m g n)
    (incl : ∀ j, allowed j → larger j) : ReachesIn cd code larger m g n := by
  induction h with
  | refl => exact .refl _
  | step hs ok _ ih => exact .step hs (fun j hj => incl j (ok j hj)) ih

theorem EndsIn.mono (h : EndsIn cd code allowed m g r)
    (incl : ∀ j, allowed j → larger j) : EndsIn cd code larger m g r := by
  induction h with
  | returned hs ok => exact .returned hs (fun j hj => incl j (ok j hj))
  | reverted hs ok => exact .reverted hs (fun j hj => incl j (ok j hj))
  | step hs ok _ ih => exact .step hs (fun j hj => incl j (ok j hj)) ih

/-- Determinism identifies the next instruction after any ordinary prefix,
including prefixes that revisit the same program counter. -/
theorem EndsIn.atReach (h : EndsIn cd code allowed m g r) (path : Reaches cd code m g' n)
    (next : n.access code = some k) : allowed k := by
  induction path generalizing g with
  | refl =>
    cases h with
    | returned _ ok | reverted _ ok | step _ ok _ => exact ok k next
  | step hs _ ih =>
    cases h with
    | returned he _ | reverted he _ => rw [hs] at he; cases he
    | step he _ tail =>
      rw [hs] at he
      cases he
      exact ih tail next

/-- Extract a sufficient step budget from the run, independently of bytecode size. -/
theorem EndsIn.toConfined (h : EndsIn cd code allowed m g r) :
    ∃ fuel, Confined cd code allowed fuel m := by
  induction h with
  | @returned m _ _ hs ok | @reverted m hs ok =>
    refine ⟨1, ?_⟩
    rw [Confined, hs]
    cases e : m.access code with
    | none => exact True.intro
    | some k => exact ⟨ok k e, True.intro⟩
  | @step m _ _ _ hs ok _ ih =>
    obtain ⟨fuel, safe⟩ := ih
    refine ⟨fuel + 1, ?_⟩
    rw [Confined, hs]
    cases e : m.access code with
    | none => exact safe
    | some k => exact ⟨ok k e, safe⟩

end ConfinedExecution

/-! ## The cases of a step -/

theorem step_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.step cd code = some st) :
    ∃ o st', nth? code m.pc = some o ∧ m.exec cd code o = some st' ∧ bounded st' = some st := by
  unfold step at h
  split at h
  case isFalse => cases h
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
  rw [exec] at h
  cases hs : m.stack with
  | nil => rw [hs] at h; cases h
  | cons a t =>
    rw [hs] at h
    dsimp only at h
    by_cases ha : a % 32 = 0
    · rw [if_pos ha] at h; cases h; exact ⟨a, t, rfl, ha, rfl⟩
    · rw [if_neg ha] at h; cases h

theorem mstore_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .mstore = some st) :
    ∃ a b t, m.stack = a :: b :: t ∧ a % 32 = 0 ∧
      st = .next { m with
        pc := m.pc + 1, stack := t, memory := memWrite m.memory (a / 32) b,
        activeWords := maxNat m.activeWords (a / 32 + 1) } := by
  rw [exec] at h
  cases hs : m.stack with
  | nil => rw [hs] at h; cases h
  | cons a rest =>
    cases rest with
    | nil => rw [hs] at h; cases h
    | cons b t =>
      rw [hs] at h
      dsimp only at h
      by_cases ha : a % 32 = 0
      · rw [if_pos ha] at h; cases h; exact ⟨a, b, t, rfl, ha, rfl⟩
      · rw [if_neg ha] at h; cases h

theorem sstore_eq_some {cd : CallData} {code : List Opcode} {m : Machine} {st : Step}
    (h : m.exec cd code .sstore = some st) :
    ∃ k v t, m.stack = k :: v :: t ∧
      st = .next { m with
        pc := m.pc + 1, stack := t, storage := store m.storage k v } := by
  rw [exec] at h
  cases hs : m.stack with
  | nil => rw [hs] at h; cases h
  | cons k rest =>
    cases rest with
    | nil => rw [hs] at h; cases h
    | cons v t => rw [hs] at h; cases h; exact ⟨k, v, t, rfl, rfl⟩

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
    ∃ a b t, m.stack = a :: b :: t ∧
      ((b = 0 ∧ st = .returned [] m.storage) ∨
       (b ≠ 0 ∧ a % 32 = 0 ∧ b % 32 = 0 ∧
         st = .returned (memSlice m.memory (a / 32) (b / 32)) m.storage)) := by
  simp only [exec] at h
  split at h
  · rename_i a b t hs
    split at h
    · rename_i hb0; cases h; exact ⟨a, b, t, hs, .inl ⟨hb0, rfl⟩⟩
    · rename_i hb0
      split at h
      · rename_i ha
        split at h
        · rename_i hb; cases h; exact ⟨a, b, t, hs, .inr ⟨hb0, ha, hb, rfl⟩⟩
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
  | ret =>
      obtain ⟨_, _, _, _, h'⟩ := ret_eq_some h
      rcases h' with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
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

/-! ## Well-formedness and run completeness/determinism -/

/-- Stack and memory stay within their representation bounds even when the
backing map contains arbitrary naturals. SLOAD normalizes every read. -/
structure Ranged (m : Machine) : Prop where
  stack_len : m.stack.length ≤ 1024
  mem_len : m.memory.length ≤ m.activeWords
  stack_lt : ∀ x ∈ m.stack, x < wordMod
  mem_lt : ∀ x ∈ m.memory, x < wordMod

/-- Full well-formedness also bounds the backing map at every slot. -/
structure WellFormed (m : Machine) : Prop where
  stack_len : m.stack.length ≤ 1024
  mem_len : m.memory.length ≤ m.activeWords
  stack_lt : ∀ x ∈ m.stack, x < wordMod
  mem_lt : ∀ x ∈ m.memory, x < wordMod
  storage_lt : ∀ k, m.storage k < wordMod

theorem WellFormed.toRanged {m : Machine} (h : m.WellFormed) : m.Ranged :=
  ⟨h.stack_len, h.mem_len, h.stack_lt, h.mem_lt⟩

private theorem one_lt_wordMod : 1 < wordMod := by decide +kernel

private theorem zero_lt_wordMod : 0 < wordMod :=
  Nat.lt_trans (Nat.zero_lt_succ 0) one_lt_wordMod

private theorem wrap256_lt (n : Nat) : wrap256 n < wordMod :=
  Nat.mod_lt n zero_lt_wordMod

private theorem pow_256_le_wordMod : ∀ w : Fin 32, 256 ^ (w.val + 1) ≤ wordMod := by
  decide +kernel

private theorem div_le (x d : Nat) : x / d ≤ x := by
  change Nat.div x d ≤ x
  unfold Nat.div
  split
  · rename_i hd
    have bound (fuel n : Nat) (h : n < fuel) : Nat.div.go d hd fuel n h ≤ n := by
      induction fuel generalizing n with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ fuel ih =>
        rw [Nat.div.go]
        split
        · rename_i le
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih _ _) (Nat.div_rec_lemma ⟨hd, le⟩))
        · exact Nat.zero_le _
    exact bound _ _ _
  · exact Nat.zero_le _

private theorem nth?_mem : ∀ {xs : List Nat} {n v : Nat}, nth? xs n = some v → v ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, _, h => by cases h; exact .head _
  | _ :: xs, n + 1, v, h => .tail _ (nth?_mem h)

private theorem mem_set_or : ∀ (xs : List Nat) (i v x : Nat), x ∈ xs.set i v → x = v ∨ x ∈ xs
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h => by cases h with | head => exact .inl rfl | tail _ hm => exact .inr (.tail _ hm)
  | _ :: ys, n + 1, v, x, h => by
      cases h with
      | head => exact .inr (.head _)
      | tail _ hm => rcases mem_set_or ys n v x hm with rfl | hy <;> first | exact .inl rfl | exact .inr (.tail _ hy)

private theorem length_set : ∀ (xs : List Nat) (i v : Nat), (xs.set i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: ys, n + 1, v => congrArg Nat.succ (length_set ys n v)

private theorem exchange_lt {xs : List Nat} {n : Nat} {st : List Nat}
    (h : exchange xs n = some st) (hx : ∀ x ∈ xs, x < wordMod) :
    ∀ x ∈ st, x < wordMod := by
  cases xs with
  | nil => cases h
  | cons a t =>
      change (nth? t n).map (fun v => v :: t.set n a) = some st at h
      cases hv : nth? t n with
      | none => rw [hv] at h; cases h
      | some v =>
          rw [hv] at h; cases h
          intro x hm
          cases hm with
          | head => exact hx v (.tail _ (nth?_mem hv))
          | tail _ hm' =>
              rcases mem_set_or t n a x hm' with rfl | ht
              · exact hx x (.head _)
              · exact hx x (.tail _ ht)

private theorem memRead_lt {mem : List Nat} {i : Nat}
    (hm : ∀ x ∈ mem, x < wordMod) : memRead mem i < wordMod := by
  unfold memRead nthD
  cases hn : nth? mem i with
  | none => exact zero_lt_wordMod
  | some x => exact hm x (nth?_mem hn)

private theorem le_maxNat (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  split
  · assumption
  · exact Nat.le_refl _

private theorem memWrite_len {mem : List Nat} {aw i v : Nat} (hlen : mem.length ≤ aw) :
    (memWrite mem i v).length ≤ maxNat aw (i + 1) := by
  have appendLen (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]
  have repLen (n : Nat) : (List.replicate n 0).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.length_cons, ih]
  have sub (n k : Nat) : n + k - n = k := by
    induction n with
    | zero => rw [Nat.zero_add, Nat.sub_zero]
    | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]
  unfold memWrite
  split
  · rw [length_set]
    exact Nat.le_trans hlen (le_maxNat _ _)
  · rename_i h
    obtain ⟨k, rfl⟩ := Nat.le.dest (Nat.le_of_not_lt h)
    rw [appendLen, appendLen, repLen, sub, ← Nat.add_assoc]
    unfold maxNat
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_not_le (by assumption))

private abbrev Words (xs : List Nat) : Prop := ∀ x ∈ xs, x < wordMod

private theorem consWords {x : Nat} {xs : List Nat} (hx : x < wordMod) (ht : Words xs) :
    Words (x :: xs) := by
  intro y h
  cases h with
  | head => exact hx
  | tail _ h => exact ht y h

private theorem memWrite_lt {mem : List Nat} {i v : Nat}
    (hm : Words mem) (hv : v < wordMod) : Words (memWrite mem i v) := by
  have appendWords {xs ys : List Nat} (hx : Words xs) (hy : Words ys) : Words (xs ++ ys) := by
    induction xs with
    | nil => exact hy
    | cons x xs ih =>
      exact consWords (hx _ (.head _)) (ih fun y h => hx _ (.tail _ h))
  have padding (n : Nat) : Words (List.replicate n 0) := by
    induction n with
    | zero => exact fun _ h => nomatch h
    | succ n ih => rw [List.replicate_succ]; exact consWords zero_lt_wordMod ih
  unfold memWrite
  split
  · intro x hx
    rcases mem_set_or mem i v x hx with rfl | hmem
    · exact hv
    · exact hm x hmem
  · exact appendWords hm (appendWords (padding _) (consWords hv fun _ h => nomatch h))

/-- Execution preserves word bounds unconditionally in memory and on the stack,
and pointwise on previously bounded storage slots. `bounded` checks stack height. -/
private abbrev WfRest (m m' : Machine) : Prop :=
  m'.memory.length ≤ m'.activeWords ∧ Words m'.stack ∧ Words m'.memory ∧
    (∀ k, m.storage k < wordMod → m'.storage k < wordMod)

private theorem unary_wf {m m' : Machine} {f : Nat → Nat} (hwf : m.Ranged)
    (hx : m.unary f = some (.next m')) (hf : ∀ a, a < wordMod → f a < wordMod) : WfRest m m' := by
  obtain ⟨a, t, hs, hne⟩ := unary_eq_some hx; cases hne
  exact ⟨hwf.mem_len, consWords (hf a (hwf.stack_lt a (hs ▸ .head _)))
    (fun x ht => hwf.stack_lt x (hs ▸ .tail _ ht)), hwf.mem_lt, fun _ h => h⟩

private theorem binary_wf {m m' : Machine} {f : Nat → Nat → Nat} (hwf : m.Ranged)
    (hx : m.binary f = some (.next m')) (hf : ∀ a b, a < wordMod → b < wordMod → f a b < wordMod) :
    WfRest m m' := by
  obtain ⟨a, b, t, hs, hne⟩ := binary_eq_some hx; cases hne
  have lt := hf a b (hwf.stack_lt a (hs ▸ .head _)) (hwf.stack_lt b (hs ▸ .tail _ (.head _)))
  exact ⟨hwf.mem_len, consWords lt (fun x ht => hwf.stack_lt x (hs ▸ .tail _ (.tail _ ht))),
    hwf.mem_lt, fun _ h => h⟩

private theorem exec_wf {cd : CallData} {code : List Opcode} {m m' : Machine} {o : Opcode}
    (hwf : m.Ranged) (hx : m.exec cd code o = some (.next m')) : WfRest m m' := by
  cases o with
  | stop => cases hx
  | ret =>
      obtain ⟨_, _, _, _, h'⟩ := ret_eq_some hx
      rcases h' with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
  | revert => obtain ⟨_, _, _, _, _, h'⟩ := revert_eq_some hx; cases h'
  | add | mul | sub => exact binary_wf hwf hx fun _ _ _ _ => wrap256_lt _
  | div => exact binary_wf hwf hx fun _ _ _ _ =>
      Nat.lt_of_le_of_lt (div_le _ _) (wrap256_lt _)
  | mod =>
      exact binary_wf hwf hx fun _ _ _ _ => by
        split
        · exact zero_lt_wordMod
        · rename_i ne
          exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero ne)) (wrap256_lt _)
  | lt | gt | eq =>
      exact binary_wf hwf hx fun _ _ _ _ => by
        split <;> first | exact one_lt_wordMod | exact zero_lt_wordMod
  | iszero =>
      exact unary_wf hwf hx fun _ _ => by
        split <;> first | exact one_lt_wordMod | exact zero_lt_wordMod
  | callvalue | calldatasize =>
      cases hx
      exact ⟨hwf.mem_len, consWords (wrap256_lt _) hwf.stack_lt, hwf.mem_lt, fun _ h => h⟩
  | calldataload => exact unary_wf hwf hx fun _ _ => wrap256_lt _
  | pop =>
      obtain ⟨_, _, hs, hne⟩ := pop_eq_some hx; cases hne
      exact ⟨hwf.mem_len, fun x ht => hwf.stack_lt x (hs ▸ .tail _ ht), hwf.mem_lt, fun _ h => h⟩
  | mload =>
      obtain ⟨a, t, hs, _, hne⟩ := mload_eq_some hx; cases hne
      have hle : m.memory.length ≤ maxNat m.activeWords (a / 32 + 1) :=
        Nat.le_trans hwf.mem_len (le_maxNat _ _)
      exact ⟨hle, consWords (memRead_lt hwf.mem_lt) (fun x ht => hwf.stack_lt x (hs ▸ .tail _ ht)),
        hwf.mem_lt, fun _ h => h⟩
  | mstore =>
      obtain ⟨_, b, _, hs, _, hne⟩ := mstore_eq_some hx; cases hne
      have hb : b < wordMod := hwf.stack_lt b (hs ▸ .tail _ (.head _))
      exact ⟨memWrite_len hwf.mem_len, fun x ht => hwf.stack_lt x (hs ▸ .tail _ (.tail _ ht)),
        memWrite_lt hwf.mem_lt hb, fun _ h => h⟩
  | sload => exact unary_wf hwf hx fun _ _ => wrap256_lt _
  | sstore =>
      obtain ⟨k, v, _, hs, hne⟩ := sstore_eq_some hx; cases hne
      refine ⟨hwf.mem_len, fun x ht => hwf.stack_lt x (hs ▸ .tail _ (.tail _ ht)), hwf.mem_lt, ?_⟩
      intro j hjlt
      change store m.storage k v j < wordMod
      by_cases hj : j = wrap256 k
      · rw [hj, store_same]; exact wrap256_lt _
      · rw [store_other _ hj]; exact hjlt
  | jump =>
      obtain ⟨_, _, _, hs, _, hne⟩ := jump_eq_some hx; cases hne
      exact ⟨hwf.mem_len, fun x ht => hwf.stack_lt x (hs ▸ .tail _ ht), hwf.mem_lt, fun _ h => h⟩
  | jumpi =>
      obtain ⟨_, _, _, hs, hne⟩ := jumpi_eq_some hx
      rcases hne with ⟨_, hnext⟩ | ⟨_, _, _, hnext⟩ <;> cases hnext <;>
        exact ⟨hwf.mem_len, fun x ht => hwf.stack_lt x (hs ▸ .tail _ (.tail _ ht)),
          hwf.mem_lt, fun _ h => h⟩
  | jumpdest => cases hx; exact ⟨hwf.mem_len, hwf.stack_lt, hwf.mem_lt, fun _ h => h⟩
  | push0 =>
      cases hx
      exact ⟨hwf.mem_len, consWords zero_lt_wordMod hwf.stack_lt, hwf.mem_lt, fun _ h => h⟩
  | push w v =>
      cases hx
      have hpv : v % 256 ^ (w.val + 1) < wordMod :=
        Nat.lt_of_lt_of_le (Nat.mod_lt v (Nat.pow_pos (by decide : 0 < 256))) (pow_256_le_wordMod w)
      exact ⟨hwf.mem_len, consWords hpv hwf.stack_lt, hwf.mem_lt, fun _ h => h⟩
  | dup n =>
      simp only [exec] at hx
      cases hv : nth? m.stack n.val with
      | none => rw [hv] at hx; cases hx
      | some v =>
          rw [hv] at hx; cases hx
          exact ⟨hwf.mem_len, consWords (hwf.stack_lt v (nth?_mem hv)) hwf.stack_lt,
            hwf.mem_lt, fun _ h => h⟩
  | swap n =>
      simp only [exec] at hx
      cases hs : exchange m.stack n.val with
      | none => rw [hs] at hx; cases hx
      | some st =>
          rw [hs] at hx; cases hx
          exact ⟨hwf.mem_len, exchange_lt hs hwf.stack_lt, hwf.mem_lt, fun _ h => h⟩

private theorem step_range {cd : CallData} {code : List Opcode} {m m' : Machine}
    (hwf : m.Ranged) (hs : m.step cd code = some (.next m')) :
    m'.Ranged ∧ ∀ k, m.storage k < wordMod → m'.storage k < wordMod := by
  obtain ⟨_, _, _, hx, hb⟩ := step_eq_some hs
  obtain ⟨rfl, hlen⟩ := bounded_next hb
  obtain ⟨hmem, hstk, hmlt, hstlt⟩ := exec_wf hwf hx
  exact ⟨⟨hlen, hmem, hstk, hmlt⟩, hstlt⟩

theorem Ranged.step {cd : CallData} {code : List Opcode} {m m' : Machine}
    (hwf : m.Ranged) (hs : m.step cd code = some (.next m')) : m'.Ranged :=
  (step_range hwf hs).1

theorem Ranged.reaches {cd : CallData} {code : List Opcode} {m m' : Machine} {g : Nat}
    (hwf : m.Ranged) (hr : Reaches cd code m g m') : m'.Ranged := by
  induction hr with
  | refl _ => exact hwf
  | step hs _ ih => exact ih (hwf.step hs)

/-- `Machine.WellFormed` is preserved across every `Machine.step`. -/
theorem WellFormed.step {cd : CallData} {code : List Opcode} {m m' : Machine}
    (hwf : m.WellFormed) (hs : m.step cd code = some (.next m')) : m'.WellFormed :=
  let ⟨r, store⟩ := step_range hwf.toRanged hs
  ⟨r.stack_len, r.mem_len, r.stack_lt, r.mem_lt, fun k => store k (hwf.storage_lt k)⟩

/-- `Machine.WellFormed` is preserved along `Machine.Reaches`. -/
theorem WellFormed.reaches {cd : CallData} {code : List Opcode} {m m' : Machine} {g : Nat}
    (hwf : m.WellFormed) (hr : Reaches cd code m g m') : m'.WellFormed := by
  induction hr with
  | refl _ => exact hwf
  | step hs _ ih => exact ih (hwf.step hs)

private theorem slice_words {mem : List Nat} (hm : Words mem) (off len : Nat) :
    Words (memSlice mem off len) := by
  have dropWords (n : Nat) {xs : List Nat} (h : Words xs) : Words (xs.drop n) := by
    induction n generalizing xs with
    | zero => exact h
    | succ n ih =>
      cases xs with
      | nil => exact fun _ h => nomatch h
      | cons x xs => exact ih (xs := xs) (fun _ hx => h _ (.tail _ hx))
  have revWords {xs ys : List Nat} (hx : Words xs) (hy : Words ys) :
      Words (xs.reverseAux ys) := by
    induction xs generalizing ys with
    | nil => exact hy
    | cons x xs ih =>
      exact ih (fun _ h => hx _ (.tail _ h)) (consWords (hx _ (.head _)) hy)
  have pad {xs ys : List Nat} (hx : Words xs) (hy : Words ys) : Words (takePadAux xs len ys) := by
    induction len generalizing xs ys with
    | zero => exact revWords hy (fun _ h => nomatch h)
    | succ len ih =>
      cases xs with
      | nil => exact ih hx (consWords zero_lt_wordMod hy)
      | cons x xs =>
        exact ih (xs := xs) (fun _ h => hx _ (.tail _ h)) (consWords (hx _ (.head _)) hy)
  exact pad (dropWords off hm) (fun _ h => nomatch h)

/-- STOP returns no words. Every RETURN takes its data from memory,
including the zero padding beyond the allocated region. -/
theorem Ranged.ends {cd : CallData} {code : List Opcode} {m : Machine} {g : Nat}
    {data : List Nat} {st : Nat → Nat} (wf : m.Ranged)
    (run : Ends cd code m g (some (data, st))) : ∀ x ∈ data, x < wordMod := by
  generalize hr : some (data, st) = r at run
  induction run with
  | reverted _ => cases hr
  | step hs _ ih => exact ih (wf.step hs) hr
  | returned hs =>
    cases hr
    obtain ⟨o, _, _, hx, hb⟩ := step_eq_some hs
    cases bounded_returned hb
    rcases exec_returned hx with rfl | rfl
    · cases hx; exact fun _ h => nomatch h
    · obtain ⟨_, _, _, _, h⟩ := ret_eq_some hx
      rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h
      · exact fun _ h => nomatch h
      · exact slice_words wf.mem_lt _ _

/-- The compiler's empty entry state satisfies the bounds for any storage. -/
theorem Ranged.entry (st : Nat → Nat) : Ranged ⟨0, [], [], 0, st⟩ :=
  ⟨Nat.zero_le _, Nat.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Every word returned from the empty entry state fits in 256 bits,
independently of the original contents of storage. -/
theorem entry_words {cd : CallData} {code : List Opcode} {st st' : Nat → Nat} {g : Nat}
    {data : List Nat} (run : Ends cd code ⟨0, [], [], 0, st⟩ g (some (data, st'))) :
    ∀ x ∈ data, x < wordMod :=
  (Ranged.entry st).ends run

/-- `Machine.Ends` is complete with respect to bounded-fuel `Machine.run`. -/
theorem Ends.complete {cd : CallData} {code : List Opcode} {m : Machine} {g : Nat}
    {r : Option (List Nat × (Nat → Nat))} (h : Ends cd code m g r) :
    ∃ n, run cd code n m = some (g, r) := by
  induction h with
  | returned hs | reverted hs => exact ⟨1, by simp [run, hs]⟩
  | step hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by simp [run, hs, hn]⟩

/-- `Machine.Ends` is deterministic in both accumulated gas and terminal outcome. -/
theorem Ends.det {cd : CallData} {code : List Opcode} {m : Machine} {g₁ g₂ : Nat}
    {r₁ r₂ : Option (List Nat × (Nat → Nat))}
    (h₁ : Ends cd code m g₁ r₁) (h₂ : Ends cd code m g₂ r₂) :
    g₁ = g₂ ∧ r₁ = r₂ := by
  induction h₁ generalizing g₂ r₂ with
  | returned hs =>
      cases h₂ with
      | returned hs' => rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl⟩
      | reverted hs' | step hs' _ => rw [hs] at hs'; cases hs'
  | reverted hs =>
      cases h₂ with
      | reverted hs' => rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl⟩
      | returned hs' | step hs' _ => rw [hs] at hs'; cases hs'
  | step hs _ ih =>
      cases h₂ with
      | returned hs' | reverted hs' => rw [hs] at hs'; cases hs'
      | step hs' htail =>
          rw [hs] at hs'; cases hs'
          obtain ⟨hg, hr⟩ := ih htail; exact ⟨congrArg _ hg, hr⟩

end Machine

end Sonatina
