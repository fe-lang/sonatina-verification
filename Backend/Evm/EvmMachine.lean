import Backend.Evm.EvmCode

/-!
# EVM execution and confined access

Memory and call data are byte addressed. A word uses 32 bytes in big-endian order.
A successful halt commits the storage map and ordered log. A revert exposes only
its payload. An absent step denotes an unsupported or exceptional transition.
The cost model uses cold upper bounds for storage, and charges memory expansion
on every nonempty range, including terminal reads. The hash function is supplied
by the environment.

PUSH0 requires Shanghai. TLOAD and TSTORE require Cancun. See Wood, *Ethereum Yellow Paper*,
Shanghai edition efc5f9a (2025-02-04), §9 and Appendices G–H, and Buterin and
Swende, EIP-2929 (2020). The refinement target is Cancun EVMLean pinned in
CITATIONS.md. This machine does not model transaction gas exhaustion or refunds.
-/

set_option autoImplicit false
namespace Sonatina

abbrev Memory := Nat → UInt8
abbrev Storage := Nat → Nat

structure Log where
  topics : List Nat
  data : Bytes
  deriving DecidableEq

structure World where
  memory : Memory
  activeWords : Nat
  storage : Storage
  logs : List Log
  transient : Storage := fun _ => 0

def World.basic (memory : Memory) (activeWords : Nat) (storage : Storage) (logs : List Log) : World :=
  { memory, activeWords, storage, logs }

def World.entry (st : Storage) : World := .basic (fun _ => 0) 0 st []

structure Machine where
  pc : Nat
  stack : List Nat
  world : World

inductive Outcome where
  | returned (data : Bytes) (storage : Storage) (logs : List Log) (transient : Storage := fun _ => 0)
  | reverted (data : Bytes)

inductive Step where
  | next (m : Machine)
  | halt (out : Outcome)

inductive Access where
  | sload (key : Nat)
  | sstore (key : Nat)
  | tload (key : Nat)
  | tstore (key : Nat)
  | selfbalance
  | log
  deriving DecidableEq

/-- Maximum of two natural numbers. -/
def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

/-- The exchange of the first word of a stack with its word `n + 1`. -/
def exchange : List Nat → Nat → Option (List Nat)
  | [], _ => none
  | a :: t, n => (nth? t n).map fun v => v :: t.set n a

def memReadBytes (m : Memory) (off len : Nat) : Bytes :=
  (List.range' off len).map m

/-- Read from the executing image, zero-padding past its data tail. -/
def codeSlice (cd : CallData) (code : List Opcode) (src len : Nat) : Bytes :=
  let image := encode (resolveCode cd code) ++ cd.codeTail
  memReadBytes (fun i => nthD image i 0) src len

def memWriteBytes (m : Memory) (off : Nat) (data : Bytes) : Memory :=
  fun i => if off ≤ i then
    match nth? data (i - off) with
    | some b => b
    | none => m i
  else m i

def memReadWord (m : Memory) (off : Nat) : Nat := readBE 32 (memReadBytes m off 32)

def memWriteWord (m : Memory) (off word : Nat) : Memory :=
  memWriteBytes m off (beBytes 32 word)

private theorem subStart (a k : Nat) : a + k - a = k := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

private theorem readBytes_eq (m : Memory) (off : Nat) (data : Bytes)
    (same : ∀ i b, nth? data i = some b → m (off + i) = b) :
    memReadBytes m off data.length = data := by
  induction data generalizing off with
  | nil => rfl
  | cons b bs ih =>
    change m off :: memReadBytes m (off + 1) bs.length = b :: bs
    refine congr (congrArg List.cons (same 0 b rfl)) (ih (off+1) ?_)
    intro i x hx
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact same (i+1) x hx

theorem memReadBytes_write (m : Memory) (off : Nat) (data : Bytes) :
    memReadBytes (memWriteBytes m off data) off data.length = data := by
  apply readBytes_eq
  intro i b e
  rw [memWriteBytes, if_pos (Nat.le_add_right _ _), subStart, e]

theorem memReadBytes_writeWord (m : Memory) (off v : Nat) :
    memReadBytes (memWriteWord m off v) off 32 = beBytes 32 v := by
  have h := memReadBytes_write m off (beBytes 32 v)
  rw [length_beBytes] at h
  exact h

theorem memReadWord_writeWord (m : Memory) (off v : Nat) :
    memReadWord (memWriteWord m off v) off = wrap256 v := by
  rw [memReadWord, memReadBytes_writeWord, readBE_word]

theorem memReadWord_writeWord_of_lt (m : Memory) (off : Nat) {v : Nat} (h : v < wordMod) :
    memReadWord (memWriteWord m off v) off = v :=
  (memReadWord_writeWord m off v).trans (wrap256_of_lt h)

theorem memWriteBytes_outside (m : Memory) (a : Nat) (data : Bytes) {i : Nat}
    (outside : i < a ∨ a + data.length ≤ i) : memWriteBytes m a data i = m i := by
  unfold memWriteBytes
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := Nat.le.dest h
    have hk : data.length ≤ k := by
      cases outside with
      | inl lt => exact False.elim (Nat.not_le_of_lt lt h)
      | inr le => exact Nat.le_of_not_gt fun lt =>
          Nat.not_le_of_lt (Nat.add_lt_add_left lt a) le
    have miss : ∀ (bs : Bytes) (n : Nat), bs.length ≤ n → nth? bs n = none := by
      intro bs
      induction bs with
      | nil => intro n _; rfl
      | cons _ bs ih =>
        intro n le
        cases n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ le)
        | succ n => exact ih n (Nat.le_of_succ_le_succ le)
    rw [subStart, miss data k hk]
  · rfl

theorem memReadBytes_disjoint (m : Memory) (a : Nat) (data : Bytes) (b len : Nat)
    (disj : b + len ≤ a ∨ a + data.length ≤ b) :
    memReadBytes (memWriteBytes m a data) b len = memReadBytes m b len := by
  induction len generalizing b with
  | zero => rfl
  | succ n ih =>
    have h : b + 1 + n = b + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1]
    change memWriteBytes m a data b :: memReadBytes _ (b + 1) n = m b :: memReadBytes m (b + 1) n
    have next := ih (b+1) (by
      rw [h]
      exact disj.imp_right (fun e => Nat.le_succ_of_le e))
    rw [next, memWriteBytes_outside m a data (i := b)
      (disj.imp_left (fun e => Nat.lt_of_le_of_lt (Nat.le_add_right b n) e))]

theorem memReadWord_disjoint (m : Memory) (a v b : Nat)
    (disj : b + 32 ≤ a ∨ a + 32 ≤ b) :
    memReadWord (memWriteWord m a v) b = memReadWord m b := by
  unfold memReadWord memWriteWord
  rw [memReadBytes_disjoint m a _ b 32 (by rw [length_beBytes]; exact disj)]

/-- A zero-length slice never expands memory, regardless of offset. -/
def memWords (off len : Nat) : Nat := if len = 0 then 0 else (off + len + 31) / 32

def World.expand (w : World) (off len : Nat) : World :=
  { w with activeWords := maxNat w.activeWords (memWords off len) }

def memoryGas (n : Nat) : Nat := 3 * n + n * n / 512

def expansion (aw off len : Nat) : Nat :=
  memoryGas (maxNat aw (memWords off len)) - memoryGas aw

def Opcode.gasBound (aw : Nat) (s : List Nat) : Opcode → Nat
  | .stop => 0
  | .plain op => op.gas
  | .exp => match s with
    | _ :: b :: _ => Scalar.expGas b
    | [_] | [] => 0
  | .codesize => 2
  | .selfbalance => 5
  | .codecopy => match s with
    | d :: _ :: n :: _ => 3 + 3 * ((n + 31) / 32) + expansion aw d n
    | [_,_] | [_] | [] => 0
  | .tload | .tstore => 100
  | .mload => match s with
    | a :: _ => 3 + expansion aw a 32
    | [] => 0
  | .mstore => match s with
    | a :: _ :: _ => 3 + expansion aw a 32
    | [_] | [] => 0
  | .keccak256 => match s with
    | a :: n :: _ => 30 + 6 * ((n + 31) / 32) + expansion aw a n
    | [_] | [] => 0
  | .log topics => match s with
    | a :: n :: _ => 375 + 375 * topics.val + 8 * n + expansion aw a n
    | [_] | [] => 0
  | .ret | .revert => match s with
    | a :: n :: _ => expansion aw a n
    | [_] | [] => 0
  | .sload => 2100
  | .sstore => 22100
  | .jump => 8
  | .jumpi => 10
  | .jumpdest => 1
  | .push0 => 2
  | .pushSymbol _ | .push _ _ => 3
  | .dup _ => 3
  | .swap _ => 3

/-- All stack values are representable by one word, independently of memory,
storage, and the stack-height check. -/
def StackRanged (xs : List Nat) : Prop := ∀ x ∈ xs, x < wordMod

theorem StackRanged.nil : StackRanged [] := fun _ h => nomatch h

theorem StackRanged.head {x : Nat} {xs : List Nat} (h : StackRanged (x :: xs)) :
    x < wordMod := h _ (.head _)

theorem StackRanged.cons {x : Nat} {xs : List Nat} (hx : x < wordMod) (ht : StackRanged xs) :
    StackRanged (x :: xs) := by
  intro y h
  cases h with
  | head => exact hx
  | tail _ h => exact ht y h

theorem StackRanged.tail {x : Nat} {xs : List Nat} (h : StackRanged (x :: xs)) : StackRanged xs :=
  fun _ hx => h _ (.tail _ hx)

theorem StackRanged.drop (n : Nat) {xs : List Nat} (h : StackRanged xs) : StackRanged (xs.drop n) := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    cases xs with
    | nil => exact fun _ hx => nomatch hx
    | cons _ xs => exact ih h.tail

namespace Machine

/-- The next configuration after an opcode with no jump: the next opcode and a new stack. -/
def advance (m : Machine) (stack : List Nat) : Step :=
  .next { m with pc := m.pc + 1, stack := stack }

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

def exec (cd : CallData) (code : List Opcode) (m : Machine) : Opcode → Option Step
  | .stop => some (.halt (.returned [] m.world.storage m.world.logs m.world.transient))
  | .plain op => (op.eval cd m.stack).map m.advance
  | .exp => match m.stack with
    | a :: b :: t => some (m.advance ((Scalar.exp (Scalar.ofNat a) (Scalar.ofNat b)).val :: t))
    | [_] | [] => none
  | .codesize => some (m.advance (wrap256 ((encode code).length + cd.codeTail.length) :: m.stack))
  | .selfbalance => some (m.advance (wrap256 cd.selfbalance :: m.stack))
  | .codecopy => match m.stack with
    | d :: src :: n :: t => some (.next ⟨m.pc+1, t,
        { m.world.expand d n with memory := memWriteBytes m.world.memory d (codeSlice cd code src n) }⟩)
    | [_,_] | [_] | [] => none
  | .tload => match m.stack with
    | k :: t => some (m.advance (wrap256 (m.world.transient (wrap256 k)) :: t))
    | [] => none
  | .tstore => match m.stack with
    | k :: v :: t => some (.next ⟨m.pc+1, t,
        { m.world with transient := if cd.present then store m.world.transient k v else m.world.transient }⟩)
    | [_] | [] => none
  | .mload => match m.stack with
    | a :: t => some (.next ⟨m.pc+1, memReadWord m.world.memory a :: t, m.world.expand a 32⟩)
    | [] => none
  | .mstore => match m.stack with
    | a :: v :: t => some (.next ⟨m.pc+1, t,
        { m.world.expand a 32 with memory := memWriteWord m.world.memory a v }⟩)
    | [_] | [] => none
  | .keccak256 => match m.stack with
    | a :: n :: t => some (.next ⟨m.pc+1, wrap256 (cd.hash (memReadBytes m.world.memory a n)) :: t,
        m.world.expand a n⟩)
    | [_] | [] => none
  | .log topics => match m.stack with
    | a :: n :: t =>
      if topics.val ≤ t.length then
        let evt : Log := ⟨t.take topics.val, memReadBytes m.world.memory a n⟩
        some (.next ⟨m.pc+1, t.drop topics.val,
          { m.world.expand a n with logs := m.world.logs ++ [evt] }⟩)
      else none
    | [_] | [] => none
  | .sload => match m.stack with
    | k :: t => some (m.advance (wrap256 (m.world.storage (wrap256 k)) :: t))
    | [] => none
  | .sstore => match m.stack with
    | k :: v :: t => some (.next ⟨m.pc+1, t,
        { m.world with storage := if cd.present then store m.world.storage k v else m.world.storage }⟩)
    | [_] | [] => none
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
  | .pushSymbol name => some (m.advance (wrap256 (cd.imm name) :: m.stack))
  | .push w v => some (m.advance (v % 256 ^ (w.val + 1) :: m.stack))
  | .dup n => (nth? m.stack n.val).map fun v => m.advance (v :: m.stack)
  | .swap n => (exchange m.stack n.val).map m.advance

  | .ret => match m.stack with
    | a :: n :: _ => some (.halt (.returned (memReadBytes m.world.memory a n) m.world.storage m.world.logs m.world.transient))
    | [_] | [] => none
  | .revert => match m.stack with
    | a :: n :: _ => some (.halt (.reverted (memReadBytes m.world.memory a n)))
    | [_] | [] => none

def bounded : Step → Option Step
  | .next m => if m.stack.length ≤ 1024 then some (.next m) else none
  | .halt out => some (.halt out)

/-- Check the entry stack before dispatch, including instructions that halt
or reduce the stack height. `bounded` checks the successor. -/
def step (cd : CallData) (code : List Opcode) (m : Machine) : Option Step :=
  if m.stack.length ≤ 1024 then
    (nth? code m.pc).bind fun o => (m.exec cd code o).bind bounded
  else none

/-- A bound of the gas of the next opcode. -/
def gasBound (code : List Opcode) (m : Machine) : Nat :=
  match nth? code m.pc with
  | some o => o.gasBound m.world.activeWords m.stack
  | none => 0

/-- `Reaches cd code m g m'`: the program goes from `m` to `m'`, and `g` is the sum of the
bounds of the gas of the steps. -/
inductive Reaches (cd : CallData) (code : List Opcode) : Machine → Nat → Machine → Prop where
  | refl (m : Machine) : Reaches cd code m 0 m
  | step {m m' m'' : Machine} {g : Nat} :
      m.step cd code = some (.next m') → Reaches cd code m' g m'' →
      Reaches cd code m (m.gasBound code + g) m''

inductive Ends (cd : CallData) (code : List Opcode) : Machine → Nat → Outcome → Prop where
  | halt {m : Machine} {out : Outcome} :
      m.step cd code = some (.halt out) → Ends cd code m (m.gasBound code) out
  | step {m m' : Machine} {g : Nat} {r : Outcome} :
      m.step cd code = some (.next m') → Ends cd code m' g r →
      Ends cd code m (m.gasBound code + g) r

theorem Reaches.trans {cd : CallData} {code : List Opcode} {m m' m'' : Machine} {g g' : Nat}
    (h : Reaches cd code m g m') (h' : Reaches cd code m' g' m'') :
    Reaches cd code m (g + g') m'' := by
  induction h with
  | refl m => rw [Nat.zero_add]; exact h'
  | step hs _ ih => rw [Nat.add_assoc]; exact .step hs (ih h')

theorem Reaches.ends {cd : CallData} {code : List Opcode} {m m' : Machine} {g g' : Nat}
    {r : Outcome}
    (h : Reaches cd code m g m') (h' : Ends cd code m' g' r) : Ends cd code m (g + g') r := by
  induction h with
  | refl m => rw [Nat.zero_add]; exact h'
  | step hs _ ih => rw [Nat.add_assoc]; exact .step hs (ih h')

private theorem drop_head (ops : List Opcode) (n : Nat) :
    (ops.drop n).head? = nth? ops n := by
  induction ops generalizing n with
  | nil => cases n <;> rfl
  | cons op ops ih => cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem drop_next (ops : List Opcode) (n : Nat) :
    ops.drop (n+1) = (ops.drop n).tail := by
  induction ops generalizing n with
  | nil => cases n <;> rfl
  | cons op ops ih => cases n with
    | zero => rfl
    | succ n => exact ih n

/-- Fetch from a fresh program counter only on entry and on taken jumps.
The fall-through path passes the unconsumed suffix to the next step. -/
private def runFrom (cd : CallData) (code : List Opcode) :
    Nat → Machine → List Opcode → Option (Nat × Outcome)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, m, op :: rest =>
    if m.stack.length ≤ 1024 then
      let gas := op.gasBound m.world.activeWords m.stack
      match (m.exec cd code op).bind bounded with
      | some (.next m') =>
        let suffix := if m'.pc = m.pc + 1 then rest else code.drop m'.pc
        (runFrom cd code n m' suffix).map fun p => (gas + p.1, p.2)
      | some (.halt out) => some (gas,out)
      | none => none
    else none

/-- The run of a program with at most `n` steps, returning the sum of the
gas bounds and the outcome. The suffix cache is internal to the evaluator. -/
def run (cd : CallData) (code : List Opcode) (n : Nat) (m : Machine) : Option (Nat × Outcome) :=
  runFrom cd code n m (code.drop m.pc)

/-- The suffix evaluator satisfies the original, PC-indexed step equation. -/
theorem run_succ (cd : CallData) (code : List Opcode) (n : Nat) (m : Machine) :
    run cd code (n+1) m =
      match m.step cd code with
      | some (.next m') => (run cd code n m').map fun p => (m.gasBound code + p.1, p.2)
      | some (.halt out) => some (m.gasBound code, out)
      | none => none := by
  unfold run step gasBound
  rw [← drop_head]
  cases hc : code.drop m.pc with
  | nil =>
    by_cases size : m.stack.length ≤ 1024
    · rw [if_pos size]; rfl
    · rw [if_neg size]; rfl
  | cons op rest =>
    have advance (m' : Machine) :
        (if m'.pc = m.pc + 1 then rest else code.drop m'.pc) = code.drop m'.pc := by
      split
      · next succ => rw [succ,drop_next,hc]; rfl
      · rfl
    rw [runFrom]
    split
    · have fetch : ((op :: rest).head?.bind fun o => (m.exec cd code o).bind bounded) =
          (m.exec cd code op).bind bounded := rfl
      rw [fetch]
      cases (m.exec cd code op).bind bounded with
      | none => rfl
      | some step =>
        cases step with
        | halt => rfl
        | next m' => dsimp only; rw [advance]; rfl
    · rfl

theorem run_oversized_entry {cd : CallData} {code : List Opcode} {m : Machine}
    (fuel : Nat) (over : 1024 < m.stack.length) : run cd code fuel m = none := by
  cases fuel with
  | zero => rfl
  | succ n => rw [run_succ, step, if_neg (Nat.not_le_of_lt over)]

theorem run_sound {cd : CallData} {code : List Opcode} :
    ∀ (n : Nat) (m : Machine) (g : Nat) (r : Outcome),
      run cd code n m = some (g, r) → Ends cd code m g r
  | 0, _, _, _, h => by cases h
  | n + 1, m, g, r, h => by
      cases hs : m.step cd code with
      | none => simp only [run_succ, hs] at h; cases h
      | some s =>
          cases s with
          | next m' =>
              cases hr : run cd code n m' with
              | none => simp only [run_succ, hs, hr] at h; cases h
              | some p =>
                  simp only [run_succ, hs, hr] at h
                  cases h
                  exact .step hs (run_sound n m' p.1 p.2 hr)
          | halt out => simp only [run_succ, hs] at h; cases h; exact .halt hs

/-! ## Intermediate accesses -/

set_option backward.match.sparseCases false in
/-- Classify access before execution, including reads whose results are discarded. -/
def storageKey (o : Opcode) (s : List Nat) : Option Access :=
  match o with
  | .sload => s.head?.map (fun k => .sload (wrap256 k))
  | .tload => s.head?.map (fun k => .tload (wrap256 k))
  | .tstore => s.head?.map (fun k => .tstore (wrap256 k))
  | .selfbalance => some .selfbalance
  | .sstore => s.head?.map (fun k => .sstore (wrap256 k))
  | .log _ => some .log
  | _ => none

def access (code : List Opcode) (m : Machine) : Option Access :=
  (nth? code m.pc).bind fun o => storageKey o m.stack

/-- Termination within the step budget with every storage access allowed.
On straight-line code this reduces to one conjunct per load or store.
In particular a discarded read or restored write still requires permission. -/
def Confined (cd : CallData) (code : List Opcode) (allowed : Access → Prop) :
    Nat → Machine → Prop
  | 0, _ => False
  | fuel + 1, m =>
    let tail := match m.step cd code with
      | some (.next n) => Confined cd code allowed fuel n
      | some (.halt _) => True
      | none => False
    match m.access code with
    | some k => allowed k ∧ tail
    | none => tail

/-- Every actual prefix, even one ending before a temporary change is
undone, has permission for the next accessed address. -/
theorem Confined.atReach {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
    {fuel g : Nat} {k : Access} {m n : Machine} (safe : Confined cd code allowed fuel m)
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

/-- A prefix checks permission on the stack before each executed instruction.
The instruction at the endpoint belongs to the continuation. -/
inductive ReachesIn (cd : CallData) (code : List Opcode) (allowed : Access → Prop) :
    Machine → Nat → Machine → Prop where
  | refl (m : Machine) : ReachesIn cd code allowed m 0 m
  | step {m m' m'' : Machine} {g : Nat} :
      m.step cd code = some (.next m') →
      (∀ k, m.access code = some k → allowed k) →
      ReachesIn cd code allowed m' g m'' →
      ReachesIn cd code allowed m (m.gasBound code + g) m''

/-- A terminating run checks all instructions, including the terminal step. -/
inductive EndsIn (cd : CallData) (code : List Opcode) (allowed : Access → Prop) :
    Machine → Nat → Outcome → Prop where
  | halt {m : Machine} {out : Outcome} :
      m.step cd code = some (.halt out) →
      (∀ k, m.access code = some k → allowed k) →
      EndsIn cd code allowed m (m.gasBound code) out
  | step {m m' : Machine} {g : Nat} {r : Outcome} :
      m.step cd code = some (.next m') →
      (∀ k, m.access code = some k → allowed k) →
      EndsIn cd code allowed m' g r →
      EndsIn cd code allowed m (m.gasBound code + g) r

variable {cd : CallData} {code : List Opcode} {allowed larger : Access → Prop}
  {m n p : Machine} {g g' : Nat} {k : Access} {r : Outcome}

theorem ReachesIn.toReaches (h : ReachesIn cd code allowed m g n) : Reaches cd code m g n := by
  induction h with
  | refl => exact .refl _
  | step hs _ _ ih => exact .step hs ih

theorem EndsIn.toEnds (h : EndsIn cd code allowed m g r) : Ends cd code m g r := by
  induction h with
  | halt hs _ => exact .halt hs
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
  | halt hs ok => exact .halt hs (fun j hj => incl j (ok j hj))
  | step hs ok _ ih => exact .step hs (fun j hj => incl j (ok j hj)) ih

/-- Determinism identifies the next instruction after any ordinary prefix,
including prefixes that revisit the same program counter. -/
theorem EndsIn.atReach (h : EndsIn cd code allowed m g r) (path : Reaches cd code m g' n)
    (next : n.access code = some k) : allowed k := by
  induction path generalizing g with
  | refl =>
    cases h with
    | halt _ ok | step _ ok _ => exact ok k next
  | step hs _ ih =>
    cases h with
    | halt he _ => rw [hs] at he; cases he
    | step he _ tail =>
      rw [hs] at he
      cases he
      exact ih tail next

/-- Extract a sufficient step budget from the run, independently of bytecode size. -/
theorem EndsIn.toConfined (h : EndsIn cd code allowed m g r) :
    ∃ fuel, Confined cd code allowed fuel m := by
  induction h with
  | @halt m _ hs ok =>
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
  | halt _ => cases h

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

/-! ## Frame laws for machine execution -/

private theorem exec_halt {cd : CallData} {code : List Opcode} {m : Machine} {o : Opcode}
    {out : Outcome} (h : m.exec cd code o = some (.halt out)) :
    match out with
    | .returned .. => o = .stop ∨ o = .ret
    | .reverted .. => o = .revert := by
  cases o with
  | stop => cases h; exact .inl rfl
  | ret => rw [exec] at h; split at h <;> cases h; exact .inr rfl
  | revert => rw [exec] at h; split at h <;> cases h; rfl
  | jump => obtain ⟨_, _, _, _, _, hx⟩ := jump_eq_some h; cases hx
  | jumpi =>
    obtain ⟨_, _, _, _, hx⟩ := jumpi_eq_some h
    rcases hx with ⟨_, hx⟩ | ⟨_, _, _, hx⟩ <;> cases hx
  | jumpdest | push0 | push | pushSymbol | codesize | selfbalance => cases h
  | plain op => rw [exec] at h; cases e : op.eval cd m.stack <;> rw [e] at h <;> cases h
  | swap n => rw [exec] at h; cases e : exchange m.stack n.val <;> rw [e] at h <;> cases h
  | dup n => rw [exec] at h; cases e : nth? m.stack n.val <;> rw [e] at h <;> cases h
  | log =>
    rw [exec] at h
    split at h
    · split at h <;> cases h
    · cases h
    · cases h
  | sload | sstore | mload | mstore | keccak256 | codecopy | tload | tstore | exp => rw [exec] at h; split at h <;> cases h

theorem exec_returned {cd : CallData} {code : List Opcode} {m : Machine} {o : Opcode}
    {data : Bytes} {σ : Storage} {logs : List Log} {tr : Storage}
    (h : m.exec cd code o = some (.halt (.returned data σ logs tr))) :
    o = .stop ∨ o = .ret := exec_halt h

theorem exec_reverted {cd : CallData} {code : List Opcode} {m : Machine} {o : Opcode}
    {data : Bytes} (h : m.exec cd code o = some (.halt (.reverted data))) :
    o = .revert := exec_halt h

section Frame

variable {cd : CallData} {code : List Opcode} {m n : Machine} {P : Access → Prop} {g : Nat}

/-- No assumptions about well-formedness, storage range, or the entry PC are needed. -/
private theorem step_frame (hs : m.step cd code = some (.next n))
    (ok : ∀ a, m.access code = some a → P a) :
    (∀ k, (¬ P (.sstore k) ∨ ¬ P (.sstore (wrap256 k))) → n.world.storage k = m.world.storage k) ∧
    (¬ P .log → n.world.logs = m.world.logs) ∧
    (∀ k, ¬ P (.tstore k) → n.world.transient k = m.world.transient k) ∧
    ((∀ k, ¬ P (.tstore k)) → n.world.transient = m.world.transient) := by
  obtain ⟨op, _, atPC, he, hb⟩ := step_eq_some hs
  obtain ⟨rfl,_⟩ := bounded_next hb
  unfold access at ok
  rw [atPC] at ok
  cases op with
  | stop => cases he
  | ret | revert => rw [exec] at he; split at he <;> cases he
  | jump =>
    obtain ⟨_,_,_,_,_,e⟩ := jump_eq_some he
    cases e
    exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | jumpi =>
    obtain ⟨_,_,_,_,e⟩ := jumpi_eq_some he
    rcases e with ⟨_,e⟩ | ⟨_,_,_,e⟩ <;> cases e <;> exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | jumpdest | push0 | push | pushSymbol | codesize | selfbalance => cases he; exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | plain op =>
    rw [exec] at he
    cases e : op.eval cd m.stack <;> rw [e] at he <;> cases he
    exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | swap i =>
    rw [exec] at he
    cases e : exchange m.stack i.val <;> rw [e] at he <;> cases he
    exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | dup i =>
    rw [exec] at he
    cases e : nth? m.stack i.val <;> rw [e] at he <;> cases he
    exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | sload | mload | mstore | keccak256 | codecopy | tload | exp =>
    rw [exec] at he
    split at he <;> cases he
    exact ⟨fun _ _ => rfl,fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | tstore =>
    rw [exec] at he
    split at he <;> cases he
    rename_i key v t eq _
    rw [eq] at ok
    cases cd.present
    · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    refine ⟨fun _ _ => rfl, fun _ => rfl, fun k denied => store_other _ ?_ _, fun none => False.elim (none _ (ok _ rfl))⟩
    intro hk
    rw [hk] at denied
    exact denied (ok _ rfl)
  | sstore =>
    rw [exec] at he
    split at he <;> cases he
    rename_i key v t eq _
    rw [eq] at ok
    cases cd.present
    · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    refine ⟨fun k denied => store_other _ ?_ _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    intro hk
    rw [hk, wrap256_idempotent] at denied
    exact denied.elim (fun d => d (ok _ rfl)) (fun d => d (ok _ rfl))
  | log =>
    rw [exec] at he
    split at he
    · split at he <;> cases he
      exact ⟨fun _ _ => rfl, fun denied => False.elim (denied (ok _ rfl)), fun _ _ => rfl, fun _ => rfl⟩
    · cases he
    · cases he


theorem step_transient (hs : m.step cd code = some (.next n))
    (ok : ∀ a, m.access code = some a → P a) (k : Nat) (denied : ¬ P (.tstore k)) :
    n.world.transient k = m.world.transient k :=
  (step_frame hs ok).2.2.1 k denied

theorem ReachesIn.transientFrame (run : ReachesIn cd code P m g n)
    (k : Nat) (denied : ¬ P (.tstore k)) :
    n.world.transient k = m.world.transient k := by
  induction run with
  | refl => rfl
  | step hs ok _ ih => exact ih.trans (step_transient hs ok k denied)

/-- Arbitrary prefixes preserve every protected key verbatim, including raw
backing values above the modulus, and preserve all logs if logging is denied. -/
private theorem ReachesIn.protectedSlots (run : ReachesIn cd code P m g n) :
    (∀ k, (¬ P (.sstore k) ∨ ¬ P (.sstore (wrap256 k))) → n.world.storage k = m.world.storage k) ∧
    (¬ P .log → n.world.logs = m.world.logs) := by
  induction run with
  | refl => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | step hs ok _ ih =>
    obtain ⟨slots,logs,_⟩ := step_frame hs ok
    exact ⟨fun k h => (ih.1 k h).trans (slots k h), fun h => (ih.2 h).trans (logs h)⟩

theorem ReachesIn.frame (run : ReachesIn cd code P m g n) :
    (∀ k, ¬ P (.sstore (wrap256 k)) → n.world.storage k = m.world.storage k) ∧
    (¬ P .log → n.world.logs = m.world.logs) :=
  ⟨fun k h => run.protectedSlots.1 k (.inr h), run.protectedSlots.2⟩

/-- A raw key above the modulus is unreachable even if the wrapped key is writable. -/
theorem ReachesIn.rawFrame (run : ReachesIn cd code P m g n) :
    (∀ k, ¬ P (.sstore k) → n.world.storage k = m.world.storage k) ∧
    (¬ P .log → n.world.logs = m.world.logs) :=
  ⟨fun k h => run.protectedSlots.1 k (.inl h), run.protectedSlots.2⟩

private theorem EndsIn.returnPrefix {data : Bytes} {st : Storage} {logs : List Log} {tr : Storage}
    (run : EndsIn cd code P m g (.returned data st logs tr)) :
    ∃ last gas, ReachesIn cd code P m gas last ∧ st = last.world.storage ∧ logs = last.world.logs ∧ tr = last.world.transient := by
  generalize eq : Outcome.returned data st logs tr = out at run
  induction run with
  | step hs allowed _ ih =>
    obtain ⟨last, _, path, ok⟩ := ih eq
    exact ⟨last, _, .step hs allowed path, ok⟩
  | @halt last _ hs _ =>
    cases eq
    refine ⟨last, 0, .refl _, ?_⟩
    obtain ⟨o, raw, _, he, hb⟩ := step_eq_some hs
    cases raw with
    | next => rw [bounded] at hb; split at hb <;> cases hb
    | halt =>
      cases hb
      rcases exec_returned he with rfl | rfl
      · cases he; exact ⟨rfl,rfl,rfl⟩
      · rw [exec] at he
        split at he <;> cases he
        exact ⟨rfl,rfl,rfl⟩

/-- Both successful terminals expose the storage and logs of their incoming prefix. -/
theorem EndsIn.frame {data : Bytes} {st : Storage} {logs : List Log} {tr : Storage}
    (run : EndsIn cd code P m g (.returned data st logs tr)) :
    (∀ k, ¬ P (.sstore k) → st k = m.world.storage k) ∧
    (¬ P .log → logs = m.world.logs) := by
  obtain ⟨_, _, path, rfl, rfl, rfl⟩ := run.returnPrefix
  exact path.rawFrame

theorem EndsIn.transientFrame {data : Bytes} {st tr : Storage} {logs : List Log}
    (run : EndsIn cd code P m g (.returned data st logs tr)) (k : Nat) (denied : ¬ P (.tstore k)) :
    tr k = m.world.transient k := by
  obtain ⟨_, _, path, _, _, rfl⟩ := run.returnPrefix
  exact path.transientFrame k denied

theorem EndsIn.noTransient {data : Bytes} {st tr : Storage} {logs : List Log}
    (run : EndsIn cd code P m g (.returned data st logs tr)) (denied : ∀ k, ¬ P (.tstore k)) :
    tr = m.world.transient := by
  obtain ⟨last,gas,path,rfl,rfl,rfl⟩ := run.returnPrefix
  clear run
  induction path with
  | refl => rfl
  | step hs ok _ ih => exact ih.trans ((step_frame hs ok).2.2.2 denied)

end Frame

/-! ## Stack and memory bounds -/

def WorldClean (w : World) : Prop :=
  ∀ i, 32 * w.activeWords ≤ i → w.memory i = 0

structure Ranged (m : Machine) : Prop where
  stack_len : m.stack.length ≤ 1024
  stack_lt : StackRanged m.stack
  clean : WorldClean m.world

structure WellFormed (m : Machine) : Prop extends Ranged m where
  storage_lt : ∀ k, m.world.storage k < wordMod

private theorem one_lt_wordMod : 1 < wordMod := by decide +kernel

private theorem zero_lt_wordMod : 0 < wordMod :=
  Nat.lt_trans (Nat.zero_lt_succ 0) one_lt_wordMod

private theorem wrap256_lt (n : Nat) : wrap256 n < wordMod :=
  Nat.mod_lt n zero_lt_wordMod

private theorem pow_256_le_wordMod : ∀ w : Fin 32, 256 ^ (w.val + 1) ≤ wordMod := by
  decide +kernel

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

private theorem le_maxNat (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  split
  · assumption
  · exact Nat.le_refl _

private theorem plain_words {cd : CallData} {op : PlainOp} {s t : List Nat}
    (hs : StackRanged s) (eval : op.eval cd s = some t) : StackRanged t := by
  cases op with
  | caller | callvalue | calldatasize | address | origin | gasprice | coinbase
  | timestamp | number | prevrandao | gaslimit | chainid | basefee =>
    cases eval
    exact StackRanged.cons (wrap256_lt _) hs
  | pop =>
    cases s with
    | nil => cases eval
    | cons => cases eval; exact hs.tail
  | not =>
    cases s with
    | nil => cases eval
    | cons a s =>
      cases eval
      exact StackRanged.cons (Scalar.lnot (Scalar.ofNat a)).isLt hs.tail
  | sdiv | smod | signextend | slt | sgt | and | or | xor | byteAt | shl | shr | sar =>
    cases s with
    | nil => cases eval
    | cons a s =>
      cases s with
      | nil => cases eval
      | cons b s =>
        cases eval
        dsimp only [PlainOp.eval, PlainOp.table, PlainOp.binaryWord]
        exact StackRanged.cons (Fin.isLt _) hs.tail.tail
  | iszero | calldataload =>
    cases s with
    | nil => cases eval
    | cons a s =>
      cases eval
      refine StackRanged.cons ?_ hs.tail
      first
      | exact wrap256_lt _
      | change (if wrap256 a = 0 then 1 else 0) < wordMod
        split <;> first | exact one_lt_wordMod | exact zero_lt_wordMod
  | add | mul | sub | div | mod | lt | gt | eq =>
    cases s with
    | nil => cases eval
    | cons a s =>
      cases s with
      | nil => cases eval
      | cons b s =>
        cases eval
        refine StackRanged.cons ?_ hs.tail.tail
        first
        | exact wrap256_lt _
        | exact Nat.lt_of_le_of_lt (Scalar.div_le _ _) (wrap256_lt _)
        | change (if wrap256 b = 0 then 0 else wrap256 a % wrap256 b) < wordMod
          split
          · exact zero_lt_wordMod
          · rename_i ne
            exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero ne)) (wrap256_lt _)
        | dsimp only [PlainOp.eval, PlainOp.table]
          split <;> first | exact one_lt_wordMod | exact zero_lt_wordMod

private theorem cleanExpand {w : World} (h : WorldClean w) (a n : Nat) :
    WorldClean (w.expand a n) :=
  fun i hi => h i (Nat.le_trans (Nat.mul_le_mul_left 32 (le_maxNat _ _)) hi)

private theorem coverWord (a : Nat) : a + 32 ≤ 32 * memWords a 32 := by
  let n := a + 32 + 31
  have h : n < 32 * (n / 32) + 32 := by
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (divMod n 32 (by decide)))
      (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 32)) _)
  exact Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right
    (show a + 32 + 31 < (32 * (n / 32) + 1) + 31 from h))

private theorem cleanWrite {w : World} (h : WorldClean w) (a v : Nat) :
    WorldClean { w.expand a 32 with memory := memWriteWord w.memory a v } := by
  intro i hi
  have hw : memWords a 32 ≤ maxNat w.activeWords (memWords a 32) := by
    unfold maxNat
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_not_ge (by assumption))
  change memWriteBytes w.memory a (beBytes 32 v) i = _
  rw [memWriteBytes_outside _ _ _ (.inr (by
    rw [length_beBytes]
    exact Nat.le_trans (coverWord a) (Nat.le_trans (Nat.mul_le_mul_left 32 hw) hi)))]
  exact cleanExpand h a 32 i hi

theorem codeSlice_length (cd : CallData) (code : List Opcode) (src n : Nat) :
    (codeSlice cd code src n).length = n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (src+1))

private theorem cleanCopy {w : World} (h : WorldClean w) (cd : CallData)
    (code : List Opcode) (a src n : Nat) :
    WorldClean {w.expand a n with memory := memWriteBytes w.memory a (codeSlice cd code src n)} := by
  intro i hi
  change memWriteBytes w.memory a (codeSlice cd code src n) i = _
  cases n with
  | zero =>
    rw [memWriteBytes]
    split <;> exact cleanExpand h a 0 i hi
  | succ n =>
    have hw : memWords a (n+1) ≤ maxNat w.activeWords (memWords a (n+1)) := by
      unfold maxNat
      split
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Nat.lt_of_not_ge (by assumption))
    let z := a + (n+1) + 31
    have hz : z < 32 * (z / 32) + 32 := by
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (divMod z 32 (by decide)))
        (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 32)) _)
    have cover : a + (n+1) ≤ 32 * memWords a (n+1) :=
      Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right
        (show z < (32 * (z / 32) + 1) + 31 from hz))
    rw [memWriteBytes_outside _ _ _ (.inr (by
      rw [codeSlice_length]
      exact Nat.le_trans cover (Nat.le_trans (Nat.mul_le_mul_left 32 hw) hi)))]
    exact cleanExpand h a (n+1) i hi

private theorem exec_wf {cd : CallData} {code : List Opcode} {m m' : Machine} {o : Opcode}
    (hs : StackRanged m.stack) (hx : m.exec cd code o = some (.next m')) :
    (WorldClean m.world → WorldClean m'.world) ∧ StackRanged m'.stack ∧
      (∀ k, m.world.storage k < wordMod → m'.world.storage k < wordMod) := by
  cases o with
  | stop => cases hx
  | ret | revert => rw [exec] at hx; split at hx <;> cases hx
  | plain op =>
    rw [exec] at hx
    cases e : op.eval cd m.stack <;> rw [e] at hx <;> cases hx
    exact ⟨id, plain_words hs e, fun _ h => h⟩
  | mload =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a t eq
    rw [eq] at hs
    exact ⟨fun h => cleanExpand h a 32, StackRanged.cons (readBE_lt 32 _) hs.tail, fun _ h => h⟩
  | mstore =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a v t eq
    rw [eq] at hs
    exact ⟨fun h => cleanWrite h a v, hs.tail.tail, fun _ h => h⟩
  | keccak256 =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a n t eq
    rw [eq] at hs
    exact ⟨fun h => cleanExpand h a n, StackRanged.cons (wrap256_lt _) hs.tail.tail, fun _ h => h⟩
  | log topics =>
    rw [exec] at hx
    split at hx
    · rename_i a n t eq
      rw [eq] at hs
      split at hx <;> cases hx
      exact ⟨fun h => cleanExpand h a n, StackRanged.drop _ hs.tail.tail, fun _ h => h⟩
    · cases hx
    · cases hx
  | codesize | selfbalance =>
    cases hx
    exact ⟨id, StackRanged.cons (wrap256_lt _) hs, fun _ h => h⟩
  | exp =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a b t eq
    rw [eq] at hs
    exact ⟨id, StackRanged.cons (Scalar.exp (Scalar.ofNat a) (Scalar.ofNat b)).isLt hs.tail.tail,
      fun _ h => h⟩
  | tstore =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a b t eq
    rw [eq] at hs
    exact ⟨id, hs.tail.tail, fun _ h => h⟩
  | codecopy =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a src n t eq
    rw [eq] at hs
    exact ⟨fun h => cleanCopy h cd code a src n, hs.tail.tail.tail, fun _ h => h⟩
  | tload | sload =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i a t eq
    rw [eq] at hs
    exact ⟨id, StackRanged.cons (wrap256_lt _) hs.tail, fun _ h => h⟩
  | sstore =>
    rw [exec] at hx
    split at hx <;> cases hx
    rename_i k v t eq
    rw [eq] at hs
    refine ⟨id, hs.tail.tail, ?_⟩
    intro j hjlt
    change (if cd.present then store m.world.storage k v else m.world.storage) j < wordMod
    split
    case isFalse => exact hjlt
    by_cases hj : j = wrap256 k
    · rw [hj, store_same]; exact wrap256_lt _
    · rw [store_other _ hj]; exact hjlt
  | jump =>
    obtain ⟨_,_,_,eq,_,e⟩ := jump_eq_some hx
    cases e
    rw [eq] at hs
    exact ⟨id, hs.tail, fun _ h => h⟩
  | jumpi =>
    obtain ⟨_,_,_,eq,e⟩ := jumpi_eq_some hx
    rw [eq] at hs
    rcases e with ⟨_,e⟩ | ⟨_,_,_,e⟩ <;> cases e <;>
      exact ⟨id, hs.tail.tail, fun _ h => h⟩
  | jumpdest => cases hx; exact ⟨id, hs, fun _ h => h⟩
  | push0 => cases hx; exact ⟨id, StackRanged.cons zero_lt_wordMod hs, fun _ h => h⟩
  | pushSymbol => cases hx; exact ⟨id, StackRanged.cons (wrap256_lt _) hs, fun _ h => h⟩
  | push w v =>
    cases hx
    have hpv : v % 256 ^ (w.val + 1) < wordMod :=
      Nat.lt_of_lt_of_le (Nat.mod_lt v (Nat.pow_pos (by decide : 0 < 256))) (pow_256_le_wordMod w)
    exact ⟨id, StackRanged.cons hpv hs, fun _ h => h⟩
  | dup n =>
    rw [exec] at hx
    cases hv : nth? m.stack n.val <;> rw [hv] at hx <;> cases hx
    exact ⟨id, StackRanged.cons (hs _ (nth?_mem hv)) hs, fun _ h => h⟩
  | swap n =>
    rw [exec] at hx
    cases e : exchange m.stack n.val <;> rw [e] at hx <;> cases hx
    exact ⟨id, exchange_lt e hs, fun _ h => h⟩

private theorem step_range {cd : CallData} {code : List Opcode} {m m' : Machine}
    (hwf : m.Ranged) (hs : m.step cd code = some (.next m')) :
    m'.Ranged ∧ ∀ k, m.world.storage k < wordMod → m'.world.storage k < wordMod := by
  obtain ⟨_, _, _, hx, hb⟩ := step_eq_some hs
  obtain ⟨rfl, hlen⟩ := bounded_next hb
  obtain ⟨clean, stack, st⟩ := exec_wf hwf.stack_lt hx
  exact ⟨⟨hlen, stack, clean hwf.clean⟩, st⟩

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
  ⟨r, fun k => store k (hwf.storage_lt k)⟩

/-- `Machine.WellFormed` is preserved along `Machine.Reaches`. -/
theorem WellFormed.reaches {cd : CallData} {code : List Opcode} {m m' : Machine} {g : Nat}
    (hwf : m.WellFormed) (hr : Reaches cd code m g m') : m'.WellFormed := by
  induction hr with
  | refl _ => exact hwf
  | step hs _ ih => exact ih (hwf.step hs)

theorem Ranged.entry (st : Storage) : Ranged ⟨0, [], World.entry st⟩ :=
  ⟨Nat.zero_le _, (fun _ h => nomatch h), (fun _ _ => rfl)⟩

/-- All reachable stacks contain words. Bytes above the active region
remain zero, even if the initial storage contains arbitrary naturals. -/
theorem entry_range {cd : CallData} {code : List Opcode} {st : Storage} {m : Machine} {g : Nat}
    (path : Reaches cd code ⟨0, [], World.entry st⟩ g m) : m.Ranged :=
  (Ranged.entry st).reaches path

/-- A normal halt exposes a slice of the actual terminal memory, plus the
terminal storage and log. This includes STOP's empty slice. -/
theorem Ranged.ends {cd : CallData} {code : List Opcode} {m : Machine} {g : Nat}
    {data : Bytes} {st : Storage} {logs : List Log} {tr : Storage} (wf : Ranged m)
    (run : Ends cd code m g (.returned data st logs tr)) :
    ∃ last gas a len, Reaches cd code m gas last ∧ last.Ranged ∧
      last.step cd code = some (.halt (.returned data st logs tr)) ∧
      data = memReadBytes last.world.memory a len ∧
      st = last.world.storage ∧ logs = last.world.logs ∧ tr = last.world.transient := by
  generalize eq : Outcome.returned data st logs tr = out at run
  induction run with
  | @step m m' _ _ hs _ ih =>
    obtain ⟨last, gas, a, len, path, ok⟩ := ih (wf.step hs) eq
    exact ⟨last, _, a, len, .step hs path, ok⟩
  | @halt last _ hs =>
    cases eq
    refine ⟨last, 0, ?_⟩
    obtain ⟨o, raw, _, he, hb⟩ := step_eq_some hs
    cases raw with
    | next => rw [bounded] at hb; split at hb <;> cases hb
    | halt =>
      cases hb
      rcases exec_returned he with rfl | rfl
      · cases he
        exact ⟨0,0,.refl _,wf,hs,rfl,rfl,rfl,rfl⟩
      · rw [exec] at he
        split at he <;> cases he
        rename_i a n _ _
        exact ⟨a,n,.refl _,wf,hs,rfl,rfl,rfl,rfl⟩

/-- Word range at arbitrary offsets, also for partial words padded on the right. -/
theorem entry_words {cd : CallData} {code : List Opcode} {st st' : Storage} {g : Nat}
    {data : Bytes} {logs : List Log} {tr : Storage}
    (run : Ends cd code ⟨0, [], World.entry st⟩ g (.returned data st' logs tr)) :
    ∀ off, readBE 32 (data.drop off) < wordMod := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := (Ranged.entry st).ends run
  exact fun _ => readBE_lt 32 _

/-- Executable and relational termination agree at a sufficient step bound. -/
theorem Ends.complete {cd : CallData} {code : List Opcode} {m : Machine} {g : Nat}
    {r : Outcome} (h : Ends cd code m g r) : ∃ n, run cd code n m = some (g, r) := by
  induction h with
  | halt hs => exact ⟨1, by rw [run_succ, hs]⟩
  | step hs _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, by rw [run_succ, hs]; exact congrArg (Option.map _) hn⟩

/-- Both accumulated gas and terminal outcome are determined by the entry. -/
theorem Ends.det {cd : CallData} {code : List Opcode} {m : Machine} {g₁ g₂ : Nat}
    {r₁ r₂ : Outcome} (h₁ : Ends cd code m g₁ r₁) (h₂ : Ends cd code m g₂ r₂) :
    g₁ = g₂ ∧ r₁ = r₂ := by
  induction h₁ generalizing g₂ r₂ with
  | halt hs =>
    cases h₂ with
    | halt hs' => rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl⟩
    | step hs' _ => rw [hs] at hs'; cases hs'
  | step hs _ ih =>
    cases h₂ with
    | halt hs' => rw [hs] at hs'; cases hs'
    | step hs' htail =>
      rw [hs] at hs'; cases hs'
      obtain ⟨hg,hr⟩ := ih htail
      exact ⟨congrArg _ hg,hr⟩

/-! ### Fixed-width symbolic PUSH32 resolution

Every symbolic step has exactly the same concrete step after patching. This
also accounts for CODECOPY of the resolved executing image. -/

theorem exec_resolve (cd : CallData) (code : List Opcode) (m : Machine) (o : Opcode) :
    m.exec { cd with imm := fun _ => 0 } (resolveCode cd code) (o.resolve cd) = m.exec cd code o := by
  cases o with
  | plain op => cases op <;> rfl
  | codesize => rw [Opcode.resolve,exec,exec,length_resolveCode] <;> first | rfl | exact fun _ h => nomatch h
  | pushSymbol name =>
    have ok : wrap256 (cd.imm name) % 256 ^ 32 = wrap256 (cd.imm name) := by
      rw [show 256 ^ 32 = wordMod by decide]
      exact wrap256_idempotent _
    change some (m.advance (_ :: m.stack)) = some (m.advance (_ :: m.stack))
    rw [ok]
  | codecopy =>
    have same (src n : Nat) :
        codeSlice {cd with imm := fun _ => 0} (resolveCode cd code) src n = codeSlice cd code src n := by
      rw [codeSlice,codeSlice,resolveCode_idem]
    rw [Opcode.resolve,exec,exec]
    case x_1 => exact fun _ h => nomatch h
    split <;> first | rfl | rw [same]
  | jump | jumpi =>
    rw [Opcode.resolve,exec,exec]
    case x_1 => exact fun _ h => nomatch h
    split <;> first | rfl | unfold jumpTo; rw [jumpTarget_resolveCode]
  | _ => rfl

theorem step_resolve (cd : CallData) (code : List Opcode) (m : Machine) :
    m.step {cd with imm := fun _ => 0} (resolveCode cd code) = m.step cd code := by
  rw [step,step,nth?_resolveCode]
  cases nth? code m.pc with
  | none => rfl
  | some o =>
    split
    · exact congrArg (·.bind bounded) (exec_resolve cd code m o)
    · rfl

theorem access_resolve (cd : CallData) (code : List Opcode) (m : Machine) :
    m.access (resolveCode cd code) = m.access code := by
  rw [access,access,nth?_resolveCode]
  cases nth? code m.pc with
  | none => rfl
  | some o => cases o <;> rfl

theorem gasBound_resolve (cd : CallData) (code : List Opcode) (m : Machine) :
    m.gasBound (resolveCode cd code) = m.gasBound code := by
  rw [gasBound,gasBound,nth?_resolveCode]
  cases nth? code m.pc with
  | none => rfl
  | some o => cases o <;> rfl

theorem ReachesIn.resolve {cd : CallData} {code : List Opcode} {m n : Machine}
    {P : Access → Prop} {g : Nat} (run : ReachesIn cd code P m g n) :
    ReachesIn {cd with imm := fun _ => 0} (resolveCode cd code) P m g n := by
  induction run with
  | refl => exact .refl _
  | @step m _ _ _ hs ok _ ih =>
    rw [← gasBound_resolve cd code m]
    exact .step ((step_resolve cd code m).trans hs) (by rw [access_resolve]; exact ok) ih

theorem EndsIn.resolve {cd : CallData} {code : List Opcode} {m : Machine}
    {P : Access → Prop} {g : Nat} {out : Outcome} (run : EndsIn cd code P m g out) :
    EndsIn {cd with imm := fun _ => 0} (resolveCode cd code) P m g out := by
  induction run with
  | @halt m _ hs ok =>
    rw [← gasBound_resolve cd code m]
    exact .halt ((step_resolve cd code m).trans hs) (by rw [access_resolve]; exact ok)
  | @step m _ _ _ hs ok _ ih =>
    rw [← gasBound_resolve cd code m]
    exact .step ((step_resolve cd code m).trans hs) (by rw [access_resolve]; exact ok) ih

end Machine

namespace StackRanged

variable {cd : CallData} {code : List Opcode} {m n : Machine} {g : Nat}

theorem step (h : StackRanged m.stack) (hs : m.step cd code = some (.next n)) :
    StackRanged n.stack := by
  obtain ⟨_, _, _, hx, hb⟩ := Machine.step_eq_some hs
  obtain ⟨rfl, _⟩ := Machine.bounded_next hb
  exact (Machine.exec_wf h hx).2.1

theorem reaches (h : StackRanged m.stack) (hr : Machine.Reaches cd code m g n) :
    StackRanged n.stack := by
  induction hr with
  | refl _ => exact h
  | step hs _ ih => exact ih (h.step hs)

theorem reachesIn {allowed : Access → Prop} (h : StackRanged m.stack)
    (hr : Machine.ReachesIn cd code allowed m g n) : StackRanged n.stack :=
  h.reaches hr.toReaches

end StackRanged
end Sonatina
