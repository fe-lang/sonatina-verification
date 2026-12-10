import Sonatina.EvmStructural
import Sonatina.EvmSeparation
import Sonatina.BytecodeFrame
import Sonatina.EvmLower
import Sonatina.EvmPushWord

/-!
# Verified bytecode of the EVM operations

A condition of a state of the EVM is a stack and a state of the tokens of a layout (`Assn.at`):
the state has this stack and a fixed memory, and its storage is the storage of the layout at the
state of the tokens (`holds`). `Assn.never` is the condition of no state.

* The verified points of the instructions: an opcode with no use of the storage and no address,
  from its step on the machine (`purePoint`); the `PUSH` of a word (`pushPoint`); `SLOAD` and
  `SSTORE` at a cell of the layout (`sloadPoint`, `sstorePoint`); and `REVERT` (`revertPoint`).
* The verified bytecode of each operation (`Code`): `const`, `binary`, `isZero`, `callvalue`,
  `load`, `store`, `boundTest`, `fail`, `loadIndex`, and `storeIndex`. The listing of the code
  points of each one is the code of the operation (`listing_const` and the theorems after it).

The stack of each condition has an arbitrary rest, and each stack shape has an arbitrary rest.
The two have at most 1024 entries at each code point.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for typed bytecode over interfaces. C. B. Aberlé,
"Compositional Program Verification with Polynomial Functors in Dependent Type Theory",
arXiv:2604.01303, 2026, for the pair of a plain part and its verification. P. O'Hearn,
J. Reynolds, H. Yang, "Local Reasoning about Programs that Alter Data Structures", CSL 2001,
for the storage as a separating conjunction. G. Wood, "Ethereum: A Secure Decentralised
Generalised Transaction Ledger" (the Ethereum Yellow Paper), Section 9 and Appendix H.2, for
the opcodes.
-/

set_option autoImplicit false

namespace Sonatina.VerifiedOp

open Sonatina Prelude Prelude.Container
open scoped Prelude
open Sonatina.EvmLower (plainPoints)

universe v

/-! ### Conditionals, words, and bounds -/

/-- The elimination of a conditional: a value of a family at the conditional, from a value at
the first branch when the condition holds, and a value at the second branch when the condition
does not hold. -/
def iteElim {α : Type} {c : Prop} {a b : α} (M : α → Sort v) :
    (d : Decidable c) → (c → M a) → ((c → False) → M b) → M (@ite α c d a b)
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

/-- A conditional at a condition that holds is its first branch. -/
def iteTrue {α : Type} {c : Prop} {a b : α} (d : Decidable c) (h : c) : @ite α c d a b ≡ a :=
  iteElim (fun x : α => x ≡ a) d (fun _ => .refl) (fun n => (n h).elim)

/-- A conditional at a condition that does not hold is its second branch. -/
def iteFalse {α : Type} {c : Prop} {a b : α} (d : Decidable c) (n : c → False) :
    @ite α c d a b ≡ b :=
  iteElim (fun x : α => x ≡ b) d (fun h => (n h).elim) (fun _ => .refl)

/-- A number below a modulus is its remainder. -/
def modSmall : (a b : Nat) → a < b → a % b ≡ a
  | 0, _, _ => .refl
  | _ + 1, _, h => iteFalse _ (Nat.not_le_of_gt h)

/-- A word is its reduction to a word. -/
def wrapSmall (x : Nat) (h : x < wordMod) : wrap256 x ≡ x :=
  modSmall x wordMod h

/-- The identity of `0` and a number that is equal to `0`. -/
def zeroIs : (v : Nat) → v = 0 → 0 ≡ v
  | 0, _ => .refl
  | _ + 1, h => nomatch h

/-- The next stack and memory, at a stack within the bound. -/
def boundedOk {B : Type} (b : B) (st mem : List Nat) (h : st.length ≤ 1024) :
    EvmState.bounded b st mem ≡ .inr (.inr (b, (st, mem))) :=
  iteTrue _ h

/-- A shape within the bound is the shape before the next instruction. -/
theorem nextTyped {ψ : List Entry} (h : ψ.length ≤ 1024) : Target.PostIs (Entry.next ψ) ψ :=
  iteElim (fun r : Option (Option (List Entry)) => Target.PostIs r ψ) _ (fun _ => rfl)
    (fun n => (n h).elim)

/-- The `PUSH` of a word has a type from a shape to the shape with one more word, within the
bound. -/
theorem pushTyped (v : Nat) {ψ : List Entry} (h : ψ.length + 1 ≤ 1024) :
    evmTarget.PlainTyped (pushWord v) ψ (.word :: ψ) :=
  iteElim (fun o : Opcode => evmTarget.PlainTyped o ψ (.word :: ψ)) _
    (fun _ => nextTyped (ψ := .word :: ψ) h) (fun _ => nextTyped (ψ := .word :: ψ) h)

/-- The key of an index of an array that ends within the words is a word. -/
theorem keyBelow {base len i : Nat} (hend : base + len ≤ wordMod) (hi : i < len) :
    base + i < wordMod :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) hend

/-- The base of an array with an index, which ends within the words, is a word. -/
theorem baseBelow {base len i : Nat} (hend : base + len ≤ wordMod) (hi : i < len) :
    base < wordMod :=
  Nat.lt_of_le_of_lt (Nat.le_add_right base i) (keyBelow hend hi)

/-! ### Conditions -/

/-- The code of a condition of a state. -/
inductive Assn where
  /-- The states with the stack `st`, at the state `s` of the tokens. -/
  | at (st : List Nat) (s : State EvmPart)
  /-- No state. -/
  | never

variable (L : Layout) (cd : CallData) (mem : List Nat)

/-- The condition of a code: the state has the stack of the code and the memory `mem`, and its
storage is the storage of the layout at the state of the tokens. -/
def holds : Assn → EvmState → Type
  | .at st s, x => (x.1 ≡ (st, mem)) × Layout.Holds L s x.2
  | .never, _ => Empty

variable {L mem} in
/-- A value of a family at each state with the condition of a stack and a state of the tokens,
from its values at the states with this stack and the memory `mem`. -/
def ofAt {st : List Nat} {s : State EvmPart} {M : EvmState → Type}
    (v : (q : Heap Nat Nat) → Layout.Holds L s q → M ((st, mem), q)) :
    (x : EvmState) → holds L mem (.at st s) x → M x :=
  fun x h => Identity.transport (fun y : List Nat × List Nat => M (y, x.2)) h.1.symm (v x.2 h.2)

variable (Stop : EvmStop → Type) (specOf : EvmLabel → Assn) (addr : EvmLabel → Nat)

/-- Verified bytecode of the EVM with no label, between two pairs of a stack shape and a
condition. -/
abbrev Code (ψ₁ : List Entry) (P : Assn) (ψ₂ : List Entry) (Q : Assn) : Type :=
  VerifiedBytecode (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd) (holds L mem) specOf
    Stop (ψ₁, P) (ψ₂, Q) ⟨[], []⟩

/-- The condition at the step of an opcode: the condition `Q` at a next state, and `Stop` at a
stop. -/
abbrev StepPost (Q : Assn) : EvmStop ⊕ (Option Nat × EvmState) → Type :=
  VerifiedPoint.PlainPost (holds L mem) Stop (evmSemantics cd).stuck Q

/-! ### The steps of the opcodes -/

/-- The step of an opcode with no use of the storage, from its step on the machine to a next
configuration with a stack within the bound. -/
def pureStepOk {o : Opcode} {st st' : List Nat}
    (run : Machine.exec cd [] ⟨0, st, mem, fun _ => 0⟩ o ≡
      some (.next ⟨1, st', mem, fun _ => 0⟩))
    (hb : st'.length ≤ 1024) :
    EvmState.pureStep cd o (st, mem) ≡ .inr (.inr (none, (st', mem))) :=
  Identity.cong
    (fun r : Option Step =>
      (match r with
        | none => .inl .fault
        | some (.next m) => .inr (.inr (none, (m.stack, m.memory)))
        | some (.returned d _) => .inr (.inl d)
        | some .reverted => .inl .stop : EvmState.Pure (Option Nat)))
    ((Identity.cong (fun r : Option Step => r.bind Machine.bounded) run).trans (iteTrue _ hb))

/-- The condition of a stack and a state of the tokens at a next state with this stack within
the bound, at a storage with the storage of the layout. -/
def nextOk {st : List Nat} {s : State EvmPart} (hb : st.length ≤ 1024) (q : Heap Nat Nat)
    (layout : Layout.Holds L s q) :
    StepPost L cd mem Stop (.at st s) (keepResource q (EvmState.bounded none st mem)) :=
  Identity.transport
    (fun y : EvmState.Pure (Option Nat) => StepPost L cd mem Stop (.at st s) (keepResource q y))
    (boundedOk none st mem hb).symm (Identity.refl, layout)

/-- The condition at the step of an opcode with no use of the storage and no address: the next
stack of its step on the machine, at the same state of the tokens. -/
def pureOk {o : Opcode} {st st' : List Nat} {s : State EvmPart} (kind : o.kind ≡ .other)
    (run : Machine.exec cd [] ⟨0, st, mem, fun _ => 0⟩ o ≡
      some (.next ⟨1, st', mem, fun _ => 0⟩))
    (hb : st'.length ≤ 1024) :
    (x : EvmState) → holds L mem (.at st s) x →
      StepPost L cd mem Stop (.at st' s) ((evmSemantics cd).plain o x) :=
  ofAt
    (M := fun x : EvmState => StepPost L cd mem Stop (.at st' s) ((evmSemantics cd).plain o x))
    (fun q layout =>
      Identity.transport
        (fun u : OpcodeKind =>
          StepPost L cd mem Stop (.at st' s) (EvmState.stepOf cd o u ((st, mem), q)))
        kind.symm
        (Identity.transport
          (fun y : EvmState.Pure (Option Nat) =>
            StepPost L cd mem Stop (.at st' s) (keepResource q y))
          (pureStepOk cd mem run hb).symm (Identity.refl, layout)))

/-- The condition at the step of `SLOAD` at a cell of the layout: the word of the cell on the
stack, at the same state of the tokens. -/
def sloadOk (c : Layout.Access L) {rest : List Nat} {s : State EvmPart}
    (hb : rest.length + 1 ≤ 1024) :
    (x : EvmState) → holds L mem (.at (c.key :: rest) s) x →
      StepPost L cd mem Stop (.at (c.word s :: rest) s) ((evmSemantics cd).plain .sload x) :=
  ofAt
    (M := fun x : EvmState =>
      StepPost L cd mem Stop (.at (c.word s :: rest) s) ((evmSemantics cd).plain .sload x))
    (fun _ layout =>
      EvmState.loadStepOk (H := Layout.Holds L s)
        (M := StepPost L cd mem Stop (.at (c.word s :: rest) s)) mem c.key rest (c.load layout)
        (fun q layout' => nextOk L cd mem Stop (st := c.word s :: rest) hb q layout'))

/-- The condition at the step of `SSTORE` of a word at a cell of the layout: the state of the
tokens with the write of the cell. -/
def sstoreOk (c : Layout.Access L) (v : Nat) {rest : List Nat} {s : State EvmPart}
    (hb : rest.length ≤ 1024) :
    (x : EvmState) → holds L mem (.at (c.key :: v :: rest) s) x →
      StepPost L cd mem Stop (.at rest (c.write s v)) ((evmSemantics cd).plain .sstore x) :=
  ofAt
    (M := fun x : EvmState =>
      StepPost L cd mem Stop (.at rest (c.write s v)) ((evmSemantics cd).plain .sstore x))
    (fun _ layout =>
      EvmState.storeStepOk (H := Layout.Holds L (c.write s v))
        (M := StepPost L cd mem Stop (.at rest (c.write s v))) mem c.key v rest
        (c.store v layout) (fun q layout' => nextOk L cd mem Stop hb q layout'))

/-- The condition at the step of `REVERT` with the length `0`: the condition of the stop of a
revert. -/
def revertOk (stopped : Stop (.inl .stop)) {a : Nat} {rest : List Nat} {s : State EvmPart} :
    (x : EvmState) → holds L mem (.at (a :: 0 :: rest) s) x →
      StepPost L cd mem Stop .never ((evmSemantics cd).plain .revert x) :=
  ofAt
    (M := fun x : EvmState =>
      StepPost L cd mem Stop .never ((evmSemantics cd).plain .revert x))
    (fun _ _ => stopped)

/-! ### The steps of `PUSH` and `ADD` on the machine -/

/-- The identity of the word that a `PUSH` of the least width puts on the stack and the value,
for a value below `wordMod`: the value is below the power of `256` of the width. -/
def pushedWord (v : Nat) (h : v < wordMod) : v % 256 ^ (byteWidth 31 v % 32 + 1) ≡ v :=
  modSmall v _ (lt_pow_pushWidth v h)

/-- The `PUSH` of a word has no use of the storage and no address. -/
def pushKind (v : Nat) : (pushWord v).kind ≡ .other :=
  iteElim (fun o : Opcode => o.kind ≡ .other) _ (fun _ => .refl) (fun _ => .refl)

/-- The step of the `PUSH` of a word on the machine: the word on the stack. -/
def pushRun (v : Nat) (hv : v < wordMod) (rest : List Nat) :
    Machine.exec cd [] ⟨0, rest, mem, fun _ => 0⟩ (pushWord v) ≡
      some (.next ⟨1, v :: rest, mem, fun _ => 0⟩) :=
  iteElim
    (fun o : Opcode =>
      Machine.exec cd [] ⟨0, rest, mem, fun _ => 0⟩ o ≡
        some (.next ⟨1, v :: rest, mem, fun _ => 0⟩))
    _
    (fun zero =>
      Identity.cong (fun w : Nat => some (Step.next ⟨1, w :: rest, mem, fun _ => 0⟩))
        (zeroIs v zero))
    (fun _ =>
      Identity.cong (fun w : Nat => some (Step.next ⟨1, w :: rest, mem, fun _ => 0⟩))
        (pushedWord v hv))

/-- The step of `ADD` on the machine at two words with a sum below the modulus: the sum on the
stack. -/
def addRun (a b : Nat) (rest : List Nat) (h : a + b < wordMod) :
    Machine.exec cd [] ⟨0, a :: b :: rest, mem, fun _ => 0⟩ .add ≡
      some (.next ⟨1, (a + b) :: rest, mem, fun _ => 0⟩) :=
  Identity.cong (fun w : Nat => some (Step.next ⟨1, w :: rest, mem, fun _ => 0⟩))
    (wrapSmall (a + b) h)

/-! ### The verified points of the instructions -/

/-- The verified point of an opcode with no use of the storage and no address: from a stack to
the next stack of its step on the machine, at the same state of the tokens. -/
def purePoint (o : Opcode) {st st' : List Nat} {s : State EvmPart} {ψ₁ ψ₂ : List Entry}
    (kind : o.kind ≡ .other)
    (run : Machine.exec cd [] ⟨0, st, mem, fun _ => 0⟩ o ≡
      some (.next ⟨1, st', mem, fun _ => 0⟩))
    (hb : st'.length ≤ 1024) (typed : evmTarget.PlainTyped o ψ₁ ψ₂) :
    VerifiedPoint (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd) (holds L mem) specOf
      Stop (ψ₁, .at st s) (ψ₂, .at st' s) ⟨[], []⟩ :=
  VerifiedPoint.plain o typed (pureOk L cd mem Stop kind run hb)

/-- The verified point of the `PUSH` of a word: the word on the stack. -/
def pushPoint (v : Nat) (hv : v < wordMod) {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (hb : rest.length + 1 ≤ 1024) (hψ : ψ.length + 1 ≤ 1024) :
    VerifiedPoint (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd) (holds L mem) specOf
      Stop (ψ, .at rest s) (.word :: ψ, .at (v :: rest) s) ⟨[], []⟩ :=
  purePoint L cd mem Stop specOf addr (pushWord v) (pushKind v)
    (pushRun cd mem v hv rest) hb (pushTyped v hψ)

/-- The verified point of `SLOAD` at a cell of the layout: the word of the cell in the place of
its key on the stack. -/
def sloadPoint (c : Layout.Access L) {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (hb : rest.length + 1 ≤ 1024) :
    VerifiedPoint (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd) (holds L mem) specOf
      Stop (.word :: ψ, .at (c.key :: rest) s) (.word :: ψ, .at (c.word s :: rest) s) ⟨[], []⟩ :=
  VerifiedPoint.plain .sload rfl (sloadOk L cd mem Stop c hb)

/-- The verified point of `SSTORE` of the word `v` at a cell of the layout: the state of the
tokens with the write of the cell. -/
def sstorePoint (c : Layout.Access L) (v : Nat) {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (hb : rest.length ≤ 1024) :
    VerifiedPoint (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd) (holds L mem) specOf
      Stop (.word :: .word :: ψ, .at (c.key :: v :: rest) s) (ψ, .at rest (c.write s v))
      ⟨[], []⟩ :=
  VerifiedPoint.plain .sstore rfl (sstoreOk L cd mem Stop c v hb)

/-- The verified point of `REVERT` with the length `0`: the run stops with a revert, and no
state is after it. The shape `ψ₂` after it is arbitrary. -/
def revertPoint (stopped : Stop (.inl .stop)) {a : Nat} {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (ψ₂ : List Entry) :
    VerifiedPoint (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd) (holds L mem) specOf
      Stop (.word :: .word :: ψ, .at (a :: 0 :: rest) s) (ψ₂, .never) ⟨[], []⟩ :=
  VerifiedPoint.plain .revert trivial (revertOk L cd mem Stop stopped)

/-! ### The verified bytecode of the operations -/

/-- The verified bytecode of a constant: the `PUSH` of its word. -/
def const (v : Nat) (hv : v < wordMod) {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (hb : rest.length + 1 ≤ 1024) (hψ : ψ.length + 1 ≤ 1024) :
    Code L cd mem Stop specOf addr ψ (.at rest s) (.word :: ψ) (.at (v :: rest) s) :=
  IStar.single (pushPoint L cd mem Stop specOf addr v hv hb hψ)

/-- The verified bytecode of an opcode from two words to the word of the function `f`. -/
def binary (op : Opcode) (f : Nat → Nat → Nat) {a b : Nat} {rest : List Nat}
    {s : State EvmPart} {ψ : List Entry} (kind : op.kind ≡ .other)
    (run : Machine.exec cd [] ⟨0, a :: b :: rest, mem, fun _ => 0⟩ op ≡
      some (.next ⟨1, f a b :: rest, mem, fun _ => 0⟩))
    (typed : evmTarget.PlainTyped op (.word :: .word :: ψ) (.word :: ψ))
    (hb : rest.length + 1 ≤ 1024) :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at (f a b :: rest) s) :=
  IStar.single (purePoint L cd mem Stop specOf addr op kind run hb typed)

section Binary

variable {a b : Nat} {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
  (hb : rest.length + 1 ≤ 1024)

/-- `ADD` is the sum of two words as a word. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at (wrap256 (a + b) :: rest) s) :=
  binary L cd mem Stop specOf addr .add (fun a b => wrap256 (a + b)) .refl .refl rfl hb

/-- `MUL` is the product of two words as a word. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at (wrap256 (a * b) :: rest) s) :=
  binary L cd mem Stop specOf addr .mul (fun a b => wrap256 (a * b)) .refl .refl rfl hb

/-- `SUB` is the difference of two words as a word. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at (wrap256 (a + wordMod - b) :: rest) s) :=
  binary L cd mem Stop specOf addr .sub (fun a b => wrap256 (a + wordMod - b)) .refl .refl rfl hb

/-- `DIV` is the quotient of two words. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at (a / b :: rest) s) :=
  binary L cd mem Stop specOf addr .div (fun a b => a / b) .refl .refl rfl hb

/-- `MOD` is the remainder of two words, and `0` at the divisor `0`. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at ((if b = 0 then 0 else a % b) :: rest) s) :=
  binary L cd mem Stop specOf addr .mod (fun a b => if b = 0 then 0 else a % b) .refl .refl rfl
    hb

/-- `LT` is the flag of the first word below the second word. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at ((if a < b then 1 else 0) :: rest) s) :=
  binary L cd mem Stop specOf addr .lt (fun a b => if a < b then 1 else 0) .refl .refl rfl hb

/-- `GT` is the flag of the second word below the first word. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at ((if b < a then 1 else 0) :: rest) s) :=
  binary L cd mem Stop specOf addr .gt (fun a b => if b < a then 1 else 0) .refl .refl rfl hb

/-- `EQ` is the flag of two equal words. -/
example :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (a :: b :: rest) s) (.word :: ψ)
      (.at ((if a = b then 1 else 0) :: rest) s) :=
  binary L cd mem Stop specOf addr .eq (fun a b => if a = b then 1 else 0) .refl .refl rfl hb

end Binary

/-- The verified bytecode of `ISZERO`: the flag of the word `0`. -/
def isZero {a : Nat} {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (hb : rest.length + 1 ≤ 1024) :
    Code L cd mem Stop specOf addr (.word :: ψ) (.at (a :: rest) s) (.word :: ψ)
      (.at ((if a = 0 then 1 else 0) :: rest) s) :=
  IStar.single (purePoint L cd mem Stop specOf addr .iszero .refl .refl hb rfl)

/-- The verified bytecode of `CALLVALUE`: the value of the call as a word on the stack. -/
def callvalue {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (hb : rest.length + 1 ≤ 1024) (hψ : ψ.length + 1 ≤ 1024) :
    Code L cd mem Stop specOf addr ψ (.at rest s) (.word :: ψ)
      (.at (wrap256 cd.callvalue :: rest) s) :=
  IStar.single
    (purePoint L cd mem Stop specOf addr .callvalue .refl .refl hb
      (nextTyped (ψ := .word :: ψ) hψ))

/-- The verified bytecode of the read of a cell of the layout: the `PUSH` of its key and
`SLOAD`. The word of the cell is on the stack. -/
def load (c : Layout.Access L) (hk : c.key < wordMod) {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (hb : rest.length + 1 ≤ 1024) (hψ : ψ.length + 1 ≤ 1024) :
    Code L cd mem Stop specOf addr ψ (.at rest s) (.word :: ψ) (.at (c.word s :: rest) s) :=
  .cons (pushPoint L cd mem Stop specOf addr c.key hk hb hψ) (PRSA.idLeft _)
    (IStar.single (sloadPoint L cd mem Stop specOf addr c hb))

/-- The verified bytecode of the write of the word `v` at a cell of the layout: the `PUSH` of
its key and `SSTORE`. The state of the tokens has the write of the cell. -/
def store (c : Layout.Access L) (v : Nat) (hk : c.key < wordMod) {rest : List Nat}
    {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 2 ≤ 1024)
    (hψ : ψ.length + 2 ≤ 1024) :
    Code L cd mem Stop specOf addr (.word :: ψ) (.at (v :: rest) s) ψ (.at rest (c.write s v)) :=
  .cons (pushPoint L cd mem Stop specOf addr c.key hk hb hψ) (PRSA.idLeft _)
    (IStar.single
      (sstorePoint L cd mem Stop specOf addr c v (Nat.le_of_succ_le (Nat.le_of_succ_le hb))))

/-- The verified bytecode of the test of an index below `len`: `DUP1`, the `PUSH` of `len`, and
`GT`. The flag of the test is on the stack, above the index. -/
def boundTest (len i : Nat) (hlen : len < wordMod) {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (hb : rest.length + 3 ≤ 1024) (hψ : ψ.length + 3 ≤ 1024) :
    Code L cd mem Stop specOf addr (.word :: ψ) (.at (i :: rest) s) (.word :: .word :: ψ)
      (.at ((if i < len then 1 else 0) :: i :: rest) s) :=
  .cons
    (purePoint L cd mem Stop specOf addr (.dup ⟨0, by decide⟩) .refl .refl
      (Nat.le_of_succ_le hb) (nextTyped (ψ := .word :: .word :: ψ) (Nat.le_of_succ_le hψ)))
    (PRSA.idLeft _)
    (.cons (pushPoint L cd mem Stop specOf addr len hlen hb hψ) (PRSA.idLeft _)
      (IStar.single
        (purePoint L cd mem Stop specOf addr .gt .refl .refl (Nat.le_of_succ_le hb) rfl)))

/-- The verified bytecode of a revert: two `PUSH0` and `REVERT`. The run stops with a revert,
and no state is after it. The shape `ψ₂` after it is arbitrary. -/
def fail (stopped : Stop (.inl .stop)) {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (ψ₂ : List Entry) (hb : rest.length + 2 ≤ 1024) (hψ : ψ.length + 2 ≤ 1024) :
    Code L cd mem Stop specOf addr ψ (.at rest s) ψ₂ .never :=
  .cons
    (purePoint L cd mem Stop specOf addr .push0 .refl .refl (Nat.le_of_succ_le hb)
      (nextTyped (ψ := .word :: ψ) (Nat.le_of_succ_le hψ)))
    (PRSA.idLeft _)
    (.cons
      (purePoint L cd mem Stop specOf addr .push0 .refl .refl hb
        (nextTyped (ψ := .word :: .word :: ψ) hψ))
      (PRSA.idLeft _) (IStar.single (revertPoint L cd mem Stop specOf addr stopped ψ₂)))

/-- The verified bytecode of the read of an index of an array of the layout, on a stack with
the index on top: the `PUSH` of the base, `ADD`, and `SLOAD`. The word at the index is on the
stack. -/
def loadIndex (base len i : Nat) (a : Elem (base, len) L.arrays)
    (e : Elem i (Layout.indices len)) (hend : base + len ≤ wordMod) (hi : i < len)
    {rest : List Nat} {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 2 ≤ 1024)
    (hψ : ψ.length + 2 ≤ 1024) :
    Code L cd mem Stop specOf addr (.word :: ψ) (.at (i :: rest) s) (.word :: ψ)
      (.at (s (.array base len) i :: rest) s) :=
  .cons (pushPoint L cd mem Stop specOf addr base (baseBelow hend hi) hb hψ)
    (PRSA.idLeft _)
    (.cons
      (purePoint L cd mem Stop specOf addr .add .refl
        (addRun cd mem base i rest (keyBelow hend hi)) (Nat.le_of_succ_le hb) rfl)
      (PRSA.idLeft _)
      (IStar.single
        (sloadPoint L cd mem Stop specOf addr (.index base len a i e) (Nat.le_of_succ_le hb))))

/-- The verified bytecode of the write of the word `v` at an index of an array of the layout,
on a stack with the index on top of the word: the `PUSH` of the base, `ADD`, and `SSTORE`. The
state of the tokens has the write of the index. -/
def storeIndex (base len i v : Nat) (a : Elem (base, len) L.arrays)
    (e : Elem i (Layout.indices len)) (hend : base + len ≤ wordMod) (hi : i < len)
    {rest : List Nat} {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 3 ≤ 1024)
    (hψ : ψ.length + 3 ≤ 1024) :
    Code L cd mem Stop specOf addr (.word :: .word :: ψ) (.at (i :: v :: rest) s) ψ
      (.at rest (s.set (.array base len) (setIndex (s (.array base len)) i v))) :=
  .cons (pushPoint L cd mem Stop specOf addr base (baseBelow hend hi) hb hψ)
    (PRSA.idLeft _)
    (.cons
      (purePoint L cd mem Stop specOf addr .add .refl
        (addRun cd mem base i (v :: rest) (keyBelow hend hi)) (Nat.le_of_succ_le hb) rfl)
      (PRSA.idLeft _)
      (IStar.single
        (sstorePoint L cd mem Stop specOf addr (.index base len a i e) v
          (Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_of_succ_le hb))))))

/-! ### The listings of the operations -/

/-- The listing of a constant is the `PUSH` of its word. -/
theorem listing_const (v : Nat) (hv : v < wordMod) {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (hb : rest.length + 1 ≤ 1024) (hψ : ψ.length + 1 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (const L cd mem Stop specOf addr v hv (rest := rest) (s := s) hb hψ)) =
      [.plain (pushWord v)] :=
  rfl

/-- The listing of an opcode of two words is the opcode. -/
theorem listing_binary (op : Opcode) (f : Nat → Nat → Nat) {a b : Nat} {rest : List Nat}
    {s : State EvmPart} {ψ : List Entry} (kind : op.kind ≡ .other)
    (run : Machine.exec cd [] ⟨0, a :: b :: rest, mem, fun _ => 0⟩ op ≡
      some (.next ⟨1, f a b :: rest, mem, fun _ => 0⟩))
    (typed : evmTarget.PlainTyped op (.word :: .word :: ψ) (.word :: ψ))
    (hb : rest.length + 1 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (binary L cd mem Stop specOf addr op f (s := s) kind run typed hb)) =
      [.plain op] :=
  rfl

/-- The listing of the test of the word `0` is `ISZERO`. -/
theorem listing_isZero {a : Nat} {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (hb : rest.length + 1 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (isZero L cd mem Stop specOf addr (a := a) (s := s) (ψ := ψ) hb)) =
      [.plain .iszero] :=
  rfl

/-- The listing of the value of the call is `CALLVALUE`. -/
theorem listing_callvalue {rest : List Nat} {s : State EvmPart} {ψ : List Entry}
    (hb : rest.length + 1 ≤ 1024) (hψ : ψ.length + 1 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain (callvalue L cd mem Stop specOf addr (s := s) hb hψ)) =
      [.plain .callvalue] :=
  rfl

/-- The listing of the read of a cell is the `PUSH` of its key and `SLOAD`. -/
theorem listing_load (c : Layout.Access L) (hk : c.key < wordMod) {rest : List Nat}
    {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 1 ≤ 1024)
    (hψ : ψ.length + 1 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (load L cd mem Stop specOf addr c hk (s := s) hb hψ)) =
      plainPoints [pushWord c.key, .sload] :=
  rfl

/-- The listing of the write of a cell is the `PUSH` of its key and `SSTORE`. -/
theorem listing_store (c : Layout.Access L) (v : Nat) (hk : c.key < wordMod) {rest : List Nat}
    {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 2 ≤ 1024)
    (hψ : ψ.length + 2 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (store L cd mem Stop specOf addr c v hk (s := s) hb hψ)) =
      plainPoints [pushWord c.key, .sstore] :=
  rfl

/-- The listing of the test of an index is `DUP1`, the `PUSH` of the length, and `GT`. -/
theorem listing_boundTest (len i : Nat) (hlen : len < wordMod) {rest : List Nat}
    {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 3 ≤ 1024)
    (hψ : ψ.length + 3 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (boundTest L cd mem Stop specOf addr len i hlen (s := s) hb hψ)) =
      plainPoints [.dup ⟨0, by decide⟩, pushWord len, .gt] :=
  rfl

/-- The listing of a revert is two `PUSH0` and `REVERT`. -/
theorem listing_fail (stopped : Stop (.inl .stop)) {rest : List Nat} {s : State EvmPart}
    {ψ : List Entry} (ψ₂ : List Entry) (hb : rest.length + 2 ≤ 1024)
    (hψ : ψ.length + 2 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (fail L cd mem Stop specOf addr stopped (s := s) ψ₂ hb hψ)) =
      plainPoints [.push0, .push0, .revert] :=
  rfl

/-- The listing of the read of an index of an array is the `PUSH` of the base, `ADD`, and
`SLOAD`. -/
theorem listing_loadIndex (base len i : Nat) (a : Elem (base, len) L.arrays)
    (e : Elem i (Layout.indices len)) (hend : base + len ≤ wordMod) (hi : i < len)
    {rest : List Nat} {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 2 ≤ 1024)
    (hψ : ψ.length + 2 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (loadIndex L cd mem Stop specOf addr base len i a e hend hi (s := s) hb
            hψ)) =
      plainPoints [pushWord base, .add, .sload] :=
  rfl

/-- The listing of the write of an index of an array is the `PUSH` of the base, `ADD`, and
`SSTORE`. -/
theorem listing_storeIndex (base len i v : Nat) (a : Elem (base, len) L.arrays)
    (e : Elem i (Layout.indices len)) (hend : base + len ≤ wordMod) (hi : i < len)
    {rest : List Nat} {s : State EvmPart} {ψ : List Entry} (hb : rest.length + 3 ≤ 1024)
    (hψ : ψ.length + 3 ≤ 1024) :
    Bytecode.listing
        (VerifiedBytecode.plain
          (storeIndex L cd mem Stop specOf addr base len i v a e hend hi (s := s) hb
            hψ)) =
      plainPoints [pushWord base, .add, .sstore] :=
  rfl

end Sonatina.VerifiedOp

