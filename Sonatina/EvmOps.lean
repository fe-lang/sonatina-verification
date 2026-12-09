import Sonatina.Control
import Sonatina.Word

/-!
# The operation signature of the EVM

`evmSig` is a signature of operations on 256-bit words for the Layer 1 and Layer 2 code of a
contract. Its effect tokens are parts of the storage of the contract and the exit of the run:

- `EvmEff.slot k` is the storage slot `k`, with one word;
- `EvmEff.array base len` is the `len` slots from `base`, with a word at each index;
- `EvmEff.exit` is the token of each operation that can stop the run.

Two operations on different tokens have no order in a Layer 1 region.

`evmOpSem cv` is the semantics of the operations in a call with the value `cv`. A word is a
natural number, and an operation on words below `2^256` gives words below `2^256`.

- The arithmetic of `add`, `sub`, and `mul` is modulo `2^256`. `div` and `mod` give `0` at the
  divisor `0`, and the comparisons give `1` or `0`.
- `callvalue` gives the value of the call, and reads no token.
- `sload k` and `sstore k` read and write a slot.
- `aload base len` and `astore base len` read and write the index of an array, and stop the
  run at an index that is not below `len`.
- `assertNonZero` stops the run at the word `0`.

The semantics is lawful (`evmOpSem_lawful`), has a result or a stop on typed inputs
(`evmOpSem_progress`), and gives the number of outputs of the signature (`evmOpSem_outArity`).
-/

set_option autoImplicit false

namespace Sonatina

/-- The value types: the 256-bit word. -/
inductive EvmTy where
  | word
  deriving DecidableEq, Repr

/-- The effect tokens: a storage slot, an array of storage slots, and the exit of the run. -/
inductive EvmEff where
  | slot (k : Nat)
  | array (base len : Nat)
  | exit
  deriving DecidableEq, Repr

/-- The operations. -/
inductive EvmOp where
  | const (n : Nat)
  | add
  | sub
  | mul
  | div
  | mod
  | eq
  | lt
  | gt
  | isZero
  | callvalue
  | sload (k : Nat)
  | sstore (k : Nat)
  | aload (base len : Nat)
  | astore (base len : Nat)
  | assertNonZero
  deriving DecidableEq, Repr

/-- The signature of the operations. -/
def evmSig : Signature EvmTy EvmEff where
  Op := EvmOp
  inVals
    | .const _ => []
    | .add => [.word, .word]
    | .sub => [.word, .word]
    | .mul => [.word, .word]
    | .div => [.word, .word]
    | .mod => [.word, .word]
    | .eq => [.word, .word]
    | .lt => [.word, .word]
    | .gt => [.word, .word]
    | .isZero => [.word]
    | .callvalue => []
    | .sload _ => []
    | .sstore _ => [.word]
    | .aload _ _ => [.word]
    | .astore _ _ => [.word, .word]
    | .assertNonZero => [.word]
  outVals
    | .const _ => [.word]
    | .add => [.word]
    | .sub => [.word]
    | .mul => [.word]
    | .div => [.word]
    | .mod => [.word]
    | .eq => [.word]
    | .lt => [.word]
    | .gt => [.word]
    | .isZero => [.word]
    | .callvalue => [.word]
    | .sload _ => [.word]
    | .sstore _ => []
    | .aload _ _ => [.word]
    | .astore _ _ => []
    | .assertNonZero => []
  effects
    | .const _ => []
    | .add => []
    | .sub => []
    | .mul => []
    | .div => []
    | .mod => []
    | .eq => []
    | .lt => []
    | .gt => []
    | .isZero => []
    | .callvalue => []
    | .sload k => [.slot k]
    | .sstore k => [.slot k]
    | .aload base len => [.array base len, .exit]
    | .astore base len => [.array base len, .exit]
    | .assertNonZero => [.exit]

instance : DecidableEq evmSig.Op := inferInstanceAs (DecidableEq EvmOp)

/-- The values of a type: a word is a natural number. -/
abbrev EvmVal : EvmTy → Type
  | .word => Nat

/-- The part of the state at a token: the word of a slot, the words of an array by index, and
no data at the exit. -/
abbrev EvmPart : EvmEff → Type
  | .slot _ => Nat
  | .array _ _ => Nat → Nat
  | .exit => Unit

/-- A word as a tagged value. -/
def word (n : Nat) : Tagged EvmVal := ⟨.word, n⟩

/-- The flag of a word: a word that is not `0` is true. -/
def evmAsBool : Tagged EvmVal → Option Bool
  | ⟨.word, n⟩ => some (n != 0)

/-- The number of a tagged value. -/
def wordOf : Tagged EvmVal → Nat
  | ⟨.word, n⟩ => n

/-- An empty list of arguments. -/
def args0 : List (Tagged EvmVal) → Option Unit
  | [] => some ()
  | _ :: _ => none

/-- The number of a list of one argument. -/
def args1 : List (Tagged EvmVal) → Option Nat
  | [] => none
  | x :: rest =>
      match rest with
      | [] => some (wordOf x)
      | _ :: _ => none

/-- The numbers of a list of two arguments. -/
def args2 : List (Tagged EvmVal) → Option (Nat × Nat)
  | [] => none
  | x :: rest =>
      match rest with
      | [] => none
      | y :: rest' =>
          match rest' with
          | [] => some (wordOf x, wordOf y)
          | _ :: _ => none

/-- The word of a part that is a slot. -/
def slotPart : (e : EvmEff) × EvmPart e → Option Nat
  | ⟨.slot _, v⟩ => some v
  | ⟨.array _ _, _⟩ => none
  | ⟨.exit, _⟩ => none

/-- The words of a part that is an array. -/
def arrayPart : (e : EvmEff) × EvmPart e → Option (Nat → Nat)
  | ⟨.slot _, _⟩ => none
  | ⟨.array _ _, m⟩ => some m
  | ⟨.exit, _⟩ => none

/-- The word of a footprint of one slot. -/
def fpSlot : Footprint EvmPart → Option Nat
  | [] => none
  | p :: _ => slotPart p

/-- The words of a footprint that starts with an array. -/
def fpArray : Footprint EvmPart → Option (Nat → Nat)
  | [] => none
  | p :: _ => arrayPart p

/-- The result of an operation that reads no token. -/
def pureResult (n : Nat) : List (Tagged EvmVal) × Footprint EvmPart := ([word n], [])

/-- An operation on no argument. -/
def nullary (n : Nat) (args : List (Tagged EvmVal)) :
    Option (List (Tagged EvmVal) × Footprint EvmPart) :=
  (args0 args).map fun _ => pureResult n

/-- An operation on one word. -/
def unary (f : Nat → Nat) (args : List (Tagged EvmVal)) :
    Option (List (Tagged EvmVal) × Footprint EvmPart) :=
  (args1 args).map fun a => pureResult (f a)

/-- An operation on two words. -/
def binary (f : Nat → Nat → Nat) (args : List (Tagged EvmVal)) :
    Option (List (Tagged EvmVal) × Footprint EvmPart) :=
  (args2 args).map fun p => pureResult (f p.1 p.2)

/-- The words of an array with the word `v` at the index `i`. -/
def setIndex (m : Nat → Nat) (i v : Nat) : Nat → Nat :=
  fun j => if j = i then v else m j

/-- The semantics of the operations in a call with the value `cv`. -/
def evmOpSem (cv : Nat) : OpSem evmSig EvmVal EvmPart where
  eval o args fp :=
    match o with
    | .const n => nullary (wrap256 n) args
    | .add => binary (fun a b => wrap256 (a + b)) args
    | .sub => binary (fun a b => wrap256 (a + wordMod - b)) args
    | .mul => binary (fun a b => wrap256 (a * b)) args
    | .div => binary (fun a b => a / b) args
    | .mod => binary (fun a b => if b = 0 then 0 else a % b) args
    | .eq => binary (fun a b => if a = b then 1 else 0) args
    | .lt => binary (fun a b => if a < b then 1 else 0) args
    | .gt => binary (fun a b => if b < a then 1 else 0) args
    | .isZero => unary (fun a => if a = 0 then 1 else 0) args
    | .callvalue => nullary (wrap256 cv) args
    | .sload k =>
        (args0 args).bind fun _ => (fpSlot fp).map fun v => ([word v], [⟨.slot k, v⟩])
    | .sstore k =>
        (args1 args).bind fun v => (fpSlot fp).map fun _ => ([], [⟨.slot k, v⟩])
    | .aload base len =>
        (args1 args).bind fun i => (fpArray fp).bind fun m =>
          if i < len then some ([word (m i)], [⟨.array base len, m⟩, ⟨.exit, ()⟩]) else none
    | .astore base len =>
        (args2 args).bind fun p => (fpArray fp).bind fun m =>
          if p.1 < len then some ([], [⟨.array base len, setIndex m p.1 p.2⟩, ⟨.exit, ()⟩])
          else none
    | .assertNonZero =>
        (args1 args).bind fun c => if c = 0 then none else some ([], [⟨.exit, ()⟩])
  stopsOn o args fp :=
    match o with
    | .const _ => false
    | .add => false
    | .sub => false
    | .mul => false
    | .div => false
    | .mod => false
    | .eq => false
    | .lt => false
    | .gt => false
    | .isZero => false
    | .callvalue => false
    | .sload _ => false
    | .sstore _ => false
    | .aload _ len =>
        match args1 args, fpArray fp with
        | some i, some _ => decide (len ≤ i)
        | some _, none => false
        | none, _ => false
    | .astore _ len =>
        match args2 args, fpArray fp with
        | some p, some _ => decide (len ≤ p.1)
        | some _, none => false
        | none, _ => false
    | .assertNonZero =>
        match args1 args with
        | some c => decide (c = 0)
        | none => false

/-! ### Typed arguments -/

theorem typed_nil {args : List (Tagged EvmVal)} (h : TypedVals ([] : List EvmTy) args) :
    args = [] := by
  cases args with
  | nil => rfl
  | cons _ _ => exact h.elim

theorem typed_one {args : List (Tagged EvmVal)} (h : TypedVals [EvmTy.word] args) :
    ∃ a, args = [word a] := by
  cases args with
  | nil => exact h.elim
  | cons x rest =>
    obtain ⟨_, hrest⟩ := h
    obtain rfl := typed_nil hrest
    obtain ⟨ty, a⟩ := x
    cases ty
    exact ⟨a, rfl⟩

theorem typed_two {args : List (Tagged EvmVal)} (h : TypedVals [EvmTy.word, EvmTy.word] args) :
    ∃ a b, args = [word a, word b] := by
  cases args with
  | nil => exact h.elim
  | cons x rest =>
    obtain ⟨_, hrest⟩ := h
    obtain ⟨b, rfl⟩ := typed_one hrest
    obtain ⟨ty, a⟩ := x
    cases ty
    exact ⟨a, b, rfl⟩

theorem typed_words : ∀ (outs : List (Tagged EvmVal)), TypedVals (outs.map fun _ => EvmTy.word) outs
  | [] => trivial
  | ⟨.word, _⟩ :: rest => ⟨rfl, typed_words rest⟩

/-! ### The results of the operations -/

/-- The forms of a result of an operation: the outputs and the parts that it writes. -/
theorem evmOpSem_eval {cv : Nat} {o : EvmOp} {args : List (Tagged EvmVal)}
    {fp : Footprint EvmPart} {outs : List (Tagged EvmVal)} {fp' : Footprint EvmPart}
    (h : (evmOpSem cv).eval o args fp = some (outs, fp')) :
    outs.length = (evmSig.outVals o).length ∧ fp'.map Sigma.fst = evmSig.effects o := by
  have hnull : ∀ (n : Nat), nullary n args = some (outs, fp') →
      outs.length = 1 ∧ fp'.map Sigma.fst = ([] : List EvmEff) := by
    intro n hr
    unfold nullary at hr
    cases ha : args0 args with
    | none => rw [ha] at hr; cases hr
    | some u =>
      rw [ha] at hr
      injection hr with hr
      injection hr with h₁ h₂
      subst h₁
      subst h₂
      exact ⟨rfl, rfl⟩
  have hun : ∀ (f : Nat → Nat), unary f args = some (outs, fp') →
      outs.length = 1 ∧ fp'.map Sigma.fst = ([] : List EvmEff) := by
    intro f hr
    unfold unary at hr
    cases ha : args1 args with
    | none => rw [ha] at hr; cases hr
    | some u =>
      rw [ha] at hr
      injection hr with hr
      injection hr with h₁ h₂
      subst h₁
      subst h₂
      exact ⟨rfl, rfl⟩
  have hbin : ∀ (f : Nat → Nat → Nat), binary f args = some (outs, fp') →
      outs.length = 1 ∧ fp'.map Sigma.fst = ([] : List EvmEff) := by
    intro f hr
    unfold binary at hr
    cases ha : args2 args with
    | none => rw [ha] at hr; cases hr
    | some u =>
      rw [ha] at hr
      injection hr with hr
      injection hr with h₁ h₂
      subst h₁
      subst h₂
      exact ⟨rfl, rfl⟩
  cases o with
  | const n => exact hnull _ h
  | add => exact hbin (fun a b => wrap256 (a + b)) h
  | sub => exact hbin (fun a b => wrap256 (a + wordMod - b)) h
  | mul => exact hbin (fun a b => wrap256 (a * b)) h
  | div => exact hbin (fun a b => a / b) h
  | mod => exact hbin (fun a b => if b = 0 then 0 else a % b) h
  | eq => exact hbin (fun a b => if a = b then 1 else 0) h
  | lt => exact hbin (fun a b => if a < b then 1 else 0) h
  | gt => exact hbin (fun a b => if b < a then 1 else 0) h
  | isZero => exact hun (fun a => if a = 0 then 1 else 0) h
  | callvalue => exact hnull _ h
  | sload k =>
    have h' : ((args0 args).bind fun _ => (fpSlot fp).map fun v =>
        (([word v], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
        some (outs, fp') := h
    cases ha : args0 args with
    | none => rw [ha] at h'; cases h'
    | some u =>
      rw [ha] at h'
      cases hf : fpSlot fp with
      | none =>
        have h'' : (fpSlot fp).map (fun v =>
            (([word v], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
            some (outs, fp') := h'
        rw [hf] at h''
        cases h''
      | some v =>
        have h'' : (fpSlot fp).map (fun v =>
            (([word v], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
            some (outs, fp') := h'
        rw [hf] at h''
        injection h'' with h''
        injection h'' with h₁ h₂
        subst h₁
        subst h₂
        exact ⟨rfl, rfl⟩
  | sstore k =>
    have h' : ((args1 args).bind fun v => (fpSlot fp).map fun _ =>
        (([], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
        some (outs, fp') := h
    cases ha : args1 args with
    | none => rw [ha] at h'; cases h'
    | some v =>
      rw [ha] at h'
      cases hf : fpSlot fp with
      | none =>
        have h'' : (fpSlot fp).map (fun _ =>
            (([], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
            some (outs, fp') := h'
        rw [hf] at h''
        cases h''
      | some w =>
        have h'' : (fpSlot fp).map (fun _ =>
            (([], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
            some (outs, fp') := h'
        rw [hf] at h''
        injection h'' with h''
        injection h'' with h₁ h₂
        subst h₁
        subst h₂
        exact ⟨rfl, rfl⟩
  | aload base len =>
    have h' : ((args1 args).bind fun i => (fpArray fp).bind fun m =>
        if i < len then
          some (([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) :
            List (Tagged EvmVal) × Footprint EvmPart)
        else none) = some (outs, fp') := h
    cases ha : args1 args with
    | none => rw [ha] at h'; cases h'
    | some i =>
      rw [ha] at h'
      cases hf : fpArray fp with
      | none =>
        have h'' : ((fpArray fp).bind fun m =>
            if i < len then
              some (([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) :
                List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := h'
        rw [hf] at h''
        cases h''
      | some m =>
        have h'' : ((fpArray fp).bind fun m =>
            if i < len then
              some (([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) :
                List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := h'
        rw [hf] at h''
        have h₃ : (if i < len then
              some (([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) :
                List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := h''
        by_cases hi : i < len
        · rw [if_pos hi] at h₃
          injection h₃ with h₃
          injection h₃ with h₁ h₂
          subst h₁
          subst h₂
          exact ⟨rfl, rfl⟩
        · rw [if_neg hi] at h₃
          cases h₃
  | astore base len =>
    have h' : ((args2 args).bind fun p => (fpArray fp).bind fun m =>
        if p.1 < len then
          some (([], [⟨EvmEff.array base len, setIndex m p.1 p.2⟩, ⟨EvmEff.exit, ()⟩]) :
            List (Tagged EvmVal) × Footprint EvmPart)
        else none) = some (outs, fp') := h
    cases ha : args2 args with
    | none => rw [ha] at h'; cases h'
    | some p =>
      rw [ha] at h'
      cases hf : fpArray fp with
      | none =>
        have h'' : ((fpArray fp).bind fun m =>
            if p.1 < len then
              some (([], [⟨EvmEff.array base len, setIndex m p.1 p.2⟩, ⟨EvmEff.exit, ()⟩]) :
                List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := h'
        rw [hf] at h''
        cases h''
      | some m =>
        have h'' : ((fpArray fp).bind fun m =>
            if p.1 < len then
              some (([], [⟨EvmEff.array base len, setIndex m p.1 p.2⟩, ⟨EvmEff.exit, ()⟩]) :
                List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := h'
        rw [hf] at h''
        have h₃ : (if p.1 < len then
              some (([], [⟨EvmEff.array base len, setIndex m p.1 p.2⟩, ⟨EvmEff.exit, ()⟩]) :
                List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := h''
        by_cases hi : p.1 < len
        · rw [if_pos hi] at h₃
          injection h₃ with h₃
          injection h₃ with h₁ h₂
          subst h₁
          subst h₂
          exact ⟨rfl, rfl⟩
        · rw [if_neg hi] at h₃
          cases h₃
  | assertNonZero =>
    have h' : ((args1 args).bind fun c =>
        if c = 0 then none
        else some (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
        some (outs, fp') := h
    cases ha : args1 args with
    | none => rw [ha] at h'; cases h'
    | some c =>
      rw [ha] at h'
      have h₃ : (if c = 0 then none
          else some (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
          some (outs, fp') := h'
      by_cases hc : c = 0
      · rw [if_pos hc] at h₃
        cases h₃
      · rw [if_neg hc] at h₃
        injection h₃ with h₃
        injection h₃ with h₁ h₂
        subst h₁
        subst h₂
        exact ⟨rfl, rfl⟩

theorem evmOpSem_outArity (cv : Nat) : (evmOpSem cv).OutArity :=
  fun _ _ _ _ _ h => (evmOpSem_eval h).1

theorem typed_of_length {tys : List EvmTy} {outs : List (Tagged EvmVal)}
    (h : outs.length = tys.length) : TypedVals tys outs := by
  induction tys generalizing outs with
  | nil =>
    cases outs with
    | nil => trivial
    | cons _ _ => cases h
  | cons ty tys ih =>
    cases outs with
    | nil => cases h
    | cons x rest =>
      obtain ⟨tx, _⟩ := x
      cases tx
      cases ty
      exact ⟨rfl, ih (Nat.succ.inj h)⟩

theorem evmOpSem_lawful (cv : Nat) : (evmOpSem cv).Lawful where
  out_typed o args fp outs fp' _ he := typed_of_length (evmOpSem_eval he).1
  footprint_sub o args fp outs fp' he p hp := by
    rw [← (evmOpSem_eval he).2]
    exact List.mem_map_of_mem hp
  footprint_nodup o args fp outs fp' he := by
    rw [(evmOpSem_eval he).2]
    cases o <;> simp [evmSig]
  footprint_complete o args fp outs fp' he e heff := by
    rw [← (evmOpSem_eval he).2] at heff
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp heff
    exact ⟨p.2, hp⟩

/-- An operation on typed arguments and the parts of its tokens has a result or stops. -/
theorem evmOpSem_progress (cv : Nat) : (evmOpSem cv).Progress := by
  intro o args fp hargs hfp
  have hslot : ∀ k, fp.map Sigma.fst = [EvmEff.slot k] → ∃ v, fpSlot fp = some v := by
    intro k hk
    cases fp with
    | nil => cases hk
    | cons p rest =>
      obtain ⟨e, v⟩ := p
      injection hk with he _
      have he' : e = EvmEff.slot k := he
      subst he'
      exact ⟨v, rfl⟩
  have harr : ∀ base len, fp.map Sigma.fst = [EvmEff.array base len, EvmEff.exit] →
      ∃ m, fpArray fp = some m := by
    intro base len hk
    cases fp with
    | nil => cases hk
    | cons p rest =>
      obtain ⟨e, m⟩ := p
      injection hk with he _
      have he' : e = EvmEff.array base len := he
      subst he'
      exact ⟨m, rfl⟩
  unfold OpSem.outcome
  cases o with
  | const n =>
    obtain rfl := typed_nil hargs
    exact fun h => by cases h
  | add =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | sub =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | mul =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | div =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | mod =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | eq =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | lt =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | gt =>
    obtain ⟨a, b, rfl⟩ := typed_two hargs
    exact fun h => by cases h
  | isZero =>
    obtain ⟨a, rfl⟩ := typed_one hargs
    exact fun h => by cases h
  | callvalue =>
    obtain rfl := typed_nil hargs
    exact fun h => by cases h
  | sload k =>
    obtain rfl := typed_nil hargs
    obtain ⟨v, hv⟩ := hslot k hfp
    have he : (evmOpSem cv).eval (EvmOp.sload k) [] fp =
        some ([word v], [⟨EvmEff.slot k, v⟩]) := by
      show ((args0 []).bind fun _ => (fpSlot fp).map fun v =>
        (([word v], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) = _
      rw [hv]
      rfl
    rw [he]
    exact fun h => by cases h
  | sstore k =>
    obtain ⟨a, rfl⟩ := typed_one hargs
    obtain ⟨v, hv⟩ := hslot k hfp
    have he : (evmOpSem cv).eval (EvmOp.sstore k) [word a] fp =
        some ([], [⟨EvmEff.slot k, a⟩]) := by
      show ((args1 [word a]).bind fun v => (fpSlot fp).map fun _ =>
        (([], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) = _
      rw [hv]
      rfl
    rw [he]
    exact fun h => by cases h
  | aload base len =>
    obtain ⟨i, rfl⟩ := typed_one hargs
    obtain ⟨m, hm⟩ := harr base len hfp
    by_cases hi : i < len
    · have he : (evmOpSem cv).eval (EvmOp.aload base len) [word i] fp =
          some ([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) := by
        show ((args1 [word i]).bind fun i => (fpArray fp).bind fun m =>
          if i < len then
            some (([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) :
              List (Tagged EvmVal) × Footprint EvmPart)
          else none) = _
        rw [hm]
        show (if i < len then _ else none) = _
        rw [if_pos hi]
        rfl
      rw [he]
      exact fun h => by cases h
    · have he : (evmOpSem cv).eval (EvmOp.aload base len) [word i] fp = none := by
        show ((args1 [word i]).bind fun i => (fpArray fp).bind fun m =>
          if i < len then
            some (([word (m i)], [⟨EvmEff.array base len, m⟩, ⟨EvmEff.exit, ()⟩]) :
              List (Tagged EvmVal) × Footprint EvmPart)
          else none) = _
        rw [hm]
        show (if i < len then _ else none) = _
        rw [if_neg hi]
      have hs : (evmOpSem cv).stopsOn (EvmOp.aload base len) [word i] fp = true := by
        show (match args1 [word i], fpArray fp with
          | some i, some _ => decide (len ≤ i)
          | some _, none => false
          | none, _ => false) = true
        rw [hm]
        exact decide_eq_true (Nat.le_of_not_lt hi)
      rw [he, hs]
      exact fun h => by cases h
  | astore base len =>
    obtain ⟨i, v, rfl⟩ := typed_two hargs
    obtain ⟨m, hm⟩ := harr base len hfp
    by_cases hi : i < len
    · have he : (evmOpSem cv).eval (EvmOp.astore base len) [word i, word v] fp =
          some ([], [⟨EvmEff.array base len, setIndex m i v⟩, ⟨EvmEff.exit, ()⟩]) := by
        show ((args2 [word i, word v]).bind fun p => (fpArray fp).bind fun m =>
          if p.1 < len then
            some (([], [⟨EvmEff.array base len, setIndex m p.1 p.2⟩, ⟨EvmEff.exit, ()⟩]) :
              List (Tagged EvmVal) × Footprint EvmPart)
          else none) = _
        rw [hm]
        show (if i < len then _ else none) = _
        rw [if_pos hi]
        rfl
      rw [he]
      exact fun h => by cases h
    · have he : (evmOpSem cv).eval (EvmOp.astore base len) [word i, word v] fp = none := by
        show ((args2 [word i, word v]).bind fun p => (fpArray fp).bind fun m =>
          if p.1 < len then
            some (([], [⟨EvmEff.array base len, setIndex m p.1 p.2⟩, ⟨EvmEff.exit, ()⟩]) :
              List (Tagged EvmVal) × Footprint EvmPart)
          else none) = _
        rw [hm]
        show (if i < len then _ else none) = _
        rw [if_neg hi]
      have hs : (evmOpSem cv).stopsOn (EvmOp.astore base len) [word i, word v] fp = true := by
        show (match args2 [word i, word v], fpArray fp with
          | some p, some _ => decide (len ≤ p.1)
          | some _, none => false
          | none, _ => false) = true
        rw [hm]
        exact decide_eq_true (Nat.le_of_not_lt hi)
      rw [he, hs]
      exact fun h => by cases h
  | assertNonZero =>
    obtain ⟨c, rfl⟩ := typed_one hargs
    by_cases hc : c = 0
    · subst hc
      exact fun h => by cases h
    · have he : (evmOpSem cv).eval EvmOp.assertNonZero [word c] fp =
          some ([], [⟨EvmEff.exit, ()⟩]) := by
        show (if c = 0 then none
          else some (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) = _
        rw [if_neg hc]
      rw [he]
      exact fun h => by cases h

end Sonatina
