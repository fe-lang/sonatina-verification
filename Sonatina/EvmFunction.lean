import Sonatina.Bytecode
import Sonatina.EvmFallthrough
import Sonatina.EvmLower
import Sonatina.MiniSteleLower

/-!
# The code of a call around the code of a diagram

The machine code of a call of a contract: the code of the entry, the code of a lowered diagram,
and the code of the exit, as one closed typed bytecode. The machine code is `Bytecode.resolve`
of this bytecode in its form with no names.

The body of the bytecode is the listing of the diagram with fallthrough (`fallthrough` of
`Sonatina.EvmFallthrough`): the listing of `lowerDiagram` without each jump to the label that
the next code point binds, and without the binder after such a jump when the listing has no
other reference to its label.

## The convention of a call

The data of a call has a selector of four bytes and one word of 32 bytes for each argument:
argument `i` is the word of the data at the position `4 + 32 * i`. The code does not read the
selector. A call with data shorter than the selector and the arguments reverts. The returned
data has one word for each returned variable, from the position `0` of the memory, and a call
with no returned variable ends with `STOP`. A revert has no data. This is the layout of the
arguments and of the returned values of the type `uint256` in the Contract ABI Specification of
the Solidity documentation.

## Main definitions

* `sizeTest`, `loadArgs`, `loadVars`: the opcodes of the entry. The stack after them has the
  variables, the first variable on top: the arguments, and the word `0` for each local
  variable.
* `storeVars`, `returnOps`, `returnVars`, `revertCode`: the opcodes of the exit. `returnVars`
  has the check that each returned variable is a word of the stack in the reach of `DUP16`.
  The `PUSH` of a number in the entry and in the exit is `pushWord`: `PUSH0` for `0`, and the
  `PUSH` of the least width for each other number.
* `codePrefix`, `codeSuffix`: the listing before the code of a diagram and the listing after
  it. The prefix has the reference to `revertLabel`, and the suffix has its binder.
* `frameCode`, `wrapCode`: the closed bytecode of a closed body between the typed code of the
  entry and of the exit. The two parts of `freshLabel revertLabel` are the binder and the
  reference, and each composition is `Bytecode.append`, `Bytecode.closedThen`, or
  `Bytecode.thenClosed`. The straight-line code is `Bytecode.straight?`.
* `fallthroughBody`, `diagramBody`, `diagramBytecode`, `compileDiagram`: the closed typed form
  of a listing with fallthrough, this form for the listing of a diagram, the closed bytecode
  with no names of the whole code, and its machine code. The input case of the diagram has the
  variables of the entry, the returned variables are output words of the diagram, and the size
  of the prefix, the listing of the diagram, and the suffix is below `2 ^ 16`.
* `functionPrefix`, `functionSuffix`, `wrapFunction`, `functionBytecode`, `compileFunction`,
  `functionBytes`: the same for a function of MiniStele, with the diagram of its body. The
  output case of the diagram has the variables of the function.

## Main statements

* `returnVars_eq_some`, `dupVar_eq`: the opcodes of the exit, and the bound of each returned
  variable.
* `listing_wrapCode`: the listing of the whole bytecode is the prefix, the listing of the body,
  and the suffix.
* `wellShaped_wrapCode`: this listing has a type from the empty stack, when control comes to
  the end of the body.
* `diagramBody_eq_some`: the listing of the typed body of a diagram is the listing of the
  diagram with fallthrough.
* `compileDiagram_eq_some`, `compileFunction_eq_some`: the machine code is `assemble` of the
  prefix, the listing of the diagram with fallthrough, and the suffix; this listing binds no
  label two times and has a type from the empty stack, and the size of the prefix, the listing
  of the diagram, and the suffix is below `2 ^ 16`.
* `wrapCode_bounds`, `compileDiagram_bounds`, `compileFunction_bounds`: the stack of the entry
  and of the exit has at most 1024 words, and the number of the returned variables of a
  machine code is below `2 ^ 16` (`length_le_listingSize_codeSuffix`).
* `compileFunction_eq_bind`: the machine code of a function is `compileDiagram` of the diagram
  of its body.

## References

The operations on typed bytecode are those of A. Rouvoet, R. Krebbers, E. Visser,
"Intrinsically Typed Compilation with Nameless Labels", Proc. ACM Program. Lang. 5 (POPL),
2021: §4.4 for the binder and the reference of a fresh label, and §6.2 for the composition of
bytecode. The opcodes are those of Wood, "Ethereum: A Secure Decentralised Generalised
Transaction Ledger" (the Ethereum Yellow Paper), Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

/-! ### Results of `Option.bind` and `Option.map` -/

/-- A `bind` with a result has a first result, and the function gives the result at it. -/
private theorem eq_some_of_bind {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- A `map` with a result has a first result, and the function gives the result at it. -/
private theorem eq_some_of_map {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-! ### The shape after a listing -/

section Shape

variable {T : Target} {L : Type} [DecidableEq T.Entry] {stackOf : L → List T.Entry}

/-- The shape after a code point and a listing is the shape after the listing, from the shape
after the code point. -/
private theorem listingPost_cons {p : Point T L} {ps : List (Point T L)}
    {ψ ψ' : Option (List T.Entry)} (h : p.post stackOf ψ = some ψ') :
    listingPost stackOf (p :: ps) ψ = listingPost stackOf ps ψ' := by
  show (match p.post stackOf ψ with
    | none => none
    | some ψ₁ => listingPost stackOf ps ψ₁) = _
  rw [h]

/-- The shape after two listings in sequence. -/
private theorem listingPost_append : ∀ (a b : List (Point T L)) (ψ : Option (List T.Entry)),
    listingPost stackOf (a ++ b) ψ = (listingPost stackOf a ψ).bind (listingPost stackOf b)
  | [], _, _ => rfl
  | p :: a, b, ψ => by
    show (match p.post stackOf ψ with
      | none => none
      | some ψ₁ => listingPost stackOf (a ++ b) ψ₁) =
      (match p.post stackOf ψ with
      | none => none
      | some ψ₁ => listingPost stackOf a ψ₁).bind (listingPost stackOf b)
    cases p.post stackOf ψ with
    | none => rfl
    | some ψ₁ => exact listingPost_append a b ψ₁

/-- The shape after two listings in sequence is the shape after the second one, from the shape
after the first one. -/
private theorem listingPost_append_of {a b : List (Point T L)} {ψ ψ' : Option (List T.Entry)}
    (h : listingPost stackOf a ψ = some ψ') :
    listingPost stackOf (a ++ b) ψ = listingPost stackOf b ψ' := by
  rw [listingPost_append, h]
  rfl

/-- A listing with a type has the shape of the type after it, or control does not come to its
end. -/
private theorem listingPost_of_wellShaped {ψ₁ ψ₂ : List T.Entry} {ps : List (Point T L)}
    (h : wellShaped stackOf ψ₁ ψ₂ ps = true) :
    listingPost stackOf ps (some ψ₁) = some (some ψ₂) ∨
      listingPost stackOf ps (some ψ₁) = some none := by
  unfold wellShaped at h
  cases hp : listingPost stackOf ps (some ψ₁) with
  | none =>
    rw [hp] at h
    cases h
  | some r =>
    cases r with
    | none => exact .inr rfl
    | some ψ =>
      rw [hp] at h
      dsimp only at h
      split at h
      · next e _ => exact .inl (congrArg (fun t => some (some t)) e)
      · cases h

/-- A listing with a type whose shape after it is `none` has this type for each shape after
it. -/
private theorem wellShaped_of_post_none {ψ₁ ψ₂ : List T.Entry} {ps : List (Point T L)}
    (h : listingPost stackOf ps (some ψ₁) = some none) : wellShaped stackOf ψ₁ ψ₂ ps = true := by
  unfold wellShaped
  rw [h]

/-- Control comes to the end of a listing that ends with the binder of a label. -/
private theorem listingPost_label_end (a : List (Point T L)) (ℓ : L)
    (ψ : Option (List T.Entry)) : listingPost stackOf (a ++ [.label ℓ]) ψ ≠ some none := by
  rw [listingPost_append]
  cases listingPost stackOf a ψ with
  | none =>
    intro h
    cases h
  | some ψ₁ =>
    show listingPost stackOf [.label ℓ] ψ₁ ≠ some none
    cases ψ₁ with
    | none =>
      intro h
      cases h
    | some ψ₂ =>
      have hp : (Point.label ℓ : Point T L).post stackOf (some ψ₂) = none ∨
          (Point.label ℓ : Point T L).post stackOf (some ψ₂) = some (some ψ₂) := by
        dsimp only [Point.post]
        split
        · exact .inr rfl
        · exact .inl rfl
      show (match (Point.label ℓ : Point T L).post stackOf (some ψ₂) with
        | none => none
        | some ψ' => listingPost stackOf [] ψ') ≠ some none
      rcases hp with hp | hp <;> rw [hp] <;> intro h <;> cases h

/-- The shape after the listing of straight-line code with a typed form is the shape of the
type, or control does not come to its end. -/
private theorem listingPost_straight? :
    ∀ (ops : List T.Plain) (ψ₁ ψ₂ : List T.Entry) (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩),
      Bytecode.straight? ψ₁ ψ₂ ops = some b →
      listingPost stackOf (ops.map .plain) (some ψ₁) = some (some ψ₂) ∨
        listingPost stackOf (ops.map .plain) (some ψ₁) = some none
  | [], ψ₁, ψ₂, b, h => by
    have h : IStar.empty? ψ₁ ψ₂ = some b := h
    unfold IStar.empty? at h
    split at h
    · next e _ =>
      subst e
      exact .inl rfl
    · cases h
  | p :: ops, ψ₁, ψ₂, _, h => by
    obtain ⟨x, hx, h⟩ := eq_some_of_bind h
    obtain ⟨b, hb, _⟩ := eq_some_of_map h
    rcases Target.typed?_eq_some hx with hp | ⟨hp, hn⟩
    · have hcons : listingPost stackOf ((p :: ops).map .plain) (some ψ₁) =
          listingPost stackOf (ops.map .plain) (some x.1) :=
        listingPost_cons (p := .plain p) hp
      rw [hcons]
      exact listingPost_straight? ops x.1 ψ₂ b hb
    · cases ops with
      | nil => exact .inr (listingPost_cons (p := .plain p) (ps := []) hp)
      | cons q ops => cases hn

/-- Control comes to the end of the listing of instructions with no label when control goes to
the next instruction after each of them. -/
private theorem listingPost_plain_continues :
    ∀ (ops : List T.Plain), (∀ p ∈ ops, ∀ ψ, T.plainPost p ψ ≠ some none) →
      ∀ ψ, listingPost stackOf (ops.map .plain) (some ψ) ≠ some none
  | [], _, _ => fun h => by cases h
  | p :: ops, hc, ψ => by
    show (match T.plainPost p ψ with
      | none => none
      | some ψ' => listingPost stackOf (ops.map .plain) ψ') ≠ some none
    cases hp : T.plainPost p ψ with
    | none =>
      intro h
      cases h
    | some r =>
      cases r with
      | none => exact absurd hp (hc p List.mem_cons_self ψ)
      | some ψ' =>
        exact listingPost_plain_continues ops (fun q hq => hc q (List.mem_cons_of_mem _ hq)) ψ'

/-- The shape after the listing of instructions with no label has at most `N` entries, when
the shape before it has and each instruction keeps this bound. -/
private theorem listingPost_plain_bound (N : Nat) :
    ∀ (ops : List T.Plain),
      (∀ p ∈ ops, ∀ ψ ψ', T.plainPost p ψ = some (some ψ') → ψ.length ≤ N → ψ'.length ≤ N) →
      ∀ ψ ψ', listingPost stackOf (ops.map .plain) (some ψ) = some (some ψ') →
        ψ.length ≤ N → ψ'.length ≤ N
  | [], _, _, _, h, hb => by
    cases h
    exact hb
  | p :: ops, hc, ψ, ψ', h, hb => by
    have h : (match T.plainPost p ψ with
      | none => none
      | some ψ₁ => listingPost stackOf (ops.map .plain) ψ₁) = some (some ψ') := h
    cases hp : T.plainPost p ψ with
    | none =>
      rw [hp] at h
      cases h
    | some r =>
      rw [hp] at h
      cases r with
      | none =>
        cases ops with
        | nil => cases h
        | cons q ops => cases h
      | some ψ₁ =>
        exact listingPost_plain_bound N ops (fun q hq => hc q (List.mem_cons_of_mem _ hq)) ψ₁ ψ'
          h (hc p List.mem_cons_self ψ ψ₁ hp hb)

/-- A listing with a type that starts with two instructions with no label: control goes from
the first one to the second one, and the second one has a type. -/
private theorem listingPost_two_plain {p q : T.Plain} {ps : List (Point T L)}
    {ψ : List T.Entry} {x : Option (List T.Entry)}
    (h : listingPost stackOf (.plain p :: .plain q :: ps) (some ψ) = some x) :
    ∃ ψ₁ ψ₂, T.plainPost p ψ = some (some ψ₁) ∧ T.plainPost q ψ₁ = some ψ₂ := by
  have h : (match T.plainPost p ψ with
    | none => none
    | some ψ₁ => listingPost stackOf (.plain q :: ps) ψ₁) = some x := h
  cases hp : T.plainPost p ψ with
  | none =>
    rw [hp] at h
    cases h
  | some r =>
    rw [hp] at h
    cases r with
    | none => cases h
    | some ψ₁ =>
      have h : (match T.plainPost q ψ₁ with
        | none => none
        | some ψ₂ => listingPost stackOf ps ψ₂) = some x := h
      cases hq : T.plainPost q ψ₁ with
      | none =>
        rw [hq] at h
        cases h
      | some ψ₂ => exact ⟨ψ₁, ψ₂, rfl, hq⟩

end Shape

/-! ### The opcodes of the entry -/

/-- The test of the size of the data of a call with `params` arguments. The flag on top of the
stack after it is `1` when the data is shorter than the selector and the arguments. -/
def sizeTest (params : Nat) : List Opcode :=
  [pushWord (4 + 32 * params), .calldatasize, .lt]

/-- The words of the arguments `n - 1`, …, `0` of a call, in this order: argument `i` is the
word of the data at the position `4 + 32 * i`. The first argument is on top of the stack after
the code. -/
def loadArgs : Nat → List Opcode
  | 0 => []
  | i + 1 => pushWord (4 + 32 * i) :: .calldataload :: loadArgs i

/-- The variables at the entry: the word `0` for each of the `locals` local variables, and the
arguments above them. The stack after the code has the variables, the first variable on top. -/
def loadVars (params locals : Nat) : List Opcode :=
  List.replicate locals .push0 ++ loadArgs params

/-- Store spilled call arguments `start, start + 1, ..., start + count - 1` (`start ≥ 12`) into
spill memory slots `start - 12, ...`. -/
def storeSpillArgs (start : Nat) : Nat → List Opcode
  | 0 => []
  | count + 1 =>
      pushWord (4 + 32 * start) :: .calldataload :: pushWord (32 * (start - 12)) :: .mstore ::
        storeSpillArgs (start + 1) count

/-- Entry variable loading under spill budget `K`: for `K = 0`, identical to `loadVars`; for
`K > 0`, stores spilled arguments `12 .. params - 1` into spill slots `0 .. params - 13` (spilled
locals start at `0` in fresh EVM memory) and pushes the first `min 12 (params + locals)` variables
onto the stack. -/
def loadVarsK (K params locals : Nat) : List Opcode :=
  if K = 0 then loadVars params locals
  else
    let stkP := EvmLower.minNat 12 params
    let stkL := EvmLower.minNat 12 (params + locals) - stkP
    storeSpillArgs 12 (params - 12) ++ loadVars stkP stkL

/-! ### The opcodes of the exit -/

/-- `DUP(r + 1)`, the copy of the word `r` of the stack, for `r` below 16. -/
def dupVar (r : Nat) : Opcode :=
  .dup ⟨r % 16, Nat.mod_lt r (by decide)⟩

/-- The write of the words `rets` of the stack to the memory from its word `j`: for each one,
its `DUP`, the `PUSH` of the position in the memory, and `MSTORE`. The stack after the code is
the stack before it. -/
def storeVars : Nat → List Nat → List Opcode
  | _, [] => []
  | j, r :: rs => dupVar r :: pushWord (32 * j) :: .mstore :: storeVars (j + 1) rs

/-- The exit that returns the words `rets` of the stack: their write to the memory from its
word `0`, and `RETURN` of the words of the memory. With no returned word the code is `STOP`. -/
def returnOps (rets : List Nat) : List Opcode :=
  match rets with
  | [] => [.stop]
  | _ :: _ => storeVars 0 rets ++ [pushWord (32 * rets.length), .push0, .ret]

/-- The exit that returns the variables `rets` of a stack of `outs` words. There is no code
when a variable is not a word of the stack or is not in the reach of `DUP16`. -/
def returnVars (outs : Nat) (rets : List Nat) : Option (List Opcode) :=
  if rets.all (fun r => decide (r < outs ∧ r < 16)) = true then some (returnOps rets) else none

/-- Fetch variable `r` onto the stack under spill budget `K`: `DUP(r + 1)` when `K = 0` or
`r < 12`, and `PUSH (32 * (r - 12)); MLOAD` when `K > 0` and `r ≥ 12`. -/
def fetchVarK (K r : Nat) : List Opcode :=
  if K = 0 ∨ r < 12 then [dupVar r]
  else [pushWord (32 * (r - 12)), .mload]

/-- Write the returned variables `rets` into consecutive memory slots starting at `j` under spill
budget `K`. -/
def storeVarsK (K : Nat) : Nat → List Nat → List Opcode
  | _, [] => []
  | j, r :: rs =>
      fetchVarK K r ++ [pushWord (32 * j), .mstore] ++ storeVarsK K (j + 1) rs

/-- Return opcodes under spill budget `K`: for `K = 0`, identical to `returnOps rets`; for
`K > 0`, writes returned words into `[K, K + rets.length)` (disjoint from spill slots `[0, K)`)
and executes `RETURN (32 * K) (32 * rets.length)`. -/
def returnOpsK (K : Nat) (rets : List Nat) : List Opcode :=
  if K = 0 then returnOps rets
  else
    match rets with
    | [] => [.stop]
    | _ :: _ => storeVarsK K K rets ++ [pushWord (32 * rets.length), pushWord (32 * K), .ret]

/-- Checked return opcodes under spill budget `K`: for `K = 0`, identical to `returnVars`; for
`K > 0`, permits any `r < outs` provided spilled outputs fit in `K` and return offsets fit in a
word. -/
def returnVarsK (K outs : Nat) (rets : List Nat) : Option (List Opcode) :=
  if K = 0 then returnVars outs rets
  else if rets.all (fun r => decide (r < outs)) = true ∧
      outs - EvmLower.minNat 12 outs ≤ K ∧
      32 * (K + rets.length) < wordMod then
    some (returnOpsK K rets)
  else none

/-- The revert with no data. -/
def revertCode : List Opcode :=
  [.push0, .push0, .revert]

/-- The `DUP` of a variable below 16. -/
theorem dupVar_eq {r : Nat} (h : r < 16) : dupVar r = .dup ⟨r, h⟩ := by
  unfold dupVar
  congr 2
  exact Nat.mod_eq_of_lt h

/-- The exit of `returnVars` is `returnOps`, and each returned variable is a word of the stack
in the reach of `DUP16`. -/
theorem returnVars_eq_some {outs : Nat} {rets : List Nat} {c : List Opcode}
    (h : returnVars outs rets = some c) : (∀ r ∈ rets, r < outs ∧ r < 16) ∧ c = returnOps rets := by
  unfold returnVars at h
  split at h
  · next hall =>
    cases h
    exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr), rfl⟩
  · cases h

/-- Properties of `returnVarsK K outs rets = some c` for `K > 0`. -/
theorem returnVarsK_eq_some {K outs : Nat} {rets : List Nat} {c : List Opcode}
    (h : returnVarsK K outs rets = some c) :
    c = returnOpsK K rets ∧
      (K = 0 → ∀ r ∈ rets, r < outs ∧ r < 16) ∧
      (K ≠ 0 → (∀ r ∈ rets, r < outs) ∧ outs - EvmLower.minNat 12 outs ≤ K ∧
        32 * (K + rets.length) < wordMod) := by
  unfold returnVarsK at h
  by_cases h0 : K = 0
  · subst h0
    rw [if_pos rfl] at h
    obtain ⟨hr, rfl⟩ := returnVars_eq_some h
    exact ⟨rfl, fun _ => hr, fun hne => absurd rfl hne⟩
  · rw [if_neg h0] at h
    split at h
    · next hcond =>
      cases h
      exact ⟨rfl, fun h0' => absurd h0' h0,
        fun _ => ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp hcond.1 r hr), hcond.2⟩⟩
    · cases h

/-! ### The listings around the code of a diagram -/

/-- The label of the revert of the code around a diagram, on the empty stack. -/
def revertLabel : EvmLabel :=
  (.outer 0, [])

/-- The listing before the code of a diagram: the test of the size of the data, the jump to
`revertLabel` on its flag, and the variables at the entry. -/
def codePrefix (params locals : Nat) : List (Point evmTarget EvmLabel) :=
  EvmLower.plainPoints (sizeTest params) ++
    .jump .iftrue revertLabel :: EvmLower.plainPoints (loadVars params locals)

/-- Spill-budgeted listing before the code of a diagram (`K = 0` equals `codePrefix`). -/
def codePrefixK (K params locals : Nat) : List (Point evmTarget EvmLabel) :=
  EvmLower.plainPoints (sizeTest params) ++
    .jump .iftrue revertLabel :: EvmLower.plainPoints (loadVarsK K params locals)

/-- The listing after the code of a diagram with `outs` output words: the exit that returns the
variables `rets`, the binder of `revertLabel`, and the revert. -/
def codeSuffix (outs : Nat) (rets : List Nat) : Option (List (Point evmTarget EvmLabel)) :=
  (returnVars outs rets).map fun c =>
    EvmLower.plainPoints c ++ .label revertLabel :: EvmLower.plainPoints revertCode

/-- Spill-budgeted listing after the code of a diagram (`K = 0` equals `codeSuffix`). -/
def codeSuffixK (K outs : Nat) (rets : List Nat) : Option (List (Point evmTarget EvmLabel)) :=
  (returnVarsK K outs rets).map fun c =>
    EvmLower.plainPoints c ++ .label revertLabel :: EvmLower.plainPoints revertCode

/-- The size of the listing of the write of words to the memory is at least their number. -/
private theorem length_le_listingSize_storeVars : ∀ (rets : List Nat) (j : Nat),
    rets.length ≤ listingSize (EvmLower.plainPoints (storeVars j rets))
  | [], _ => Nat.zero_le _
  | r :: rs, j => by
    have ih := length_le_listingSize_storeVars rs (j + 1)
    show rs.length + 1 ≤ ((dupVar r).width + 1) + ((pushWord (32 * j)).size +
      (Opcode.mstore.size + listingSize (EvmLower.plainPoints (storeVars (j + 1) rs))))
    omega

/-- The size of the listing of `storeVarsK` is at least `rets.length`. -/
private theorem plainPoints_append (a b : List Opcode) :
    EvmLower.plainPoints (a ++ b) = EvmLower.plainPoints a ++ EvmLower.plainPoints b :=
  List.map_append

private theorem length_le_listingSize_storeVarsK (K : Nat) : ∀ (rets : List Nat) (j : Nat),
    rets.length ≤ listingSize (EvmLower.plainPoints (storeVarsK K j rets))
  | [], _ => Nat.zero_le _
  | r :: rs, j => by
    have ih := length_le_listingSize_storeVarsK K rs (j + 1)
    change rs.length + 1 ≤
      listingSize (EvmLower.plainPoints (fetchVarK K r ++ [pushWord (32 * j), .mstore] ++
        storeVarsK K (j + 1) rs))
    rw [plainPoints_append, plainPoints_append, listingSize_append, listingSize_append]
    have hm : 1 ≤ listingSize (EvmLower.plainPoints [pushWord (32 * j), Opcode.mstore]) := by
      show 1 ≤ (pushWord (32 * j)).size + (1 + 0)
      omega
    omega

/-- The size of the suffix is at least the number of the returned variables. -/
theorem length_le_listingSize_codeSuffix {outs : Nat} {rets : List Nat}
    {s : List (Point evmTarget EvmLabel)} (h : codeSuffix outs rets = some s) :
    rets.length ≤ listingSize s := by
  obtain ⟨c, hc, rfl⟩ := eq_some_of_map h
  obtain ⟨_, rfl⟩ := returnVars_eq_some hc
  rw [listingSize_append]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  cases rets with
  | nil => exact Nat.zero_le _
  | cons r rs =>
    show (r :: rs).length ≤ listingSize (T := evmTarget) (L := EvmLabel)
      (List.map (fun o => Point.plain o)
        (storeVars 0 (r :: rs) ++ [pushWord (32 * (r :: rs).length), .push0, .ret]))
    rw [List.map_append, listingSize_append]
    exact Nat.le_trans (length_le_listingSize_storeVars (r :: rs) 0) (Nat.le_add_right _ _)

/-- The size of `codeSuffixK` is at least the number of the returned variables. -/
theorem length_le_listingSize_codeSuffixK {K outs : Nat} {rets : List Nat}
    {s : List (Point evmTarget EvmLabel)} (h : codeSuffixK K outs rets = some s) :
    rets.length ≤ listingSize s := by
  by_cases h0 : K = 0
  · subst h0
    exact length_le_listingSize_codeSuffix h
  · obtain ⟨c, hc, rfl⟩ := eq_some_of_map h
    obtain ⟨rfl, _, _⟩ := returnVarsK_eq_some hc
    rw [listingSize_append]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    unfold returnOpsK
    rw [if_neg h0]
    cases rets with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      show (r :: rs).length ≤ listingSize (T := evmTarget) (L := EvmLabel)
        (List.map (fun o => Point.plain o)
          (storeVarsK K K (r :: rs) ++ [pushWord (32 * (r :: rs).length), pushWord (32 * K), .ret]))
      rw [List.map_append, listingSize_append]
      exact Nat.le_trans (length_le_listingSize_storeVarsK K (r :: rs) K) (Nat.le_add_right _ _)

/-- The size of `loadArgs n` is at least `n`. -/
private theorem le_listingSize_loadArgs : ∀ n : Nat,
    n ≤ listingSize (EvmLower.plainPoints (loadArgs n))
  | 0 => Nat.zero_le _
  | n + 1 => by
    have ih := le_listingSize_loadArgs n
    show n + 1 ≤ (pushWord (4 + 32 * n)).size + (1 + listingSize (EvmLower.plainPoints (loadArgs n)))
    omega

/-- The size of `storeSpillArgs start count` is at least `count`. -/
private theorem le_listingSize_storeSpillArgs : ∀ (start count : Nat),
    count ≤ listingSize (EvmLower.plainPoints (storeSpillArgs start count))
  | _, 0 => Nat.zero_le _
  | start, count + 1 => by
    have ih := le_listingSize_storeSpillArgs (start + 1) count
    show count + 1 ≤ (pushWord (4 + 32 * start)).size +
      (1 + ((pushWord (32 * (start - 12))).size +
        (1 + listingSize (EvmLower.plainPoints (storeSpillArgs (start + 1) count)))))
    omega

/-- The size of `codePrefixK K params locals` is at least `params`. -/
theorem params_le_listingSize_codePrefixK (K params locals : Nat) :
    params ≤ listingSize (codePrefixK K params locals) := by
  unfold codePrefixK
  rw [listingSize_append]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  show params ≤ 4 + listingSize (EvmLower.plainPoints (loadVarsK K params locals))
  refine Nat.le_trans ?_ (Nat.le_add_left _ 4)
  unfold loadVarsK
  by_cases h0 : K = 0
  · rw [if_pos h0]
    show params ≤ listingSize (T := evmTarget) (L := EvmLabel)
      (List.map (fun o => Point.plain o) (List.replicate locals .push0 ++ loadArgs params))
    rw [List.map_append, listingSize_append]
    exact Nat.le_trans (le_listingSize_loadArgs params) (Nat.le_add_left _ _)
  · rw [if_neg h0]
    change params ≤ listingSize (EvmLower.plainPoints
      (storeSpillArgs 12 (params - 12) ++
        (List.replicate (EvmLower.minNat 12 (params + locals) - EvmLower.minNat 12 params) .push0 ++
          loadArgs (EvmLower.minNat 12 params))))
    rw [plainPoints_append, plainPoints_append, listingSize_append, listingSize_append]
    have h1 := le_listingSize_storeSpillArgs 12 (params - 12)
    have h2 := le_listingSize_loadArgs (EvmLower.minNat 12 params)
    have hsum : params ≤ (params - 12) + EvmLower.minNat 12 params := by
      unfold EvmLower.minNat
      split <;> omega
    omega

/-! ### The typed code around a body -/

/-- The type of the jump to `revertLabel` on the flag of the size test: from the stack of the
flag to the empty stack. -/
theorem iftrue_revertLabel :
    evmTarget.JumpTyped .iftrue (Prod.snd revertLabel) [Entry.word] [] :=
  rfl

/-- The closed bytecode of a closed body between typed code of the entry and of the exit. The
reference of `freshLabel revertLabel` is in the jump after the size test, and its binder is
before the revert. A composition has one step of the associativity of the interfaces for each
code point of its first bytecode, and the body is the first bytecode of one composition. -/
def frameCode {ψ ψ' : List Entry}
    (test : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [Entry.word] ⟨[], []⟩)
    (load : Bytecode (L := EvmLabel) evmTarget Prod.snd [] ψ ⟨[], []⟩)
    (body : Bytecode (L := EvmLabel) evmTarget Prod.snd ψ ψ' ⟨[], []⟩)
    (ret : Bytecode (L := EvmLabel) evmTarget Prod.snd ψ' [] ⟨[], []⟩)
    (rev : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩) :
    Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩ :=
  Bytecode.append <| (freshLabel revertLabel).comm.map
    (fun r => test.closedThen
      ((Bytecode.jump EvmJump.iftrue iftrue_revertLabel r).thenClosed load))
    (fun e => body.closedThen (ret.closedThen ((Bytecode.bind e).thenClosed rev)))

/-- The listing of `frameCode`: the listings of its parts in order, with the jump to
`revertLabel` and its binder. -/
theorem listing_frameCode {ψ ψ' : List Entry}
    (test : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [Entry.word] ⟨[], []⟩)
    (load : Bytecode (L := EvmLabel) evmTarget Prod.snd [] ψ ⟨[], []⟩)
    (body : Bytecode (L := EvmLabel) evmTarget Prod.snd ψ ψ' ⟨[], []⟩)
    (ret : Bytecode (L := EvmLabel) evmTarget Prod.snd ψ' [] ⟨[], []⟩)
    (rev : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩) :
    (frameCode test load body ret rev).listing =
      test.listing ++ .jump .iftrue revertLabel :: load.listing ++ body.listing ++
        (ret.listing ++ .label revertLabel :: rev.listing) := by
  unfold frameCode
  rw [Bytecode.listing_append]
  exact (congr
    (congrArg (· ++ ·) ((Bytecode.listing_closedThen _ _).trans
      (congrArg (test.listing ++ ·) (Bytecode.listing_thenClosed _ _))))
    ((Bytecode.listing_closedThen _ _).trans (congrArg (body.listing ++ ·)
      ((Bytecode.listing_closedThen _ _).trans
        (congrArg (ret.listing ++ ·) (Bytecode.listing_thenClosed _ _)))))).trans
    (List.append_assoc _ _ _).symm

/-- The closed bytecode of the code of a call around a closed body from the `params + locals`
variables to `outs` words: `frameCode` of the typed forms of `sizeTest`, `loadVars`,
`returnVars`, and `revertCode`. There is no bytecode when one of them has no type. -/
def wrapCode (params locals outs : Nat) (rets : List Nat)
    (body : Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words (params + locals))
      (Entry.words outs) ⟨[], []⟩) :
    Option (Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩) :=
  (Bytecode.straight? (T := evmTarget) [] [Entry.word] (sizeTest params)).bind fun test =>
    (Bytecode.straight? (T := evmTarget) [] (Entry.words (params + locals))
        (loadVars params locals)).bind fun load =>
      (returnVars outs rets).bind fun rc =>
        (Bytecode.straight? (T := evmTarget) (Entry.words outs) [] rc).bind fun ret =>
          (Bytecode.straight? (T := evmTarget) [] [] revertCode).map fun rev =>
            frameCode test load body ret rev

/-- Spill-budgeted closed bytecode of a call around a closed body from `outerStk K (params + locals)`
stack-resident input words to `outerStk K outs` stack-resident output words (`K = 0` equals
`wrapCode`). -/
def wrapCodeK (K params locals outs : Nat) (rets : List Nat)
    (body : Bytecode (L := EvmLabel) evmTarget Prod.snd
      (Entry.words (EvmLower.outerStk K (params + locals)))
      (Entry.words (EvmLower.outerStk K outs)) ⟨[], []⟩) :
    Option (Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩) :=
  (Bytecode.straight? (T := evmTarget) [] [Entry.word] (sizeTest params)).bind fun test =>
    (Bytecode.straight? (T := evmTarget) [] (Entry.words (EvmLower.outerStk K (params + locals)))
        (loadVarsK K params locals)).bind fun load =>
      (returnVarsK K outs rets).bind fun rc =>
        (Bytecode.straight? (T := evmTarget) (Entry.words (EvmLower.outerStk K outs)) [] rc).bind
          fun ret =>
            (Bytecode.straight? (T := evmTarget) [] [] revertCode).map fun rev =>
              frameCode test load body ret rev

/-! ### The types of the opcodes of the entry -/

/-- The type of the `PUSH` of a number: one more word. -/
private theorem plainPost_pushWord (v : Nat) (ψ : List Entry) :
    evmPlainPost (pushWord v) ψ = Entry.next (.word :: ψ) := by
  unfold pushWord
  split <;> rfl

/-- A type `Entry.next` of a shape is the shape itself, of at most 1024 entries. -/
private theorem next_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : Entry.next ψ = some x) : x = some ψ ∧ ψ.length ≤ 1024 := by
  unfold Entry.next at h
  split at h
  · next hb =>
    cases h
    exact ⟨rfl, hb⟩
  · cases h

/-- A shape of the type `Entry.dupAt` has one more entry. -/
private theorem dupAt_length {n : Nat} {ψ ψ₁ : List Entry}
    (h : Entry.dupAt n ψ = some (some ψ₁)) : ψ₁.length = ψ.length + 1 := by
  unfold Entry.dupAt at h
  split at h
  · cases h
  · rw [Option.some.inj (next_eq_some h).1]
    rfl

/-- Control goes to the next instruction after an opcode with the type `Entry.next`. -/
private theorem next_continues (ψ : List Entry) : Entry.next ψ ≠ some none := by
  unfold Entry.next
  split <;> intro h <;> cases h

/-- Control goes to the next instruction after an opcode with the type `Entry.unary`. -/
private theorem unary_continues (ψ : List Entry) : Entry.unary ψ ≠ some none := by
  unfold Entry.unary
  split <;> intro h <;> cases h

/-- A shape of the type `Entry.unary` has the length of the shape before it. -/
private theorem unary_length {ψ ψ' : List Entry} (h : Entry.unary ψ = some (some ψ')) :
    ψ'.length = ψ.length := by
  unfold Entry.unary at h
  split at h
  · cases h
  · next ψ₁ hpop =>
    cases h
    cases ψ with
    | nil => cases hpop
    | cons e t =>
      cases e with
      | word =>
        cases hpop
        rfl
      | ret n => cases hpop

/-- The condition of an opcode of the entry: control goes to the next instruction after it, and
a shape after it has at most 1024 entries when the shape before it has. -/
private def EntryOp (o : Opcode) : Prop :=
  ∀ ψ, evmPlainPost o ψ ≠ some none ∧
    ∀ ψ', evmPlainPost o ψ = some (some ψ') → ψ.length ≤ 1024 → ψ'.length ≤ 1024

/-- An opcode with the type of one more word is an opcode of the entry. -/
private theorem entryOp_of_next {o : Opcode}
    (h : ∀ ψ, evmPlainPost o ψ = Entry.next (.word :: ψ)) : EntryOp o := fun ψ => by
  rw [h]
  exact ⟨next_continues _,
    fun ψ' hp _ => Option.some.inj (next_eq_some hp).1 ▸ (next_eq_some hp).2⟩

/-- Each opcode of `loadArgs` is an opcode of the entry. -/
private theorem loadArgs_entryOp : ∀ (n : Nat) (o : Opcode), o ∈ loadArgs n → EntryOp o
  | 0, _, h => nomatch h
  | n + 1, o, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact entryOp_of_next (plainPost_pushWord _)
    · rcases List.mem_cons.mp h with rfl | h
      · exact fun ψ => ⟨unary_continues ψ, fun ψ' hp hb => (unary_length hp).symm ▸ hb⟩
      · exact loadArgs_entryOp n o h

/-- Each opcode of `loadVars` is an opcode of the entry. -/
private theorem loadVars_entryOp (params locals : Nat) (o : Opcode)
    (h : o ∈ loadVars params locals) : EntryOp o := by
  rcases List.mem_append.mp h with h | h
  · rw [List.eq_of_mem_replicate h]
    exact entryOp_of_next fun _ => rfl
  · exact loadArgs_entryOp params o h

/-- `MSTORE` is an opcode of the entry (pops two words, continues). -/
private theorem mstore_entryOp : EntryOp .mstore := fun ψ => by
  cases ψ with
  | nil => exact ⟨(fun h => nomatch h), (fun _ h => nomatch h)⟩
  | cons a t =>
    cases a with
    | ret _ => exact ⟨(fun h => nomatch h), (fun _ h => nomatch h)⟩
    | word =>
      cases t with
      | nil => exact ⟨(fun h => nomatch h), (fun _ h => nomatch h)⟩
      | cons b t' =>
        cases b with
        | ret _ => exact ⟨(fun h => nomatch h), (fun _ h => nomatch h)⟩
        | word =>
          refine ⟨(fun h => nomatch h), fun ψ' hp hb => ?_⟩
          cases hp
          simp only [List.length_cons] at hb
          omega

/-- Each opcode of `storeSpillArgs` is an opcode of the entry. -/
private theorem storeSpillArgs_entryOp : ∀ (start count : Nat) (o : Opcode),
    o ∈ storeSpillArgs start count → EntryOp o
  | _, 0, _, h => nomatch h
  | start, count + 1, o, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact entryOp_of_next (plainPost_pushWord _)
    · rcases List.mem_cons.mp h with rfl | h
      · exact fun ψ => ⟨unary_continues ψ, fun ψ' hp hb => (unary_length hp).symm ▸ hb⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact entryOp_of_next (plainPost_pushWord _)
        · rcases List.mem_cons.mp h with rfl | h
          · exact mstore_entryOp
          · exact storeSpillArgs_entryOp (start + 1) count o h

/-- Each opcode of `loadVarsK` is an opcode of the entry. -/
private theorem loadVarsK_entryOp (K params locals : Nat) (o : Opcode)
    (h : o ∈ loadVarsK K params locals) : EntryOp o := by
  unfold loadVarsK at h
  by_cases h0 : K = 0
  · rw [if_pos h0] at h
    exact loadVars_entryOp params locals o h
  · rw [if_neg h0] at h
    rcases List.mem_append.mp h with h | h
    · exact storeSpillArgs_entryOp 12 (params - 12) o h
    · exact loadVars_entryOp _ _ o h

/-- The shape after the size test, from the empty stack: one word. -/
private theorem listingPost_sizeTest (params : Nat) :
    listingPost (L := EvmLabel) Prod.snd (EvmLower.plainPoints (sizeTest params)) (some []) =
      some (some [Entry.word]) := by
  have h : (Point.plain (pushWord (4 + 32 * params)) : Point evmTarget EvmLabel).post Prod.snd
      (some []) = some (some [Entry.word]) := by
    show evmPlainPost (pushWord _) [] = _
    rw [plainPost_pushWord]
    rfl
  exact (listingPost_cons h).trans rfl

/-- The shape after the variables at the entry, from the empty stack, when their code has a
typed form: the words of the variables. -/
private theorem listingPost_loadVars {params locals : Nat}
    {load : Bytecode (L := EvmLabel) evmTarget Prod.snd [] (Entry.words (params + locals))
      ⟨[], []⟩}
    (h : Bytecode.straight? (T := evmTarget) [] (Entry.words (params + locals))
      (loadVars params locals) = some load) :
    listingPost (L := EvmLabel) Prod.snd (EvmLower.plainPoints (loadVars params locals))
      (some []) = some (some (Entry.words (params + locals))) := by
  rcases listingPost_straight? _ _ _ _ h with hp | hp
  · exact hp
  · exact absurd hp (listingPost_plain_continues _
      (fun o ho ψ => (loadVars_entryOp params locals o ho ψ).1) _)

/-- The shape after `loadVarsK`, from the empty stack, when its code has a typed form. -/
private theorem listingPost_loadVarsK {K params locals : Nat}
    {load : Bytecode (L := EvmLabel) evmTarget Prod.snd []
      (Entry.words (EvmLower.outerStk K (params + locals))) ⟨[], []⟩}
    (h : Bytecode.straight? (T := evmTarget) []
      (Entry.words (EvmLower.outerStk K (params + locals)))
      (loadVarsK K params locals) = some load) :
    listingPost (L := EvmLabel) Prod.snd (EvmLower.plainPoints (loadVarsK K params locals))
      (some []) = some (some (Entry.words (EvmLower.outerStk K (params + locals)))) := by
  rcases listingPost_straight? _ _ _ _ h with hp | hp
  · exact hp
  · exact absurd hp (listingPost_plain_continues _
      (fun o ho ψ => (loadVarsK_entryOp K params locals o ho ψ).1) _)

section Wrap

variable {params locals outs : Nat} {rets : List Nat}
  {body : Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words (params + locals))
    (Entry.words outs) ⟨[], []⟩}
  {b : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩}

/-- The parts of the bytecode of `wrapCode`. -/
private theorem wrapCode_eq_some (h : wrapCode params locals outs rets body = some b) :
    ∃ (test : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [Entry.word] ⟨[], []⟩)
      (load : Bytecode (L := EvmLabel) evmTarget Prod.snd [] (Entry.words (params + locals))
        ⟨[], []⟩)
      (rc : List Opcode)
      (ret : Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words outs) [] ⟨[], []⟩)
      (rev : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩),
      Bytecode.straight? (T := evmTarget) [] [Entry.word] (sizeTest params) = some test ∧
        Bytecode.straight? (T := evmTarget) [] (Entry.words (params + locals))
          (loadVars params locals) = some load ∧
        returnVars outs rets = some rc ∧
        Bytecode.straight? (T := evmTarget) (Entry.words outs) [] rc = some ret ∧
        Bytecode.straight? (T := evmTarget) [] [] revertCode = some rev ∧
        b = frameCode test load body ret rev := by
  obtain ⟨test, htest, h⟩ := eq_some_of_bind h
  obtain ⟨load, hload, h⟩ := eq_some_of_bind h
  obtain ⟨rc, hrc, h⟩ := eq_some_of_bind h
  obtain ⟨ret, hret, h⟩ := eq_some_of_bind h
  obtain ⟨rev, hrev, h⟩ := eq_some_of_map h
  exact ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, h.symm⟩

/-- The listing of the bytecode of `wrapCode`: the prefix, the listing of the body, and the
suffix. -/
theorem listing_wrapCode (h : wrapCode params locals outs rets body = some b) :
    ∃ s, codeSuffix outs rets = some s ∧
      b.listing = codePrefix params locals ++ body.listing ++ s := by
  obtain ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, rfl⟩ := wrapCode_eq_some h
  refine ⟨EvmLower.plainPoints rc ++ .label revertLabel :: EvmLower.plainPoints revertCode,
    ?_, ?_⟩
  · unfold codeSuffix
    rw [hrc]
    rfl
  · rw [listing_frameCode, Bytecode.listing_straight? _ _ _ _ htest,
      Bytecode.listing_straight? _ _ _ _ hload, Bytecode.listing_straight? _ _ _ _ hret,
      Bytecode.listing_straight? _ _ _ _ hrev]
    rfl

/-- The listing of the bytecode of `wrapCode` has a type from the empty stack, when control
comes to the end of the listing of the body with the shape of its type. -/
theorem wellShaped_wrapCode (h : wrapCode params locals outs rets body = some b)
    (hbody : listingPost Prod.snd body.listing (some (Entry.words (params + locals))) =
      some (some (Entry.words outs))) :
    wellShaped Prod.snd [] [] b.listing = true := by
  obtain ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, rfl⟩ := wrapCode_eq_some h
  have hjump : listingPost (T := evmTarget) (L := EvmLabel) Prod.snd
      (.jump EvmJump.iftrue revertLabel :: EvmLower.plainPoints (loadVars params locals))
      (some [Entry.word]) = some (some (Entry.words (params + locals))) :=
    listingPost_loadVars hload
  have hend : ∀ ψ : Option (List Entry), ψ = some [] ∨ ψ = none →
      listingPost (L := EvmLabel) Prod.snd
        (.label revertLabel :: EvmLower.plainPoints revertCode) ψ = some none := by
    intro ψ hψ
    rcases hψ with rfl | rfl <;> rfl
  apply wellShaped_of_post_none
  rw [listing_frameCode, Bytecode.listing_straight? _ _ _ _ htest,
    Bytecode.listing_straight? _ _ _ _ hload, Bytecode.listing_straight? _ _ _ _ hret,
    Bytecode.listing_straight? _ _ _ _ hrev]
  refine (listingPost_append_of (T := evmTarget) (ψ' := some (Entry.words outs)) ?_).trans ?_
  · refine (listingPost_append_of (T := evmTarget)
      (ψ' := some (Entry.words (params + locals))) ?_).trans hbody
    exact (listingPost_append_of (listingPost_sizeTest params)).trans hjump
  · rcases listingPost_straight? _ _ _ _ hret with hp | hp
    · exact (listingPost_append_of hp).trans (hend _ (.inl rfl))
    · exact (listingPost_append_of hp).trans (hend _ (.inr rfl))

/-- The stack of the code of `wrapCode` has at most 1024 words: the variables at the entry,
and the two words above the output words at the return of a variable. -/
theorem wrapCode_bounds (h : wrapCode params locals outs rets body = some b) :
    params + locals ≤ 1024 ∧ (rets ≠ [] → outs + 2 ≤ 1024) := by
  obtain ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, rfl⟩ := wrapCode_eq_some h
  constructor
  · have hb := listingPost_plain_bound (T := evmTarget) 1024 _
      (fun o ho ψ ψ' => (loadVars_entryOp params locals o ho ψ).2 ψ') [] _
      (listingPost_loadVars hload) (Nat.zero_le _)
    rw [Entry.words, List.length_replicate] at hb
    exact hb
  · intro hne
    obtain ⟨_, rfl⟩ := returnVars_eq_some hrc
    cases rets with
    | nil => exact absurd rfl hne
    | cons r rs =>
      have hx : ∃ x, listingPost (T := evmTarget) (L := EvmLabel) Prod.snd
          (EvmLower.plainPoints (returnOps (r :: rs))) (some (Entry.words outs)) = some x := by
        rcases listingPost_straight? _ _ _ _ hret with hp | hp
        · exact ⟨_, hp⟩
        · exact ⟨_, hp⟩
      obtain ⟨x, hx⟩ := hx
      have hx : listingPost (T := evmTarget) (L := EvmLabel) Prod.snd
          (.plain (dupVar r) :: .plain (pushWord (32 * 0)) :: EvmLower.plainPoints
            (.mstore :: (storeVars 1 rs ++ [pushWord (32 * (r :: rs).length), .push0, .ret])))
          (some (Entry.words outs)) = some x := hx
      obtain ⟨ψ₁, ψ₂, hdup, hpush⟩ := listingPost_two_plain (T := evmTarget) hx
      have hlen : ψ₁.length = (Entry.words outs).length + 1 := dupAt_length hdup
      have hpush : evmPlainPost (pushWord (32 * 0)) ψ₁ = some ψ₂ := hpush
      rw [plainPost_pushWord] at hpush
      have hb := (next_eq_some hpush).2
      rw [List.length_cons, hlen, Entry.words, List.length_replicate] at hb
      exact hb

end Wrap

section WrapK

variable {K params locals outs : Nat} {rets : List Nat}
  {body : Bytecode (L := EvmLabel) evmTarget Prod.snd
    (Entry.words (EvmLower.outerStk K (params + locals)))
    (Entry.words (EvmLower.outerStk K outs)) ⟨[], []⟩}
  {b : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩}

/-- The parts of the bytecode of `wrapCodeK`. -/
private theorem wrapCodeK_eq_some (h : wrapCodeK K params locals outs rets body = some b) :
    ∃ (test : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [Entry.word] ⟨[], []⟩)
      (load : Bytecode (L := EvmLabel) evmTarget Prod.snd []
        (Entry.words (EvmLower.outerStk K (params + locals))) ⟨[], []⟩)
      (rc : List Opcode)
      (ret : Bytecode (L := EvmLabel) evmTarget Prod.snd
        (Entry.words (EvmLower.outerStk K outs)) [] ⟨[], []⟩)
      (rev : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩),
      Bytecode.straight? (T := evmTarget) [] [Entry.word] (sizeTest params) = some test ∧
        Bytecode.straight? (T := evmTarget) []
          (Entry.words (EvmLower.outerStk K (params + locals)))
          (loadVarsK K params locals) = some load ∧
        returnVarsK K outs rets = some rc ∧
        Bytecode.straight? (T := evmTarget) (Entry.words (EvmLower.outerStk K outs)) [] rc =
          some ret ∧
        Bytecode.straight? (T := evmTarget) [] [] revertCode = some rev ∧
        b = frameCode test load body ret rev := by
  obtain ⟨test, htest, h⟩ := eq_some_of_bind h
  obtain ⟨load, hload, h⟩ := eq_some_of_bind h
  obtain ⟨rc, hrc, h⟩ := eq_some_of_bind h
  obtain ⟨ret, hret, h⟩ := eq_some_of_bind h
  obtain ⟨rev, hrev, h⟩ := eq_some_of_map h
  exact ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, h.symm⟩

/-- The listing of the bytecode of `wrapCodeK`: `codePrefixK`, `body.listing`, and `codeSuffixK`. -/
theorem listing_wrapCodeK (h : wrapCodeK K params locals outs rets body = some b) :
    ∃ s, codeSuffixK K outs rets = some s ∧
      b.listing = codePrefixK K params locals ++ body.listing ++ s := by
  obtain ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, rfl⟩ := wrapCodeK_eq_some h
  refine ⟨EvmLower.plainPoints rc ++ .label revertLabel :: EvmLower.plainPoints revertCode,
    ?_, ?_⟩
  · unfold codeSuffixK
    rw [hrc]
    rfl
  · rw [listing_frameCode, Bytecode.listing_straight? _ _ _ _ htest,
      Bytecode.listing_straight? _ _ _ _ hload, Bytecode.listing_straight? _ _ _ _ hret,
      Bytecode.listing_straight? _ _ _ _ hrev]
    rfl

/-- The listing of `wrapCodeK` is well-shaped from the empty stack. -/
theorem wellShaped_wrapCodeK (h : wrapCodeK K params locals outs rets body = some b)
    (hbody : listingPost Prod.snd body.listing
      (some (Entry.words (EvmLower.outerStk K (params + locals)))) =
      some (some (Entry.words (EvmLower.outerStk K outs)))) :
    wellShaped Prod.snd [] [] b.listing = true := by
  obtain ⟨test, load, rc, ret, rev, htest, hload, hrc, hret, hrev, rfl⟩ := wrapCodeK_eq_some h
  have hjump : listingPost (T := evmTarget) (L := EvmLabel) Prod.snd
      (.jump EvmJump.iftrue revertLabel :: EvmLower.plainPoints (loadVarsK K params locals))
      (some [Entry.word]) = some (some (Entry.words (EvmLower.outerStk K (params + locals)))) :=
    listingPost_loadVarsK hload
  have hend : ∀ ψ : Option (List Entry), ψ = some [] ∨ ψ = none →
      listingPost (L := EvmLabel) Prod.snd
        (.label revertLabel :: EvmLower.plainPoints revertCode) ψ = some none := by
    intro ψ hψ
    rcases hψ with rfl | rfl <;> rfl
  apply wellShaped_of_post_none
  rw [listing_frameCode, Bytecode.listing_straight? _ _ _ _ htest,
    Bytecode.listing_straight? _ _ _ _ hload, Bytecode.listing_straight? _ _ _ _ hret,
    Bytecode.listing_straight? _ _ _ _ hrev]
  refine (listingPost_append_of (T := evmTarget)
    (ψ' := some (Entry.words (EvmLower.outerStk K outs))) ?_).trans ?_
  · refine (listingPost_append_of (T := evmTarget)
      (ψ' := some (Entry.words (EvmLower.outerStk K (params + locals)))) ?_).trans hbody
    exact (listingPost_append_of (listingPost_sizeTest params)).trans hjump
  · rcases listingPost_straight? _ _ _ _ hret with hp | hp
    · exact (listingPost_append_of hp).trans (hend _ (.inl rfl))
    · exact (listingPost_append_of hp).trans (hend _ (.inr rfl))

/-- Stack-depth bounds of `wrapCodeK`. -/
theorem wrapCodeK_bounds (h : wrapCodeK K params locals outs rets body = some b) :
    EvmLower.outerStk K (params + locals) ≤ 1024 ∧
      (rets ≠ [] → EvmLower.outerStk K outs + 2 ≤ 1024) := by
  by_cases h0 : K = 0
  · subst h0
    exact wrapCode_bounds h
  · constructor
    · unfold EvmLower.outerStk EvmLower.minNat
      rw [if_neg h0]
      split <;> omega
    · intro _
      unfold EvmLower.outerStk EvmLower.minNat
      rw [if_neg h0]
      split <;> omega

end WrapK

/-! ### The machine code of a diagram -/

section Diagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The listing of a lowered diagram ends with the binder of a label, and it has the type from
the stack-resident input words to the stack-resident output words. -/
private theorem lowerDiagram_shape {ops : OpCode S} {w : WiringDiagram S}
    {l : List (Point evmTarget EvmLabel)} (h : lowerDiagram ops w = some l) :
    let K := EvmLower.diagramSpillSlots w
    (∃ a ℓ, l = a ++ [.label ℓ]) ∧
      wellShaped Prod.snd (Entry.words (EvmLower.outerStk K (w.outerIn.portCount 0)))
        (Entry.words (EvmLower.outerStk K (w.outerOut.portCount 0))) l = true := by
  unfold lowerDiagram at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · next ec _ =>
      split at h
      · cases h
      · next bc _ =>
        split at h
        · next hok =>
          cases h
          have h₁ := (Bool.and_eq_true_iff.mp hok).1
          have h₂ := (Bool.and_eq_true_iff.mp h₁).1
          have h₃ := (Bool.and_eq_true_iff.mp h₂).1
          have h₄ := (Bool.and_eq_true_iff.mp h₃).1
          exact ⟨⟨ec ++ bc, _, (List.append_assoc _ _ _).symm⟩,
            (Bool.and_eq_true_iff.mp h₄).1⟩
        · cases h
  · cases h

/-- Control comes to the end of the listing of a lowered diagram with the stack-resident output
words, from the stack-resident input words. -/
private theorem listingPost_lowerDiagram {ops : OpCode S} {w : WiringDiagram S}
    {l : List (Point evmTarget EvmLabel)} (h : lowerDiagram ops w = some l) :
    let K := EvmLower.diagramSpillSlots w
    listingPost Prod.snd l (some (Entry.words (EvmLower.outerStk K (w.outerIn.portCount 0)))) =
      some (some (Entry.words (EvmLower.outerStk K (w.outerOut.portCount 0)))) := by
  obtain ⟨⟨a, ℓ, hl⟩, hw⟩ := lowerDiagram_shape h
  rcases listingPost_of_wellShaped hw with hp | hp
  · exact hp
  · rw [hl] at hp
    exact absurd hp (listingPost_label_end a ℓ _)

/-- The closed typed form of a listing with fallthrough, from `ins` words to `outs` words. -/
def fallthroughBody (ins outs : Nat) (l : List (Point evmTarget EvmLabel)) :
    Option (Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words ins) (Entry.words outs)
      ⟨[], []⟩) :=
  Bytecode.closedOf (T := evmTarget) (L := EvmLabel) Prod.snd (Entry.words ins)
    (Entry.words outs) (fallthrough l)

/-- The closed typed form of the listing with fallthrough of a diagram, from `ins` stack-resident
input words to the stack-resident output words of the diagram. -/
def diagramBody (ops : OpCode S) (ins : Nat) (w : WiringDiagram S) :
    Option (Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words ins)
      (Entry.words (EvmLower.outerStk (EvmLower.diagramSpillSlots w) (w.outerOut.portCount 0)))
      ⟨[], []⟩) :=
  (lowerDiagram ops w).bind
    (fallthroughBody ins (EvmLower.outerStk (EvmLower.diagramSpillSlots w) (w.outerOut.portCount 0)))

/-- The closed bytecode with no names of a call around a diagram whose input case has the
`params + locals` variables: uses spill budget `K := diagramSpillSlots w` (`K = 0` emits the
unspilled stack-only framing). -/
def diagramBytecode (ops : OpCode S) (params locals : Nat) (rets : List Nat)
    (w : WiringDiagram S) :
    Option (Bytecode evmTarget (id : List Entry → List Entry) [] [] ⟨[], []⟩) :=
  let K := EvmLower.diagramSpillSlots w
  if w.outerIn.portCount 0 = params + locals then
    (lowerDiagram ops w).bind fun l =>
      (codeSuffixK K (w.outerOut.portCount 0) rets).bind fun s =>
        if listingSize (codePrefixK K params locals ++ l ++ s) < 2 ^ 16 then
          (fallthroughBody (EvmLower.outerStk K (params + locals))
              (EvmLower.outerStk K (w.outerOut.portCount 0)) l).bind fun body =>
            (wrapCodeK K params locals (w.outerOut.portCount 0) rets body).bind fun b =>
              b.nameless?
        else none
  else none

/-- The machine code of a call around a diagram: `Bytecode.resolve` of `diagramBytecode`. -/
def compileDiagram (ops : OpCode S) (params locals : Nat) (rets : List Nat)
    (w : WiringDiagram S) : Option (List Opcode) :=
  (diagramBytecode ops params locals rets w).map Bytecode.resolve

/-- The typed body of a diagram is the typed body of its listing. -/
theorem diagramBody_eq_some {ops : OpCode S} {ins : Nat} {w : WiringDiagram S}
    {body : Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words ins)
      (Entry.words (EvmLower.outerStk (EvmLower.diagramSpillSlots w) (w.outerOut.portCount 0)))
      ⟨[], []⟩}
    (h : diagramBody ops ins w = some body) :
    ∃ l, lowerDiagram ops w = some l ∧ body.listing = fallthrough l := by
  obtain ⟨l, hl, hbody⟩ := eq_some_of_bind h
  exact ⟨l, hl, Bytecode.listing_closedOf hbody⟩

/-- The machine code of a call around a diagram is `assemble` of the prefix, the listing of the
diagram with fallthrough, and the suffix. -/
theorem compileDiagram_eq_some {ops : OpCode S} {params locals : Nat} {rets : List Nat}
    {w : WiringDiagram S} {code : List Opcode}
    (h : compileDiagram ops params locals rets w = some code) :
    let K := EvmLower.diagramSpillSlots w
    ∃ l s, w.outerIn.portCount 0 = params + locals ∧ lowerDiagram ops w = some l ∧
      codeSuffixK K (w.outerOut.portCount 0) rets = some s ∧
      code = assemble (codePrefixK K params locals ++ fallthrough l ++ s) ∧
      (binders (codePrefixK K params locals ++ fallthrough l ++ s)).Nodup ∧
      listingSize (codePrefixK K params locals ++ l ++ s) < 2 ^ 16 ∧
      wellShaped Prod.snd [] [] (codePrefixK K params locals ++ fallthrough l ++ s) = true := by
  obtain ⟨n, hn, rfl⟩ := eq_some_of_map h
  unfold diagramBytecode at hn
  dsimp only at hn
  split at hn
  · next hin =>
    obtain ⟨l, hl, hn⟩ := eq_some_of_bind hn
    obtain ⟨s, hs, hn⟩ := eq_some_of_bind hn
    split at hn
    · next hsize =>
      obtain ⟨body, hbody, hn⟩ := eq_some_of_bind hn
      obtain ⟨b, hb, hn⟩ := eq_some_of_bind hn
      have hlist : body.listing = fallthrough l := Bytecode.listing_closedOf hbody
      obtain ⟨s', hs', hbl⟩ := listing_wrapCodeK hb
      cases hs.symm.trans hs'
      have hpost := listingPost_lowerDiagram hl
      rw [hin] at hpost
      have hshape := wellShaped_wrapCodeK hb (by
        rw [hlist]
        exact listingPost_fallthrough hpost)
      rw [hlist] at hbl
      obtain ⟨hnodup, rfl⟩ := Bytecode.nameless?_eq_some hn
      have hcode := Bytecode.resolve_erase_eq_assemble b hnodup
      rw [hbl] at hcode hnodup hshape
      exact ⟨l, s, hin, hl, hs, hcode, hnodup, hsize, hshape⟩
    · cases hn
  · cases hn

/-- Stack-depth and return-count bounds for a compiled diagram. -/
theorem compileDiagram_bounds {ops : OpCode S} {params locals : Nat} {rets : List Nat}
    {w : WiringDiagram S} {code : List Opcode}
    (h : compileDiagram ops params locals rets w = some code) :
    let K := EvmLower.diagramSpillSlots w
    EvmLower.outerStk K (params + locals) ≤ 1024 ∧
      (rets ≠ [] → EvmLower.outerStk K (w.outerOut.portCount 0) + 2 ≤ 1024) ∧
      rets.length < 2 ^ 16 := by
  obtain ⟨n, hn, _⟩ := eq_some_of_map h
  unfold diagramBytecode at hn
  dsimp only at hn
  split at hn
  · obtain ⟨l, _, hn⟩ := eq_some_of_bind hn
    obtain ⟨s, hs, hn⟩ := eq_some_of_bind hn
    split at hn
    · next hsize =>
      obtain ⟨body, _, hn⟩ := eq_some_of_bind hn
      obtain ⟨b, hb, _⟩ := eq_some_of_bind hn
      obtain ⟨h₁, h₂⟩ := wrapCodeK_bounds hb
      rw [listingSize_append] at hsize
      exact ⟨h₁, h₂, Nat.lt_of_le_of_lt
        (Nat.le_trans (length_le_listingSize_codeSuffixK hs) (Nat.le_add_left _ _)) hsize⟩
    · cases hn
  · cases hn

end Diagram

/-! ### The machine code of a function of MiniStele -/

/-- The listing before the code of the body of a function. -/
def functionPrefix (f : MiniStele.SFun) : List (Point evmTarget EvmLabel) :=
  codePrefix f.params f.locals

/-- The listing after the code of the body of a function: the stack has the variables of the
function. -/
def functionSuffix (f : MiniStele.SFun) : Option (List (Point evmTarget EvmLabel)) :=
  codeSuffix f.vars f.rets

/-- The closed bytecode of a call of a function around a closed body on its variables. -/
def wrapFunction (f : MiniStele.SFun)
    (body : Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words f.vars)
      (Entry.words f.vars) ⟨[], []⟩) :
    Option (Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩) :=
  wrapCode f.params f.locals f.vars f.rets body

/-- The listing of the bytecode of `wrapFunction`: the prefix, the listing of the body, and the
suffix. -/
theorem listing_wrapFunction {f : MiniStele.SFun}
    {body : Bytecode (L := EvmLabel) evmTarget Prod.snd (Entry.words f.vars)
      (Entry.words f.vars) ⟨[], []⟩}
    {b : Bytecode (L := EvmLabel) evmTarget Prod.snd [] [] ⟨[], []⟩}
    (h : wrapFunction f body = some b) :
    ∃ s, functionSuffix f = some s ∧ b.listing = functionPrefix f ++ body.listing ++ s :=
  listing_wrapCode h

/-- The closed bytecode with no names of a call of a function: `diagramBytecode` of the diagram
of its body, when the output case of the diagram has the variables of the function. -/
def functionBytecode (f : MiniStele.SFun) :
    Option (Bytecode evmTarget (id : List Entry → List Entry) [] [] ⟨[], []⟩) :=
  (MiniStele.lower f.vars f.body).bind fun w =>
    if w.outerOut.portCount 0 = f.vars then
      diagramBytecode evmOpCode f.params f.locals f.rets w
    else none

/-- The machine code of a call of a function: `Bytecode.resolve` of `functionBytecode`. -/
def compileFunction (f : MiniStele.SFun) : Option (List Opcode) :=
  (functionBytecode f).map Bytecode.resolve

/-- The bytes of the machine code of a call of a function. -/
def functionBytes (f : MiniStele.SFun) : Option (List UInt8) :=
  (compileFunction f).map encode

/-- The machine code of a function is the machine code of a call around the diagram of its
body, when the output case of the diagram has the variables of the function. -/
theorem compileFunction_eq_bind (f : MiniStele.SFun) :
    compileFunction f = (MiniStele.lower f.vars f.body).bind fun w =>
      if w.outerOut.portCount 0 = f.vars then
        compileDiagram evmOpCode f.params f.locals f.rets w
      else none := by
  unfold compileFunction functionBytecode
  cases MiniStele.lower f.vars f.body with
  | none => rfl
  | some w =>
    show (if w.outerOut.portCount 0 = f.vars then
        diagramBytecode evmOpCode f.params f.locals f.rets w else none).map Bytecode.resolve =
      if w.outerOut.portCount 0 = f.vars then
        compileDiagram evmOpCode f.params f.locals f.rets w else none
    by_cases hout : w.outerOut.portCount 0 = f.vars
    · rw [if_pos hout, if_pos hout]
      rfl
    · rw [if_neg hout, if_neg hout]
      rfl

/-- The machine code of a function is `assemble` of its spill-budgeted prefix, the listing with
fallthrough of the diagram of its body, and its spill-budgeted suffix. -/
theorem compileFunction_eq_some {f : MiniStele.SFun} {code : List Opcode}
    (h : compileFunction f = some code) :
    ∃ w l s, MiniStele.lower f.vars f.body = some w ∧ w.outerIn.portCount 0 = f.vars ∧
      w.outerOut.portCount 0 = f.vars ∧ lowerDiagram evmOpCode w = some l ∧
      codeSuffixK (EvmLower.diagramSpillSlots w) f.vars f.rets = some s ∧
      code = assemble (codePrefixK (EvmLower.diagramSpillSlots w) f.params f.locals ++
        fallthrough l ++ s) ∧
      (binders (codePrefixK (EvmLower.diagramSpillSlots w) f.params f.locals ++
        fallthrough l ++ s)).Nodup ∧
      listingSize (codePrefixK (EvmLower.diagramSpillSlots w) f.params f.locals ++ l ++ s) <
        2 ^ 16 ∧
      wellShaped Prod.snd [] [] (codePrefixK (EvmLower.diagramSpillSlots w) f.params f.locals ++
        fallthrough l ++ s) = true := by
  rw [compileFunction_eq_bind] at h
  obtain ⟨w, hw, h⟩ := eq_some_of_bind h
  split at h
  · next hout =>
    obtain ⟨l, s, hin, hl, hs, rest⟩ := compileDiagram_eq_some h
    rw [hout] at hs
    exact ⟨w, l, s, hw, hin, hout, hl, hs, rest⟩
  · cases h

/-- Stack-depth and return-count bounds for a compiled function. -/
theorem compileFunction_bounds {f : MiniStele.SFun} {code : List Opcode}
    (h : compileFunction f = some code) :
    ∃ w, MiniStele.lower f.vars f.body = some w ∧
      EvmLower.outerStk (EvmLower.diagramSpillSlots w) f.vars ≤ 1024 ∧
      (f.rets ≠ [] → EvmLower.outerStk (EvmLower.diagramSpillSlots w) f.vars + 2 ≤ 1024) ∧
      f.rets.length < 2 ^ 16 := by
  rw [compileFunction_eq_bind] at h
  obtain ⟨w, hw, h⟩ := eq_some_of_bind h
  split at h
  · next hout =>
    obtain ⟨h₁, h₂, h₃⟩ := compileDiagram_bounds h
    exact ⟨w, hw, h₁, fun hne => hout ▸ h₂ hne, h₃⟩
  · cases h

end Sonatina
