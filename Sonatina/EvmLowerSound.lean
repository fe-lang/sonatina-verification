import Sonatina.EvmLower
import Sonatina.Control

/-!
# The lowering of a wiring diagram to EVM code preserves its runs

`Placed addr code before frag` says that the listing `frag` is in the program `code` after the
machine code of the listing `before`, with each label of `frag` at the position of its
`JUMPDEST`. `OpCode.Sound` is the condition on the code of an operation: where the operation has
a result, the machine goes through the placed code from the operands to the results, with a
storage in the relation `Rel` to the state; where the operation stops the run, the run of the
machine ends with a revert.

The theorems are generic in the signature, the semantics of its operations, the encoding `enc`
of a value as a word, and the relation `Rel` between a Layer 2 state and the storage of the
machine. For a diagram `w` with `lowerDiagram ops w = some l`, in a program
`assembleAt addr (pre ++ l ++ post)` with each label of `l` at its address (`LabelsAt`):

- `lowerDiagram_runs`: a run of `w` from the input case `0` to the exit `0` is a run of the
  machine from the first opcode of `l`, with the input values as its stack, to the first opcode
  after `l`, with the output values as its stack, the same memory, and a storage related to the
  final state;
- `lowerDiagram_stops`: a run of `w` to an operation that stops is a run of the machine that
  ends with a revert.

The conditions of the two theorems: the code of the operation of each box of `w` is sound, the
semantics gives the number of outputs of the signature (`OpSem.OutArity`), a value is true
exactly when its word is not `0`, the input values have the number of the ports of the input
case `0`, and the listing `pre ++ l` has at most `2 ^ 16` bytes. The labels of `l` are at their
addresses for the addresses of `labelOffset` in a listing that binds no label two times
(`labelsAt_labelOffset`), and `lowerDiagram_nodup_around` gives this for code around `l` that
binds keys `BlockKey.outer` only.

`lowerDiagram_runs_assemble` and `lowerDiagram_stops_assemble` are the theorems for the program
`assemble l`.

For the signature of the EVM, a `Layout` is the list of the storage slots and of the storage
arrays of a program. `Layout.Rel` relates a state to a storage: the token of a slot has the
word of the storage at its key, and the token of an array has the words of the storage from its
base. `Layout.Owns` is the keys of a layout: the keys of its slots and the keys of its arrays.
`Layout.RelFrom σ₀` is `Layout.Rel` with one more condition on the storage: the word of the
first storage `σ₀` at each key that the layout does not own. `evmOpCode_sound` is the soundness
of the code of each operation of `evmSig` that the layout covers, for this relation, and
`evmLower_runs` and `evmLower_stops` are the theorems for `evmOpCode`: the storage after a run
is in the relation of the layout to the final state, and it has the word of the storage before
the run at each key that the layout does not own.

The machine computes on natural numbers with the functions of `evmOpSem`, so the theorems have
no condition on the range of the words.

The proof is a forward simulation (Leroy, "Formal verification of a realistic compiler",
Communications of the ACM 52(7), 2009): `Sim` relates a configuration of the diagram to the
machine after the `JUMPDEST` of the code of its destination, and one step of the diagram is a
run of the machine between two such points (`BoxesPlaced.step_sim`). A box with more than one
bypass case has one copy of its code, with the address of the code after the box on the stack
(the `Para_×` form of Lawrence, "Optimizing compilation with the Value State Dependence Graph",
University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4).

Reference for the machine: Wood, "Ethereum: A Secure Decentralised Generalised Transaction
Ledger" (the Ethereum Yellow Paper), Section 9.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower

/-! ### Listings in a program -/

/-- The index of the first opcode after the machine code of a listing. -/
abbrev pcAfter (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel)) : Nat :=
  (assembleAt addr l).length

/-- The number of the opcodes of two listings in sequence. -/
theorem pcAfter_append (addr : EvmLabel → Nat) (a b : List (Point evmTarget EvmLabel)) :
    pcAfter addr (a ++ b) = pcAfter addr a + pcAfter addr b := by
  show (assembleAt addr (a ++ b)).length = _
  rw [assembleAt_append, List.length_append]

/-- The machine code of a listing of opcodes is the opcodes. -/
theorem assembleAt_plainPoints (addr : EvmLabel → Nat) : ∀ c : List Opcode,
    assembleAt addr (plainPoints c) = c
  | [] => rfl
  | o :: c => congrArg (o :: ·) (assembleAt_plainPoints addr c)

/-- A listing of opcodes has the number of its opcodes. -/
theorem pcAfter_plainPoints (addr : EvmLabel → Nat) (c : List Opcode) :
    pcAfter addr (plainPoints c) = c.length := by
  show (assembleAt addr (plainPoints c)).length = _
  rw [assembleAt_plainPoints]

/-- The binder of a label is one opcode. -/
theorem pcAfter_label (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel))
    (ℓ : EvmLabel) : pcAfter addr (l ++ [.label ℓ]) = pcAfter addr l + 1 := by
  rw [pcAfter_append]
  rfl

/-- An instruction with no label is one opcode. -/
theorem pcAfter_plain (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel))
    (o : Opcode) : pcAfter addr (l ++ [.plain o]) = pcAfter addr l + 1 := by
  rw [pcAfter_append]
  rfl

/-- A return point is one opcode. -/
theorem pcAfter_ret (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel))
    (o : Opcode) (ℓs : List EvmLabel) :
    pcAfter addr (l ++ [.ret o ℓs]) = pcAfter addr l + 1 := by
  rw [pcAfter_append]
  rfl

/-- The listing `frag` is placed in the program `code` after the listing `before`: the machine
code of `frag` is in `code` after the machine code of `before`, and the address of each label
of `frag` is below `2 ^ 16` and is the position of the `JUMPDEST` of its binder. -/
structure Placed (addr : EvmLabel → Nat) (code : List Opcode)
    (before frag : List (Point evmTarget EvmLabel)) : Prop where
  codeAt : CodeAt code (pcAfter addr before) (assembleAt addr frag)
  label : ∀ a ℓ b, frag = a ++ .label ℓ :: b →
    addr ℓ < 2 ^ 16 ∧ jumpTarget code (addr ℓ) = some (pcAfter addr (before ++ a))

/-- A part of a listing with each label at its address, in a program of at most `2 ^ 16` bytes
before the end of the part, is placed in the machine code of the listing. -/
theorem placed_of_labelsAt {addr : EvmLabel → Nat} {pre l : List (Point evmTarget EvmLabel)}
    (post : List (Point evmTarget EvmLabel)) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16) :
    Placed addr (assembleAt addr (pre ++ l ++ post)) pre l where
  codeAt := ⟨assembleAt addr pre, assembleAt addr post, by
    rw [assembleAt_append, assembleAt_append], rfl⟩
  label a ℓ b hl := by
    subst hl
    rw [hlabels a ℓ b rfl]
    constructor
    · have hsz : listingSize (pre ++ (a ++ Point.label ℓ :: b)) =
          listingSize (pre ++ a) + (1 + listingSize b) := by
        rw [← List.append_assoc, listingSize_append]
        rfl
      omega
    · have hw : pre ++ (a ++ Point.label ℓ :: b) ++ post =
          (pre ++ a) ++ Point.label ℓ :: (b ++ post) := by
        simp only [List.append_assoc, List.cons_append]
      rw [hw]
      exact jumpTarget_label addr (pre ++ a) ℓ (b ++ post)

/-- A listing that binds no label two times, of at most `2 ^ 16` bytes, is placed in its machine
code. -/
theorem placed_listing (l : List (Point evmTarget EvmLabel)) (hnodup : (binders l).Nodup)
    (hsize : listingSize l ≤ 2 ^ 16) :
    Placed (fun ℓ => labelOffset ℓ 0 l) (assemble l) [] l := by
  have hlabels : LabelsAt (fun ℓ => labelOffset ℓ 0 ([] ++ l ++ [])) [] l :=
    labelsAt_labelOffset (pre := []) (post := []) (by
      rw [List.append_nil]
      exact hnodup)
  have hP := placed_of_labelsAt (addr := fun ℓ => labelOffset ℓ 0 ([] ++ l ++ [])) []
    hlabels hsize
  have hnil : [] ++ l ++ [] = l := List.append_nil l
  rw [hnil] at hP
  exact hP

namespace Placed

variable {addr : EvmLabel → Nat} {code : List Opcode}
  {before f f₁ f₂ : List (Point evmTarget EvmLabel)}

/-- The first of two placed listings in sequence is placed. -/
theorem left (h : Placed addr code before (f₁ ++ f₂)) : Placed addr code before f₁ where
  codeAt := by
    have hc := h.codeAt
    rw [assembleAt_append] at hc
    exact hc.left
  label a ℓ b hf := h.label a ℓ (b ++ f₂) (by rw [hf]; simp only [List.append_assoc,
    List.cons_append])

/-- The second of two placed listings in sequence is placed after the first. -/
theorem right (h : Placed addr code before (f₁ ++ f₂)) :
    Placed addr code (before ++ f₁) f₂ where
  codeAt := by
    have hc := h.codeAt
    rw [assembleAt_append] at hc
    rw [pcAfter_append]
    exact hc.right
  label a ℓ b hf := by
    have hl := h.label (f₁ ++ a) ℓ b (by rw [hf, List.append_assoc])
    rwa [← List.append_assoc] at hl

/-- The points after the first point of a placed listing are placed after the point. -/
theorem tail {p : Point evmTarget EvmLabel} (h : Placed addr code before (p :: f)) :
    Placed addr code (before ++ [p]) f :=
  right (f₁ := [p]) h

/-- A part in the middle of a placed listing is placed. -/
theorem middle {x y : List (Point evmTarget EvmLabel)}
    (h : Placed addr code before (x ++ f ++ y)) : Placed addr code (before ++ x) f :=
  h.left.right

/-- The opcode at the start of a placed listing is the opcode of the program at its index. -/
theorem plain_at {o : Opcode} (h : Placed addr code before (.plain o :: f)) :
    nth? code (pcAfter addr before) = some o :=
  CodeAt.head (frag := assembleAt addr f) h.codeAt

/-- The opcode of a return point at the start of a placed listing is the opcode of the program
at its index. -/
theorem ret_at {o : Opcode} {ℓs : List EvmLabel} (h : Placed addr code before (.ret o ℓs :: f)) :
    nth? code (pcAfter addr before) = some o :=
  CodeAt.head (frag := assembleAt addr f) h.codeAt

/-- The label of each binder of a placed listing has an address below `2 ^ 16` that is a valid
target of a jump. -/
theorem binder_target {ℓ : EvmLabel} (h : Placed addr code before f) (hℓ : ℓ ∈ binders f) :
    addr ℓ < 2 ^ 16 ∧ ∃ k, jumpTarget code (addr ℓ) = some k := by
  obtain ⟨a, b, rfl⟩ := exists_binder hℓ
  exact ⟨(h.label a ℓ b rfl).1, _, (h.label a ℓ b rfl).2⟩

/-- The opcodes at the start of a placed listing are opcodes of the program. -/
theorem plainPoints_at {c : List Opcode} (h : Placed addr code before (plainPoints c ++ f)) :
    CodeAt code (pcAfter addr before) c := by
  have hc := h.left.codeAt
  rwa [assembleAt_plainPoints] at hc

/-- The opcodes of a placed listing of opcodes are opcodes of the program. -/
theorem plainPoints_only {c : List Opcode} (h : Placed addr code before (plainPoints c)) :
    CodeAt code (pcAfter addr before) c := by
  have hc := h.codeAt
  rwa [assembleAt_plainPoints] at hc

/-- The address of a label at the start of a placed listing. -/
theorem label_at {ℓ : EvmLabel} (h : Placed addr code before (.label ℓ :: f)) :
    addr ℓ < 2 ^ 16 ∧ jumpTarget code (addr ℓ) = some (pcAfter addr before) := by
  have hl := h.label [] ℓ f rfl
  rwa [List.append_nil] at hl

section Runs

variable {cd : CallData} {st : List Nat} {mem : List Nat} {σ : Nat → Nat}

/-- A placed jump to a label goes to the index after the `JUMPDEST` of the label. -/
theorem goes_goto {ℓ : EvmLabel} {k : Nat} (h : Placed addr code before (.jump .goto ℓ :: f))
    (ha : addr ℓ < 2 ^ 16) (hk : jumpTarget code (addr ℓ) = some k)
    (hb : st.length + 1 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ :=
  Machine.goes_goto
    (CodeAt.left (a := [pushAddress (addr ℓ), .jump]) (b := assembleAt addr f) h.codeAt) ha hk hb

/-- A placed jump on a flag that is not zero goes to the index after the `JUMPDEST` of the
label. -/
theorem goes_iftrue_taken {ℓ : EvmLabel} {k flag : Nat}
    (h : Placed addr code before (.jump .iftrue ℓ :: f)) (ha : addr ℓ < 2 ^ 16)
    (hk : jumpTarget code (addr ℓ) = some k) (hflag : flag ≠ 0) (hb : st.length + 2 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, flag :: st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ :=
  Machine.goes_iftrue_taken
    (CodeAt.left (a := [pushAddress (addr ℓ), .jumpi]) (b := assembleAt addr f) h.codeAt)
    ha hk hflag hb

/-- A placed jump on the flag zero goes to the next point. -/
theorem goes_iftrue_skipped {ℓ : EvmLabel}
    (h : Placed addr code before (.jump .iftrue ℓ :: f)) (ha : addr ℓ < 2 ^ 16)
    (hb : st.length + 2 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, 0 :: st, mem, σ⟩
      ⟨pcAfter addr (before ++ [.jump .iftrue ℓ]), st, mem, σ⟩ := by
  rw [pcAfter_append]
  exact Machine.goes_iftrue_skipped
    (CodeAt.left (a := [pushAddress (addr ℓ), .jumpi]) (b := assembleAt addr f) h.codeAt) ha hb

/-- A placed push of a label puts the address of the label on the stack. -/
theorem goes_pushLabel {ℓ : EvmLabel} (h : Placed addr code before (.jump .pushLabel ℓ :: f))
    (ha : addr ℓ < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, st, mem, σ⟩
      ⟨pcAfter addr (before ++ [.jump .pushLabel ℓ]), addr ℓ :: st, mem, σ⟩ := by
  rw [pcAfter_append]
  exact Machine.goes_pushAddress
    (CodeAt.head (o := pushAddress (addr ℓ)) (frag := assembleAt addr f) h.codeAt) ha hb

/-- The placed code of a shuffle replaces the top `n` words by the words at the sources. -/
theorem goes_shuffle {n : Nat} {srcs : List Nat} {sc : List Opcode} {rest : List Nat}
    (hs : shuffle n srcs = some sc) (h : Placed addr code before (plainPoints sc ++ f))
    (hst : st.length = n) (hb : n + srcs.length + rest.length ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, st ++ rest, mem, σ⟩
      ⟨pcAfter addr (before ++ plainPoints sc), gather st srcs ++ rest, mem, σ⟩ := by
  rw [pcAfter_append, pcAfter_plainPoints]
  exact shuffle_goes hs h.plainPoints_at hst hb

end Runs

end Placed

/-! ### Lists of values -/

/-- The two parts of a split are the first `k` elements and the other elements. -/
theorem splitAt_eq {α : Type} : ∀ (k : Nat) (xs : List α),
    WiringDiagram.splitAt k xs = (xs.take k, xs.drop k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
      simp only [WiringDiagram.splitAt, splitAt_eq k xs, List.take_succ_cons,
        List.drop_succ_cons]

/-- The element of a mapped list is the map of the element. -/
theorem nth?_map {α β : Type} (f : α → β) : ∀ (xs : List α) (i : Nat),
    nth? (xs.map f) i = (nth? xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => nth?_map f xs i

/-- An index with an element is below the length. -/
theorem nth?_lt {α : Type} : ∀ {xs : List α} {i : Nat} {x : α}, nth? xs i = some x →
    i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, i + 1, _, h => Nat.succ_lt_succ (nth?_lt (xs := xs) h)

/-- The pull of a list of ports with a first port. -/
theorem pullPorts_cons {α : Type} (i : Nat) (P : List Nat) (L : List α) :
    PolyMap.pullPorts (i :: P) L =
      match nth? L i with
      | none => none
      | some x =>
          match PolyMap.pullPorts P L with
          | none => none
          | some xs => some (x :: xs) := by
  unfold PolyMap.pullPorts
  rw [List.mapM_cons]
  cases nth? L i with
  | none => rfl
  | some x =>
    cases List.mapM (fun i => nth? L i) P with
    | none => rfl
    | some xs => rfl

/-- The words of the values that a pull of ports gives are the words of the source at the
ports, and each port is an index of the source. -/
theorem pullPorts_gather {α : Type} (enc : α → Nat) : ∀ {P : List Nat} {L D : List α},
    PolyMap.pullPorts P L = some D →
      D.map enc = gather (L.map enc) P ∧ ∀ i ∈ P, i < L.length
  | [], L, D, h => by
      cases h
      exact ⟨rfl, fun i hi => by cases hi⟩
  | i :: P, L, D, h => by
      rw [pullPorts_cons] at h
      cases hx : nth? L i with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        cases hxs : PolyMap.pullPorts P L with
        | none => rw [hxs] at h; cases h
        | some xs =>
          rw [hxs] at h
          cases h
          obtain ⟨ih, hlt⟩ := pullPorts_gather enc hxs
          refine ⟨?_, ?_⟩
          · show enc x :: xs.map enc = nthD (L.map enc) i 0 :: gather (L.map enc) P
            rw [ih]
            unfold nthD
            rw [nth?_map, hx]
            rfl
          · intro j hj
            cases List.mem_cons.mp hj with
            | inl hji => rw [hji]; exact nth?_lt hx
            | inr hjP => exact hlt j hjP

/-- An element of the second part of a list, at its index after the length of the first. -/
theorem nthD_append_add {α : Type} (xs ys : List α) (i : Nat) (d : α) :
    nthD (xs ++ ys) (xs.length + i) d = nthD ys i d := by
  unfold nthD
  rw [nth?_append_add]

/-- An element of the first part of a list, at an index below its length. -/
theorem nthD_append_lt {α : Type} (xs ys : List α) {i : Nat} (d : α) (h : i < xs.length) :
    nthD (xs ++ ys) i d = nthD xs i d := by
  unfold nthD
  rw [nth?_append_of_some ys (nth?_nthD xs i d h), nth?_nthD xs i d h]

/-- The words of the vector `bypass ++ outs` at a list of indices are the words of the stack
`outs ++ bypass` at the stack indices. -/
theorem gather_stackIndex (byp outs : List Nat) {P : List Nat}
    (hP : ∀ i ∈ P, i < byp.length + outs.length) :
    gather (outs ++ byp) (P.map (stackIndex byp.length outs.length)) = gather (byp ++ outs) P := by
  unfold gather
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt := hP i hi
  show nthD (outs ++ byp) (stackIndex byp.length outs.length i) 0 = nthD (byp ++ outs) i 0
  unfold stackIndex
  by_cases hb : i < byp.length
  · rw [if_pos hb, Nat.add_comm, nthD_append_add, nthD_append_lt _ _ _ hb]
  · rw [if_neg hb]
    have hi' : i = byp.length + (i - byp.length) := by omega
    rw [nthD_append_lt _ _ _ (by omega)]
    conv => rhs; rw [hi', nthD_append_add]

/-! ### The equations of the lowering -/

section Equations

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The code of the cases of a list has the code of each case as a part. -/
theorem concatCases_nth {α : Type} {f : Nat → α → Option (List (Point evmTarget EvmLabel))} :
    ∀ {m₀ : Nat} {xs : List α} {cs : List (Point evmTarget EvmLabel)},
      concatCases f m₀ xs = some cs → ∀ {j : Nat} {x : α}, nth? xs j = some x →
        ∃ X c Y, cs = X ++ c ++ Y ∧ f (m₀ + j) x = some c
  | _, [], _, _, _, _, hx => by cases hx
  | m₀, y :: xs, cs, h, j, x, hx => by
      simp only [concatCases] at h
      cases hc : f m₀ y with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        cases hcs : concatCases f (m₀ + 1) xs with
        | none => rw [hcs] at h; cases h
        | some cs' =>
          rw [hcs] at h
          cases h
          cases j with
          | zero =>
            cases hx
            exact ⟨[], c, cs', rfl, hc⟩
          | succ j =>
            obtain ⟨X, c', Y, rfl, hf⟩ := concatCases_nth hcs (j := j) hx
            refine ⟨c ++ X, c', Y, by simp only [List.append_assoc], ?_⟩
            rwa [show m₀ + (j + 1) = m₀ + 1 + j by omega]

/-- The code of the route at an index is the code of a route of the list. -/
theorem transferAt_eq_some {w : WiringDiagram S} {b q : Nat} {routes : List (Option WireRoute)}
    {idx : Nat} {tc : List (Point evmTarget EvmLabel)}
    (h : transferAt w b q routes idx = some tc) :
    ∃ r, nth? routes idx = some (some r) ∧ transfer w b q r = some tc := by
  unfold transferAt at h
  split at h
  · cases h
  · cases h
  · rename_i r hr
    exact ⟨r, hr, h⟩

/-- The code of a route is a shuffle and the jump of the landing of its destination, with the
checks of the number of the sources and of the depth of the stack. -/
theorem transfer_eq_some {w : WiringDiagram S} {b q : Nat} {r : WireRoute}
    {tc : List (Point evmTarget EvmLabel)} (h : transfer w b q r = some tc) :
    ∃ lg sc jc, landing w r.dest = some lg ∧ r.portSrc.length = lg.bypass + lg.ins ∧
      b + q + r.portSrc.length + 2 ≤ 1024 ∧
      shuffle (b + q) ((lg.order r.portSrc).map (stackIndex b q)) = some sc ∧
      lg.jump = some jc ∧ tc = plainPoints sc ++ jc := by
  unfold transfer at h
  cases hlg : landing w r.dest with
  | none => rw [hlg] at h; cases h
  | some lg =>
    rw [hlg] at h
    simp only at h
    split at h
    · rename_i hcond
      cases hsh : shuffle (b + q) ((lg.order r.portSrc).map (stackIndex b q)) with
      | none => rw [hsh] at h; cases h
      | some sc =>
        rw [hsh] at h
        cases hj : lg.jump with
        | none => rw [hj] at h; cases h
        | some jc =>
          rw [hj] at h
          cases h
          exact ⟨lg, sc, jc, rfl, hcond.1, hcond.2, hsh, hj, rfl⟩
    · cases h

/-- The code of an operation box with one bypass case: its label, the code of the operation,
and the code of its route. -/
theorem opBoxCode_eq_some {ops : OpCode S} {w : WiringDiagram S} {i : Nat} {o : S.Op}
    {B : List Ty} {routes : List (Option WireRoute)} {c : List (Point evmTarget EvmLabel)}
    (h : opBoxCode ops w i o B routes = some c) :
    ∃ tc, (S.inVals o).length + ops.extra o + B.length ≤ 1024 ∧
      transferAt w B.length (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
      c = .label (boxLabel i 0 ((S.inVals o).length + B.length)) ::
        (ops.code o (Entry.words B.length) (.inner i) ++ tc) := by
  unfold opBoxCode at h
  split at h
  · rename_i hdepth
    split at h
    · cases h
    · rename_i tc htc
      cases h
      exact ⟨tc, hdepth, htc, rfl⟩
  · cases h

/-- The code after a box with shared code, for one bypass case: its label and the code of the
route of the case. -/
theorem afterCase_eq_some {w : WiringDiagram S} {i : Nat} {o : S.Op} {b : Nat}
    {routes : List (Option WireRoute)} {m : Nat} {B : List Ty}
    {c : List (Point evmTarget EvmLabel)} (h : afterCase w i o b routes m B = some c) :
    B.length = b ∧ ∃ tc, transferAt w b (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some tc ∧
      c = .label (afterLabel i m ((S.outVals o).length + b)) :: tc := by
  unfold afterCase at h
  split at h
  · rename_i hb
    split at h
    · cases h
    · rename_i tc htc
      cases h
      exact ⟨hb, tc, htc, rfl⟩
  · cases h

/-- The code of an operation box with shared code: its label, the code of the operation, the
return, and the code after the box for each bypass case. -/
theorem sharedBoxCode_eq_some {ops : OpCode S} {w : WiringDiagram S} {i : Nat} {o : S.Op}
    {b : Nat} {cases : List (List Ty)} {routes : List (Option WireRoute)}
    {c : List (Point evmTarget EvmLabel)} (h : sharedBoxCode ops w i o b cases routes = some c) :
    ∃ rc ac, (S.inVals o).length + ops.extra o + (b + 1) ≤ 1024 ∧
      returnCode (afterLabels i ((S.outVals o).length + b) 0 cases) (S.outVals o).length =
        some rc ∧
      concatCases (afterCase w i o b routes) 0 cases = some ac ∧
      c = .label (sharedLabel i (S.inVals o).length ((S.outVals o).length + b) b) ::
        (ops.code o (.ret ((S.outVals o).length + b) :: Entry.words b) (.inner i) ++
          (rc ++ ac)) := by
  unfold sharedBoxCode at h
  split at h
  · rename_i hdepth
    split at h
    · cases h
    · rename_i rc hrc
      split at h
      · cases h
      · rename_i ac hac
        cases h
        exact ⟨rc, ac, hdepth, hrc, hac, rfl⟩
  · cases h

/-- The code of a bypass case of a branch box: its label, the jump on the flag, the code of the
route of a false flag, the label of a true flag, and the code of its route. -/
theorem branchCase_eq_some {w : WiringDiagram S} {i : Nat} {boolTy : Ty}
    {routes : List (Option WireRoute)} {m : Nat} {B : List Ty}
    {c : List (Point evmTarget EvmLabel)} (h : branchCase w i boolTy routes m B = some c) :
    ∃ tT tF, B.length + 2 ≤ 1024 ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
      c = .label (boxLabel i m (1 + B.length)) :: .jump .iftrue (takenLabel i m B.length) ::
        (tF ++ .label (takenLabel i m B.length) :: tT) := by
  unfold branchCase at h
  split at h
  · rename_i hdepth
    split at h
    · cases h
    · rename_i tT htT
      split at h
      · cases h
      · rename_i tF htF
        cases h
        exact ⟨tT, tF, hdepth, htT, htF, rfl⟩
  · cases h

/-- The listing of a lowered diagram: the code of the entry route, the code of the boxes, and
the label of the exit, with the checks of the listing. -/
theorem lowerDiagram_eq_some {ops : OpCode S} {w : WiringDiagram S}
    {l : List (Point evmTarget EvmLabel)} (h : lowerDiagram ops w = some l) :
    ∃ ec bc, transferAt w 0 (w.outerIn.portCount 0) w.entry 0 = some ec ∧
      concatCases (lowerBox ops w) 0 w.boxes = some bc ∧
      l = ec ++ (bc ++ [.label (exitLabel w)]) ∧
      listingOk (Entry.words (w.outerIn.portCount 0)) (Entry.words (w.outerOut.portCount 0))
        l = true := by
  unfold lowerDiagram at h
  split at h
  · split at h
    · cases h
    · rename_i ec hec
      split at h
      · cases h
      · rename_i bc hbc
        split at h
        · rename_i hok
          cases h
          exact ⟨ec, bc, hec, hbc, rfl, hok⟩
        · cases h
  · cases h

/-! ### Landings -/

/-- The sources in the order of a landing have the number of the sources. -/
theorem EvmLower.Landing.length_order (lg : Landing) (P : List Nat) :
    (lg.order P).length = P.length := by
  unfold Landing.order
  cases lg.ret with
  | none =>
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  | some _ =>
    simp only [List.length_append, length_rotateOnce, List.length_drop, List.length_take]
    omega

/-- Each source in the order of a landing is a source. -/
theorem EvmLower.Landing.mem_order {lg : Landing} {P : List Nat} {i : Nat}
    (h : i ∈ lg.order P) :
    i ∈ P := by
  unfold Landing.order at h
  cases hret : lg.ret with
  | none =>
    rw [hret] at h
    cases List.mem_append.mp h with
    | inl hd => exact List.mem_of_mem_drop hd
    | inr ht => exact List.mem_of_mem_take ht
  | some _ =>
    rw [hret] at h
    cases List.mem_append.mp h with
    | inl hd => exact List.mem_of_mem_drop (mem_rotateOnce.mp hd)
    | inr ht => exact List.mem_of_mem_take ht

/-- The landing of a bypass case of a branch box. -/
theorem boxLanding_branch {i m : Nat} {bspec : BoxSpec S} {boolTy : Ty} {lg : Landing}
    (hkind : bspec.kind = .branch boolTy) (h : boxLanding i m bspec = some lg) :
    ∃ B, nth? bspec.bypass m = some B ∧
      lg = ⟨boxLabel i m (1 + B.length), B.length, 1, none⟩ := by
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  unfold boxLanding at h
  cases hB : nth? bypass m with
  | none => simp only [hB] at h; cases h
  | some B =>
    simp only [hB] at h
    cases h
    exact ⟨B, rfl, rfl⟩

/-- The landing of a bypass case of an operation box: the label of the box for one bypass
case, and the label of the shared code with the label after the box for more cases. -/
theorem boxLanding_op {i m : Nat} {bspec : BoxSpec S} {o : S.Op} {lg : Landing}
    (hkind : bspec.kind = .op o) (h : boxLanding i m bspec = some lg) :
    ∃ B, nth? bspec.bypass m = some B ∧
      ((∃ B₀, bspec.bypass = [B₀] ∧
          lg = ⟨boxLabel i 0 ((S.inVals o).length + B₀.length), B.length,
            (S.inVals o).length, none⟩) ∨
        (∃ B₀ B₁ Bs, bspec.bypass = B₀ :: B₁ :: Bs ∧
          lg = ⟨sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length) B₀.length,
            B.length, (S.inVals o).length,
            some (afterLabel i m ((S.outVals o).length + B₀.length))⟩)) := by
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  unfold boxLanding at h
  cases hB : nth? bypass m with
  | none => simp only [hB] at h; cases h
  | some B =>
    simp only [hB] at h
    cases bypass with
    | nil => cases hB
    | cons B₀ rest =>
      cases rest with
      | nil =>
        cases h
        exact ⟨B, rfl, .inl ⟨B₀, rfl, rfl⟩⟩
      | cons B₁ Bs =>
        cases h
        exact ⟨B, rfl, .inr ⟨B₀, B₁, Bs, rfl, rfl⟩⟩

end Equations

/-! ### The soundness of the code of an operation -/

section Simulation

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

/-- The code of the operation `o` is sound for the semantics `sem`, the encoding `enc` of a
value as a word, and the relation `Rel` between a state and the storage of the machine. The
code is placed in a program, with the operands on top of the words `rest`. Where the operation
has a result, the machine goes through the code to the results on top of `rest`, with the same
memory and a storage related to the new state. Where the operation stops the run, the run of
the machine ends with a revert. -/
structure OpCode.Sound (ops : OpCode S) (sem : OpSem S Val Part) (enc : Tagged Val → Nat)
    (Rel : State Part → (Nat → Nat) → Prop) (cd : CallData) (o : S.Op) : Prop where
  ok : ∀ {addr : EvmLabel → Nat} {code : List Opcode}
      {before : List (Point evmTarget EvmLabel)} {ψ : List Entry} {key : Nat → BlockKey}
      {args outs : List (Tagged Val)} {s s' : State Part} {σ : Nat → Nat} {rest mem : List Nat},
      Placed addr code before (ops.code o ψ key) →
      sem.stepOutcome o args s = .ok (outs, s') → Rel s σ →
      args.length + ops.extra o + rest.length ≤ 1024 →
      ∃ σ', Rel s' σ' ∧ Machine.Goes cd code
        ⟨(assembleAt addr before).length, args.map enc ++ rest, mem, σ⟩
        ⟨(assembleAt addr (before ++ ops.code o ψ key)).length, outs.map enc ++ rest, mem, σ'⟩
  stop : ∀ {addr : EvmLabel → Nat} {code : List Opcode}
      {before : List (Point evmTarget EvmLabel)} {ψ : List Entry} {key : Nat → BlockKey}
      {args : List (Tagged Val)} {s : State Part} {σ : Nat → Nat} {rest mem : List Nat},
      Placed addr code before (ops.code o ψ key) →
      sem.stepOutcome o args s = .stop → Rel s σ →
      args.length + ops.extra o + rest.length ≤ 1024 →
      ∃ g, Machine.Ends cd code
        ⟨(assembleAt addr before).length, args.map enc ++ rest, mem, σ⟩ g none

/-! ### The machine at a configuration of a diagram -/

/-- The stack of the machine at a landing with the values `vals`: the other values on top of
the bypass values, and for a box with shared code the address of the label after the box
between them. -/
def landingStack (enc : Tagged Val → Nat) (addr : EvmLabel → Nat) (lg : Landing)
    (vals : List (Tagged Val)) : List Nat :=
  match lg.ret with
  | none => (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
  | some ℓ => (vals.drop lg.bypass).map enc ++ addr ℓ :: (vals.take lg.bypass).map enc

/-- The stack of the machine before the jump to a landing with the values `vals`. -/
def jumpStack (enc : Tagged Val → Nat) (lg : Landing) (vals : List (Tagged Val)) : List Nat :=
  match lg.ret with
  | none => (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
  | some _ => rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc

/-- The machine `M` is at the configuration `cfg` of the diagram: after the `JUMPDEST` of the
landing of its destination, with the stack of the landing, the memory `mem`, and a storage
related to the state. -/
def Sim (w : WiringDiagram S) (enc : Tagged Val → Nat) (Rel : State Part → (Nat → Nat) → Prop)
    (addr : EvmLabel → Nat) (code : List Opcode) (mem : List Nat)
    (cfg : WiringDiagram.Config Val Part) (M : Machine) : Prop :=
  ∃ lg k, landing w cfg.dest = some lg ∧ cfg.vals.length = lg.bypass + lg.ins ∧
    jumpTarget code (addr lg.label) = some k ∧ M.pc = k + 1 ∧
    M.stack = landingStack enc addr lg cfg.vals ∧ M.memory = mem ∧ Rel cfg.state M.storage

/-- The code of each box of a diagram is placed in a program, and the label of the exit is the
position of a `JUMPDEST`. -/
structure BoxesPlaced (ops : OpCode S) (w : WiringDiagram S) (addr : EvmLabel → Nat)
    (code : List Opcode) : Prop where
  box : ∀ i bspec, nth? w.boxes i = some bspec →
    ∃ before c, lowerBox ops w i bspec = some c ∧ Placed addr code before c
  exit : addr (exitLabel w) < 2 ^ 16 ∧ ∃ k, jumpTarget code (addr (exitLabel w)) = some k

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {enc : Tagged Val → Nat}
  {Rel : State Part → (Nat → Nat) → Prop} {cd : CallData} {ops : OpCode S}
  {w : WiringDiagram S} {addr : EvmLabel → Nat} {code : List Opcode} {mem : List Nat}

omit [DecidableEq Eff] in
/-- The placed code of a bypass case of a branch box. -/
theorem BoxesPlaced.branch_entry (ctx : BoxesPlaced ops w addr code) {i m : Nat}
    {bspec : BoxSpec S} {boolTy : Ty} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .branch boolTy) (hB : nth? bspec.bypass m = some B) :
    ∃ before routes tT tF, nth? w.afterBox i = some routes ∧ B.length + 2 ≤ 1024 ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
      Placed addr code before
        (.label (boxLabel i m (1 + B.length)) :: .jump .iftrue (takenLabel i m B.length) ::
          (tF ++ .label (takenLabel i m B.length) :: tT)) := by
  obtain ⟨before, c, hc, hP⟩ := ctx.box i bspec hbox
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  unfold lowerBox at hc
  cases hr : nth? w.afterBox i with
  | none => simp only [hr] at hc; cases hc
  | some routes =>
    simp only [hr] at hc
    obtain ⟨X, c', Y, rfl, hf⟩ := concatCases_nth hc hB
    rw [Nat.zero_add] at hf
    obtain ⟨tT, tF, hd, hT, hF, rfl⟩ := branchCase_eq_some hf
    exact ⟨before ++ X, routes, tT, tF, rfl, hd, hT, hF, hP.middle⟩

omit [DecidableEq Eff] in
/-- The placed code of an operation box with one bypass case. -/
theorem BoxesPlaced.op_single_entry (ctx : BoxesPlaced ops w addr code) {i : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .op o) (hby : bspec.bypass = [B]) :
    ∃ before routes tc, nth? w.afterBox i = some routes ∧
      (S.inVals o).length + ops.extra o + B.length ≤ 1024 ∧
      transferAt w B.length (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
      Placed addr code before
        (.label (boxLabel i 0 ((S.inVals o).length + B.length)) ::
          (ops.code o (Entry.words B.length) (.inner i) ++ tc)) := by
  obtain ⟨before, c, hc, hP⟩ := ctx.box i bspec hbox
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  cases hby
  unfold lowerBox at hc
  cases hr : nth? w.afterBox i with
  | none => simp only [hr] at hc; cases hc
  | some routes =>
    simp only [hr] at hc
    obtain ⟨tc, hd, htc, rfl⟩ := opBoxCode_eq_some hc
    exact ⟨before, routes, tc, rfl, hd, htc, hP⟩

omit [DecidableEq Eff] in
/-- The placed code of an operation box with shared code, for the bypass case `m`: the shared
code with its return, and the code after the box for the case. -/
theorem BoxesPlaced.op_shared_entry (ctx : BoxesPlaced ops w addr code) {i m : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B B₀ B₁ : List Ty} {Bs : List (List Ty)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hby : bspec.bypass = B₀ :: B₁ :: Bs) (hB : nth? bspec.bypass m = some B) :
    ∃ before before' routes rc tc, nth? w.afterBox i = some routes ∧
      (S.inVals o).length + ops.extra o + (B₀.length + 1) ≤ 1024 ∧
      returnCode (afterLabels i ((S.outVals o).length + B₀.length) 0 (B₀ :: B₁ :: Bs))
        (S.outVals o).length = some rc ∧ B.length = B₀.length ∧
      transferAt w B₀.length (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some tc ∧
      Placed addr code before
        (.label (sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length)
            B₀.length) ::
          (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
            (.inner i) ++ rc)) ∧
      Placed addr code before'
        (.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc) := by
  obtain ⟨before, c, hc, hP⟩ := ctx.box i bspec hbox
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  cases hby
  unfold lowerBox at hc
  cases hr : nth? w.afterBox i with
  | none => simp only [hr] at hc; cases hc
  | some routes =>
    simp only [hr] at hc
    obtain ⟨rc, ac, hd, hrc, hac, rfl⟩ := sharedBoxCode_eq_some hc
    obtain ⟨X, c', Y, rfl, hf⟩ := concatCases_nth hac hB
    rw [Nat.zero_add] at hf
    obtain ⟨hlen, tc, htc, rfl⟩ := afterCase_eq_some hf
    have h₁ : Placed addr code before
        ((Point.label (sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length)
            B₀.length) ::
          (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
            (.inner i) ++ rc)) ++
          (X ++ Point.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc ++ Y)) := by
      simpa only [List.cons_append, List.append_assoc] using hP
    have h₂ : Placed addr code before
        ((Point.label (sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length)
            B₀.length) ::
          (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
            (.inner i) ++ (rc ++ X))) ++
          (Point.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc) ++ Y) := by
      simpa only [List.cons_append, List.append_assoc] using hP
    exact ⟨before, _, routes, rc, tc, rfl, hd, hrc, hlen, htc, h₁.left, h₂.middle⟩

omit [DecidableEq Eff] in
/-- The label of a landing is below `2 ^ 16` and is the position of a `JUMPDEST`, and the label
after a box with shared code is below `2 ^ 16`. -/
theorem BoxesPlaced.landing_bound (ctx : BoxesPlaced ops w addr code) {d : Dest} {lg : Landing}
    (h : landing w d = some lg) :
    (addr lg.label < 2 ^ 16 ∧ ∃ k, jumpTarget code (addr lg.label) = some k) ∧
      ∀ ℓ, lg.ret = some ℓ → addr ℓ < 2 ^ 16 := by
  cases d with
  | exit c =>
    cases c with
    | zero =>
      cases h
      exact ⟨ctx.exit, fun ℓ hℓ => by cases hℓ⟩
    | succ c => cases h
  | box i m c =>
    unfold landing at h
    cases hb : nth? w.boxes i with
    | none => simp only [hb] at h; cases h
    | some bspec =>
      simp only [hb] at h
      cases hkind : bspec.kind with
      | branch boolTy =>
        obtain ⟨B, hB, rfl⟩ := boxLanding_branch hkind h
        obtain ⟨before, routes, tT, tF, _, _, _, _, hP⟩ := ctx.branch_entry hb hkind hB
        exact ⟨⟨hP.label_at.1, _, hP.label_at.2⟩, fun ℓ hℓ => by cases hℓ⟩
      | op o =>
        obtain ⟨B, hB, hcase⟩ := boxLanding_op hkind h
        rcases hcase with ⟨B₀, hby, rfl⟩ | ⟨B₀, B₁, Bs, hby, rfl⟩
        · obtain ⟨before, routes, tc, _, _, _, hP⟩ := ctx.op_single_entry hb hkind hby
          exact ⟨⟨hP.label_at.1, _, hP.label_at.2⟩, fun ℓ hℓ => by cases hℓ⟩
        · obtain ⟨before, before', routes, rc, tc, _, _, _, _, _, hPs, hPa⟩ :=
            ctx.op_shared_entry hb hkind hby hB
          refine ⟨⟨hPs.label_at.1, _, hPs.label_at.2⟩, fun ℓ hℓ => ?_⟩
          cases hℓ
          exact hPa.label_at.1

/-! ### Routes -/

omit [DecidableEq Eff] in
/-- The words at the sources of a route, in the order of a landing, are the stack before the
jump to the landing. -/
theorem gather_order {lg : Landing} {vals : List (Tagged Val)} {Lm P : List Nat}
    (h : vals.map enc = gather Lm P) : gather Lm (lg.order P) = jumpStack enc lg vals := by
  unfold Landing.order jumpStack
  cases lg.ret with
  | none =>
    show gather Lm (P.drop lg.bypass ++ P.take lg.bypass) =
      (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
    rw [gather_append, List.map_append, List.map_drop, List.map_take, h]
    unfold gather
    rw [List.map_drop, List.map_take]
  | some _ =>
    show gather Lm (rotateOnce (P.drop lg.bypass) ++ P.take lg.bypass) =
      rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc
    rw [gather_append, List.map_drop, List.map_take, h]
    unfold gather
    rw [← rotateOnce_map, List.map_drop, List.map_take]

omit [DecidableEq Eff] in
/-- The jump to a landing: from the stack before the jump to the stack of the landing, after
the `JUMPDEST` of its label. -/
theorem EvmLower.Landing.jump_goes {lg : Landing}
    {jc before : List (Point evmTarget EvmLabel)}
    (hj : lg.jump = some jc) (hP : Placed addr code before jc) {k : Nat}
    (ha : addr lg.label < 2 ^ 16) (hk : jumpTarget code (addr lg.label) = some k)
    (hret : ∀ ℓ, lg.ret = some ℓ → addr ℓ < 2 ^ 16) {vals : List (Tagged Val)}
    (hlen : vals.length = lg.bypass + lg.ins) (hb : vals.length + 2 ≤ 1024) {σ : Nat → Nat} :
    Machine.Goes cd code ⟨pcAfter addr before, jumpStack enc lg vals, mem, σ⟩
      ⟨k + 1, landingStack enc addr lg vals, mem, σ⟩ := by
  obtain ⟨label, bypass, ins, ret⟩ := lg
  simp only at hlen ha hk hret
  have hdrop : (vals.drop bypass).length = ins := by
    rw [List.length_drop]
    omega
  have htake : (vals.take bypass).length = bypass := by
    rw [List.length_take]
    omega
  cases ret with
  | none =>
    cases hj
    refine hP.goes_goto ha hk ?_
    show ((vals.drop bypass ++ vals.take bypass).map enc).length + 1 ≤ 1024
    rw [List.length_map, List.length_append, hdrop, htake]
    omega
  | some ℓ =>
    have haℓ := hret ℓ rfl
    simp only [Landing.jump] at hj
    cases hsw : swapUnder ins with
    | none => rw [hsw] at hj; cases hj
    | some sw =>
      rw [hsw] at hj
      cases hj
      show Machine.Goes cd code
        ⟨pcAfter addr before,
          rotateOnce ((vals.drop bypass).map enc) ++ (vals.take bypass).map enc, mem, σ⟩
        ⟨k + 1, (vals.drop bypass).map enc ++ addr ℓ :: (vals.take bypass).map enc, mem, σ⟩
      have hX : ((vals.drop bypass).map enc).length = ins := by rw [List.length_map, hdrop]
      have hY : ((vals.take bypass).map enc).length = bypass := by rw [List.length_map, htake]
      generalize (vals.drop bypass).map enc = X at hX ⊢
      generalize (vals.take bypass).map enc = Y at hY ⊢
      subst hX
      have hpush := hP.goes_pushLabel (cd := cd) (st := rotateOnce X ++ Y) (mem := mem) (σ := σ)
        haℓ (by rw [List.length_append, length_rotateOnce]; omega)
      refine hpush.trans ?_
      cases X with
      | nil =>
        cases hsw
        exact hP.tail.goes_goto ha hk (by
          show (addr ℓ :: Y).length + 1 ≤ 1024
          rw [List.length_cons]
          omega)
      | cons x t =>
        simp only [swapUnder, List.length_cons] at hsw
        cases hso : swapOpcode t.length with
        | none => rw [hso] at hsw; cases hsw
        | some sw' =>
          rw [hso] at hsw
          cases hsw
          obtain ⟨hlt, rfl⟩ := swapOpcode_eq_some hso
          have hP' : Placed addr code (before ++ [Point.jump EvmJump.pushLabel ℓ])
              (Point.plain (Opcode.swap ⟨t.length, hlt⟩) :: [Point.jump EvmJump.goto label]) :=
            hP.tail
          have hrot : rotateOnce (x :: t) ++ Y = t ++ x :: Y := List.append_assoc t [x] Y
          rw [hrot]
          rw [List.length_cons] at hlen
          have hswap := Machine.goes_swap (cd := cd) (mem := mem) (σ := σ) ⟨t.length, hlt⟩
            hP'.plain_at (exchange_append (addr ℓ) t x Y) (by
              simp only [List.length_cons, List.length_append]
              omega)
          rw [← pcAfter_plain] at hswap
          refine hswap.trans (hP'.tail.goes_goto ha hk ?_)
          simp only [List.length_cons, List.length_append]
          omega

omit [DecidableEq Eff] in
/-- The code of a route takes the machine from the stack `outs ++ bypass` to the configuration
at the end of the route. -/
theorem BoxesPlaced.transfer_sim (ctx : BoxesPlaced ops w addr code) {b q : Nat} {r : WireRoute}
    {tc before : List (Point evmTarget EvmLabel)} (ht : transfer w b q r = some tc)
    (hP : Placed addr code before tc) {byp outs : List (Tagged Val)} (hb : byp.length = b)
    (hq : outs.length = q) {d : Dest} {vals : List (Tagged Val)}
    (hr : WiringDiagram.routeVals r (byp ++ outs) = some (d, vals)) {s : State Part}
    {σ : Nat → Nat} (hrel : Rel s σ) :
    ∃ M, Machine.Goes cd code ⟨pcAfter addr before, (outs ++ byp).map enc, mem, σ⟩ M ∧
      Sim w enc Rel addr code mem ⟨d, vals, s⟩ M := by
  obtain ⟨lg, sc, jc, hlg, hlen, hdepth, hsh, hjump, rfl⟩ := transfer_eq_some ht
  obtain ⟨hd, hpull⟩ := WiringDiagram.routeVals_eq_some.mp hr
  subst hd
  obtain ⟨hvals, hrange⟩ := pullPorts_gather enc hpull
  have hvlen : vals.length = r.portSrc.length := by
    have hl := congrArg List.length hvals
    rwa [List.length_map, length_gather] at hl
  obtain ⟨⟨ha, k, hk⟩, hret⟩ := ctx.landing_bound hlg
  subst hb hq
  have hshuffle := hP.goes_shuffle (cd := cd) (mem := mem) (σ := σ)
    (st := (outs ++ byp).map enc) (rest := []) hsh
    (by rw [List.length_map, List.length_append, Nat.add_comm])
    (by
      rw [List.length_map, lg.length_order]
      exact Nat.le_of_succ_le (Nat.le_of_succ_le hdepth))
  have hstack : gather ((outs ++ byp).map enc)
      ((lg.order r.portSrc).map (stackIndex byp.length outs.length)) = jumpStack enc lg vals := by
    have hg := gather_stackIndex (byp.map enc) (outs.map enc) (P := lg.order r.portSrc) (by
      intro i hi
      have hlt := hrange i (Landing.mem_order hi)
      rw [List.length_append] at hlt
      rwa [List.length_map, List.length_map])
    rw [List.length_map, List.length_map] at hg
    rw [List.map_append, hg, ← List.map_append]
    exact gather_order hvals
  rw [List.append_nil, List.append_nil, hstack] at hshuffle
  have hjmp := Landing.jump_goes (cd := cd) (enc := enc) (mem := mem) (σ := σ) hjump hP.right
    ha hk hret (hvlen.trans hlen) (by omega)
  exact ⟨_, hshuffle.trans hjmp, lg, k, hlg, hvlen.trans hlen, hk, rfl, rfl, rfl, hrel⟩

/-! ### Boxes -/

omit [DecidableEq Eff] in
/-- The machine at an operation box is at the placed code of the operation, with the inputs on
top of its stack; after the code of the operation, the machine goes through the route of the
box. -/
theorem BoxesPlaced.op_entry (ctx : BoxesPlaced ops w addr code) {i m c : Nat}
    {bspec : BoxSpec S} {o : S.Op} {vals : List (Tagged Val)} {s : State Part} {pc : Nat}
    {st mem' : List Nat} {σ : Nat → Nat} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .op o)
    (hsim : Sim w enc Rel addr code mem ⟨.box i m c, vals, s⟩ ⟨pc, st, mem', σ⟩) :
    ∃ before ψ rest,
      Placed addr code before (ops.code o ψ (.inner i)) ∧ pc = pcAfter addr before ∧
      st = (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.map enc ++ rest ∧
      mem' = mem ∧ Rel s σ ∧
      (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.length + ops.extra o +
        rest.length ≤ 1024 ∧
      ∀ (routes : List (Option WireRoute)) (r : WireRoute) (outs : List (Tagged Val))
        (d' : Dest) (vals' : List (Tagged Val)) (s' : State Part) (σ' : Nat → Nat),
        nth? w.afterBox i = some routes →
        nth? routes (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) =
          some (some r) →
        outs.length = (S.outVals o).length →
        WiringDiagram.routeVals r
          ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs) =
            some (d', vals') →
        Rel s' σ' →
        ∃ M', Machine.Goes cd code
            ⟨pcAfter addr (before ++ ops.code o ψ (.inner i)), outs.map enc ++ rest, mem, σ'⟩
            M' ∧
          Sim w enc Rel addr code mem ⟨d', vals', s'⟩ M' := by
  obtain ⟨lg, k, hlg, hlen, hk, hpc, hstack, hmem, hrel⟩ := hsim
  simp only at hlen hpc hstack hmem hrel
  have hlg' : boxLanding i m bspec = some lg := by
    simpa only [landing, hbox] using hlg
  obtain ⟨B, hB, hcase⟩ := boxLanding_op hkind hlg'
  have hport : bspec.bypass.portCount m = B.length := by
    unfold Boundary.portCount
    rw [hB]
  rw [hport, splitAt_eq]
  subst hpc hstack hmem
  rcases hcase with ⟨B₀, hby, rfl⟩ | ⟨B₀, B₁, Bs, hby, rfl⟩
  · rw [hby] at hB
    cases m with
    | succ m' => cases hB
    | zero =>
      cases hB
      obtain ⟨before, routes, tc, hroutes, hdepth, htc, hP⟩ :=
        ctx.op_single_entry hbox hkind hby
      have hk' := hP.label_at.2
      rw [hk] at hk'
      cases hk'
      simp only at hlen
      have hdrop : (vals.drop B.length).length = (S.inVals o).length := by
        rw [List.length_drop]
        omega
      have htake : (vals.take B.length).length = B.length := by
        rw [List.length_take]
        omega
      refine ⟨before ++ [.label _], Entry.words B.length, (vals.take B.length).map enc,
        hP.tail.left, (pcAfter_label ..).symm, ?_, rfl, hrel, ?_, ?_⟩
      · show (vals.drop B.length ++ vals.take B.length).map enc = _
        rw [List.map_append]
      · show (vals.drop B.length).length + ops.extra o + ((vals.take B.length).map enc).length ≤
          1024
        rw [hdrop, List.length_map, htake]
        exact hdepth
      · intro routes' r outs d' vals' s' σ' hroutes' hroute hq hnext hrel'
        rw [hroutes] at hroutes'
        cases hroutes'
        obtain ⟨r', hr', htr⟩ := transferAt_eq_some htc
        rw [hroute] at hr'
        cases hr'
        have hsim' := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem') htr
          hP.tail.right htake hq hnext hrel'
        rwa [List.map_append] at hsim'
  · obtain ⟨before, before', routes, rc, tc, hroutes, hdepth, hrc, hBlen, htc, hPs, hPa⟩ :=
      ctx.op_shared_entry hbox hkind hby hB
    have hk' := hPs.label_at.2
    rw [hk] at hk'
    cases hk'
    simp only at hlen
    have hdrop : (vals.drop B.length).length = (S.inVals o).length := by
      rw [List.length_drop]
      omega
    have htake : (vals.take B.length).length = B₀.length := by
      rw [List.length_take]
      omega
    obtain ⟨r₀, hr₀, htr⟩ := transferAt_eq_some htc
    obtain ⟨_, _, _, _, _, hdepth', _, _, _⟩ := transfer_eq_some htr
    refine ⟨before ++ [.label _], _,
      addr (afterLabel i m ((S.outVals o).length + B₀.length)) :: (vals.take B.length).map enc,
      hPs.tail.left, (pcAfter_label ..).symm, rfl, rfl, hrel, ?_, ?_⟩
    · show (vals.drop B.length).length + ops.extra o +
        (addr (afterLabel i m ((S.outVals o).length + B₀.length)) ::
          (vals.take B.length).map enc).length ≤ 1024
      rw [hdrop, List.length_cons, List.length_map, htake]
      exact hdepth
    · intro routes' r outs d' vals' s' σ' hroutes' hroute hq hnext hrel'
      rw [hroutes] at hroutes'
      cases hroutes'
      rw [hroute] at hr₀
      cases hr₀
      have hret := hPs.tail.right
      have hland := hPa.label_at.2
      obtain ⟨M', hgo', hsimM⟩ := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd)
        (mem := mem') htr hPa.tail htake hq hnext hrel'
      rw [pcAfter_label, List.map_append] at hgo'
      refine ⟨M', Machine.Goes.trans ?_ hgo', hsimM⟩
      have hYlen : ((vals.take B.length).map enc).length ≤ 1022 := by
        rw [List.length_map, htake]
        omega
      rw [← hq] at hrc hdepth'
      cases outs with
      | nil =>
        cases hrc
        exact Machine.goes_jump (st := (vals.take B.length).map enc) hret.ret_at hland
          (by omega)
      | cons v outs' =>
        cases outs' with
        | nil =>
          cases hrc
          have hjump := hret.tail.ret_at
          rw [pcAfter_plain] at hjump
          exact (Machine.goes_swap (st' := addr (afterLabel i m ((S.outVals o).length +
              B₀.length)) :: enc v :: (vals.take B.length).map enc) ⟨0, by decide⟩
              hret.plain_at rfl (by simp only [List.length_cons]; omega)).trans
            (Machine.goes_jump (st := enc v :: (vals.take B.length).map enc) hjump
              hland (by simp only [List.length_cons]; omega))
        | cons _ _ => cases hrc

/-! ### The simulation of the steps of a diagram -/

/-- One step of the diagram is a run of the machine. -/
theorem BoxesPlaced.step_sim (ctx : BoxesPlaced ops w addr code)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {cfg cfg' : WiringDiagram.Config Val Part}
    (hstep : WiringDiagram.Step sem asBool w cfg cfg') {M : Machine}
    (hsim : Sim w enc Rel addr code mem cfg M) :
    ∃ M', Machine.Goes cd code M M' ∧ Sim w enc Rel addr code mem cfg' M' := by
  obtain ⟨pc, st, mem', σ⟩ := M
  cases hstep with
  | @op i m c bspec routes o vals outs vals' s s' r d' hbox hroutes hkind hstep hroute hnext =>
    have hbox' : nth? w.boxes i = some bspec := by rw [nth?_eq_getElem?]; exact hbox
    obtain ⟨before, ψ, rest, hP, rfl, rfl, rfl, hrel, hdepth, hcont⟩ :=
      ctx.op_entry (cd := cd) hbox' hkind hsim
    have hsound := hops bspec (List.mem_of_getElem? hbox) o hkind
    have hout := (sem.stepGlobal_eq_some_iff o _ s (outs, s')).mp hstep
    obtain ⟨σ', hrel', hgo⟩ := hsound.ok (rest := rest) (mem := mem') hP hout hrel hdepth
    have hq : outs.length = (S.outVals o).length := by
      unfold OpSem.stepGlobal at hstep
      cases he : sem.eval o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2
          (readFootprint s (S.effects o)) with
      | none => rw [he] at hstep; cases hstep
      | some res =>
        rw [he] at hstep
        cases hstep
        exact harity _ _ _ _ _ he
    obtain ⟨M', hgo', hsim'⟩ := hcont routes r outs d' vals' s' σ'
      (by rw [nth?_eq_getElem?]; exact hroutes) (by rw [nth?_eq_getElem?]; exact hroute) hq
      hnext hrel'
    exact ⟨M', hgo.trans hgo', hsim'⟩
  | @branch i m c bspec routes boolTy vals vals' v b s r d' hbox hroutes hkind hin hbool hroute
      hnext =>
    have hbox' : nth? w.boxes i = some bspec := by rw [nth?_eq_getElem?]; exact hbox
    obtain ⟨lg, k, hlg, hlen, hk, hpc, hstack, hmem, hrel⟩ := hsim
    simp only at hlen hpc hstack hmem hrel
    have hlg' : boxLanding i m bspec = some lg := by
      simpa only [landing, hbox'] using hlg
    obtain ⟨B, hB, rfl⟩ := boxLanding_branch hkind hlg'
    have hport : bspec.bypass.portCount m = B.length := by
      unfold Boundary.portCount
      rw [hB]
    rw [hport, splitAt_eq] at hin hnext
    simp only at hin hnext hlen
    subst hpc hstack hmem
    obtain ⟨before, routes', tT, tF, hroutes', hdepth, hT, hF, hP⟩ :=
      ctx.branch_entry hbox' hkind hB
    have hroutes'' : nth? w.afterBox i = some routes := by
      rw [nth?_eq_getElem?]
      exact hroutes
    rw [hroutes'] at hroutes''
    cases hroutes''
    have hk' := hP.label_at.2
    rw [hk] at hk'
    cases hk'
    have hstk : landingStack enc addr ⟨boxLabel i m (1 + B.length), B.length, 1, none⟩ vals =
        enc v :: (vals.take B.length).map enc := by
      show (vals.drop B.length ++ vals.take B.length).map enc = _
      rw [hin]
      rfl
    rw [hstk, ← pcAfter_label addr before (boxLabel i m (1 + B.length))]
    have htake : (vals.take B.length).length = B.length := by
      rw [List.length_take]
      omega
    have hP₁ := hP.tail
    have hℓt := hP₁.tail.right.label_at
    have hYlen : ((vals.take B.length).map enc).length + 2 ≤ 1024 := by
      rw [List.length_map, htake]
      exact hdepth
    cases b with
    | false =>
      have hz : enc v = 0 := by
        have hiff := hasBool v false hbool
        cases hv : enc v with
        | zero => rfl
        | succ n => exact Bool.noConfusion (hiff.mp (by rw [hv]; exact Nat.succ_ne_zero n))
      rw [hz]
      obtain ⟨r', hr', htr⟩ := transferAt_eq_some hF
      have hroute' : nth? routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) =
            some (some r) := by
        rw [nth?_eq_getElem?]
        exact hroute
      rw [hroute'] at hr'
      cases hr'
      have hskip := hP₁.goes_iftrue_skipped (cd := cd) (st := (vals.take B.length).map enc)
        (mem := mem') (σ := σ) hℓt.1 hYlen
      obtain ⟨M', hgo', hsimM⟩ := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd)
        (mem := mem') (outs := []) htr hP₁.tail.left htake rfl
        (by rw [List.append_nil]; exact hnext) hrel
      exact ⟨M', hskip.trans hgo', hsimM⟩
    | true =>
      have hnz : enc v ≠ 0 := (hasBool v true hbool).mpr rfl
      obtain ⟨r', hr', htr⟩ := transferAt_eq_some hT
      have hroute' : nth? routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) =
            some (some r) := by
        rw [nth?_eq_getElem?]
        exact hroute
      rw [hroute'] at hr'
      cases hr'
      have htaken := hP₁.goes_iftrue_taken (cd := cd) (st := (vals.take B.length).map enc)
        (mem := mem') (σ := σ) hℓt.1 hℓt.2 hnz hYlen
      obtain ⟨M', hgo', hsimM⟩ := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd)
        (mem := mem') (outs := []) htr hP₁.tail.right.tail htake rfl
        (by rw [List.append_nil]; exact hnext) hrel
      rw [pcAfter_label] at hgo'
      exact ⟨M', htaken.trans hgo', hsimM⟩

/-- A sequence of steps of the diagram is a run of the machine. -/
theorem BoxesPlaced.steps_sim (ctx : BoxesPlaced ops w addr code)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {cfg cfg' : WiringDiagram.Config Val Part}
    (hsteps : WiringDiagram.Steps sem asBool w cfg cfg') :
    ∀ {M : Machine}, Sim w enc Rel addr code mem cfg M →
      ∃ M', Machine.Goes cd code M M' ∧ Sim w enc Rel addr code mem cfg' M' := by
  induction hsteps with
  | refl c => exact fun {M} h => ⟨M, .refl M, h⟩
  | head hstep _ ih =>
    intro M h
    obtain ⟨M₁, hg₁, h₁⟩ := ctx.step_sim hasBool harity hops hstep h
    obtain ⟨M₂, hg₂, h₂⟩ := ih h₁
    exact ⟨M₂, hg₁.trans hg₂, h₂⟩

/-- At an operation that stops the run of the diagram, the run of the machine ends with a
revert. -/
theorem BoxesPlaced.stop_sim (ctx : BoxesPlaced ops w addr code)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {cfg : WiringDiagram.Config Val Part} (hstop : WiringDiagram.StopsAt sem w cfg)
    {M : Machine} (hsim : Sim w enc Rel addr code mem cfg M) :
    ∃ g, Machine.Ends cd code M g none := by
  obtain ⟨i, m, c, bspec, o, hd, hbox, hkind, hstop⟩ := hstop
  obtain ⟨d, vals, s⟩ := cfg
  simp only at hd hstop
  subst hd
  obtain ⟨pc, st, mem', σ⟩ := M
  have hbox' : nth? w.boxes i = some bspec := by rw [nth?_eq_getElem?]; exact hbox
  obtain ⟨before, ψ, rest, hP, rfl, rfl, rfl, hrel, hdepth, _⟩ :=
    ctx.op_entry (cd := cd) hbox' hkind hsim
  exact (hops bspec (List.mem_of_getElem? hbox) o hkind).stop hP hstop hrel hdepth

end Simulation

/-! ### The listing of a lowered diagram -/

section Checked

variable {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S} {w : WiringDiagram S}
  {l : List (Point evmTarget EvmLabel)}

/-- A list that passes the check `distinct` has no element two times. -/
theorem distinct_nodup {α : Type} [DecidableEq α] : ∀ {xs : List α},
    distinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, distinct_nodup h.2⟩

/-- The checks of the listing of a lowered diagram. -/
theorem lowerDiagram_listingOk (h : lowerDiagram ops w = some l) :
    listingOk (Entry.words (w.outerIn.portCount 0)) (Entry.words (w.outerOut.portCount 0))
      l = true := by
  obtain ⟨_, _, _, _, _, hok⟩ := lowerDiagram_eq_some h
  exact hok

/-- The listing of a lowered diagram has a type from the words of the input case to the words
of the output case. -/
theorem lowerDiagram_wellShaped (h : lowerDiagram ops w = some l) :
    wellShaped Prod.snd (Entry.words (w.outerIn.portCount 0))
      (Entry.words (w.outerOut.portCount 0)) l = true := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true] at hok
  exact hok.1.1.1.1

/-- The listing of a lowered diagram binds no key two times. -/
theorem lowerDiagram_keys_nodup (h : lowerDiagram ops w = some l) :
    ((binders l).map Prod.fst).Nodup := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true] at hok
  exact distinct_nodup hok.1.1.1.2

/-- The listing of a lowered diagram binds no label two times. -/
theorem lowerDiagram_binders_nodup (h : lowerDiagram ops w = some l) : (binders l).Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ hne hab => hne (congrArg Prod.fst hab))
    (lowerDiagram_keys_nodup h)

/-- The listing of a lowered diagram binds each label that it has a reference to. -/
theorem lowerDiagram_references (h : lowerDiagram ops w = some l) :
    ∀ ℓ ∈ references l, ℓ ∈ binders l := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hok
  exact hok.1.1.2

/-- The listing of a lowered diagram binds no key of the code around a diagram. -/
theorem lowerDiagram_binders_inner (h : lowerDiagram ops w = some l) :
    ∀ ℓ ∈ binders l, ℓ.1.isOuter = false := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
  exact hok.1.2

/-- The size of the listing of a lowered diagram is below `2 ^ 16`. -/
theorem lowerDiagram_size (h : lowerDiagram ops w = some l) : listingSize l < 2 ^ 16 := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

/-- A listing around the listing of a lowered diagram binds no label two times, when the code
around the diagram binds no label two times and each key that it binds is a key of the code
around a diagram. -/
theorem lowerDiagram_nodup_around (h : lowerDiagram ops w = some l)
    {pre post : List (Point evmTarget EvmLabel)}
    (hnodup : (binders pre ++ binders post).Nodup)
    (houter : ∀ ℓ ∈ binders pre ++ binders post, ℓ.1.isOuter = true) :
    (binders (pre ++ l ++ post)).Nodup := by
  have hl := lowerDiagram_binders_nodup h
  have hinner := lowerDiagram_binders_inner h
  obtain ⟨hpre, hpost, hpp⟩ := List.nodup_append.mp hnodup
  have hne : ∀ a ∈ binders pre ++ binders post, ∀ b ∈ binders l, a ≠ b := by
    intro a ha b hb hab
    have h₁ := houter a ha
    rw [hab, hinner b hb] at h₁
    cases h₁
  rw [binders_append, binders_append]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hpre, hl, ?_⟩, hpost, ?_⟩
  · exact fun a ha b hb => hne a (List.mem_append_left _ ha) b hb
  · intro a ha b hb
    cases List.mem_append.mp ha with
    | inl ha' => exact hpp a ha' b hb
    | inr ha' => exact fun hab => hne b (List.mem_append_right _ hb) a ha' hab.symm

end Checked

/-! ### The theorems -/

section Theorems

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → (Nat → Nat) → Prop} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {code : List Opcode}
  {l pre : List (Point evmTarget EvmLabel)}

omit [DecidableEq Eff] in
/-- The code of each box of a lowered diagram is placed where the listing of the diagram is
placed. -/
theorem boxesPlaced_of_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l) : BoxesPlaced ops w addr code := by
  obtain ⟨ec, bc, hec, hbc, rfl, _⟩ := lowerDiagram_eq_some hl
  refine ⟨fun i bspec hbox => ?_, ?_⟩
  · obtain ⟨X, c, Y, rfl, hc⟩ := concatCases_nth hbc hbox
    rw [Nat.zero_add] at hc
    have h' : Placed addr code pre ((ec ++ X) ++ c ++ (Y ++ [.label (exitLabel w)])) := by
      simpa only [List.append_assoc] using hP
    exact ⟨pre ++ (ec ++ X), c, hc, h'.middle⟩
  · have h := hP.label (ec ++ bc) (exitLabel w) [] (by simp only [List.append_assoc])
    exact ⟨h.1, _, h.2⟩

omit [DecidableEq Eff] in
/-- The index after the `JUMPDEST` of the exit label is the index after the listing. -/
theorem lowerDiagram_exit_pc (hl : lowerDiagram ops w = some l) (hP : Placed addr code pre l)
    {k : Nat} (hk : jumpTarget code (addr (exitLabel w)) = some k) :
    k + 1 = pcAfter addr (pre ++ l) := by
  obtain ⟨ec, bc, _, _, rfl, _⟩ := lowerDiagram_eq_some hl
  have h := (hP.label (ec ++ bc) (exitLabel w) [] (by simp only [List.append_assoc])).2
  rw [hk] at h
  cases h
  rw [← pcAfter_label addr (pre ++ (ec ++ bc)) (exitLabel w)]
  simp only [List.append_assoc]

omit [DecidableEq Eff] in
/-- The code of the entry route takes the machine from the input values to the first
configuration of a run. -/
theorem lowerDiagram_entry_sim (hl : lowerDiagram ops w = some l) (hP : Placed addr code pre l)
    {inVals : List (Tagged Val)} (hin : inVals.length = w.outerIn.portCount 0)
    {r : WireRoute} {d : Dest} {vals : List (Tagged Val)}
    (hentry : w.entry[0]? = some (some r))
    (hroute : WiringDiagram.routeVals r inVals = some (d, vals)) {s : State Part}
    {σ : Nat → Nat} (hrel : Rel s σ) {mem : List Nat} :
    ∃ M, Machine.Goes cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩ M ∧
      Sim w enc Rel addr code mem ⟨d, vals, s⟩ M := by
  have ctx := boxesPlaced_of_placed hl hP
  obtain ⟨ec, bc, hec, hbc, rfl, _⟩ := lowerDiagram_eq_some hl
  obtain ⟨r', hr', htr⟩ := transferAt_eq_some hec
  have hentry' : nth? w.entry 0 = some (some r) := by
    rw [nth?_eq_getElem?]
    exact hentry
  rw [hentry'] at hr'
  cases hr'
  have h := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem) (byp := [])
    (outs := inVals) htr hP.left rfl hin hroute hrel
  rwa [List.append_nil] at h

/-- A run of a diagram is a run of the machine through the placed listing of the diagram:
from the first opcode of the listing with the input values as the stack to the first opcode
after the listing with the output values as the stack. -/
theorem lowerDiagram_runs_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hrel : Rel s σ) :
    ∃ σ', Rel s' σ' ∧ Machine.Goes cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩
      ⟨pcAfter addr (pre ++ l), outVals.map enc, mem, σ'⟩ := by
  obtain ⟨r, d, vals, hentry, hroute, hsteps⟩ := hruns
  have ctx := boxesPlaced_of_placed hl hP
  obtain ⟨M, hgo, hsim⟩ := lowerDiagram_entry_sim (enc := enc) (Rel := Rel) (cd := cd)
    (mem := mem) hl hP hin hentry hroute hrel
  obtain ⟨M', hgo', hsim'⟩ := ctx.steps_sim hasBool harity hops hsteps hsim
  obtain ⟨pc, st, mem', σ'⟩ := M'
  obtain ⟨lg, k, hlg, hlen, hk, hpc, hstack, hmem, hrel'⟩ := hsim'
  simp only at hpc hstack hmem hrel'
  cases hlg
  have hst : landingStack enc addr ⟨exitLabel w, 0, w.outerOut.portCount 0, none⟩ outVals =
      outVals.map enc := by
    show (outVals.drop 0 ++ outVals.take 0).map enc = _
    rw [List.drop_zero, List.take_zero, List.append_nil]
  rw [hst] at hstack
  rw [hpc, hstack, hmem, lowerDiagram_exit_pc hl hP hk] at hgo'
  exact ⟨σ', hrel', hgo.trans hgo'⟩

/-- A run of a diagram to an operation that stops is a run of the machine, from the first
opcode of the placed listing of the diagram, that ends with a revert. -/
theorem lowerDiagram_stops_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hrel : Rel s σ) :
    ∃ g, Machine.Ends cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩ g none := by
  obtain ⟨r, d, vals, cfg, hentry, hroute, hsteps, hstop⟩ := hstops
  have ctx := boxesPlaced_of_placed hl hP
  obtain ⟨M, hgo, hsim⟩ := lowerDiagram_entry_sim (enc := enc) (Rel := Rel) (cd := cd)
    (mem := mem) hl hP hin hentry hroute hrel
  obtain ⟨M', hgo', hsim'⟩ := ctx.steps_sim hasBool harity hops hsteps hsim
  exact (hgo.trans hgo').ends (ctx.stop_sim hops hstop hsim')

variable {post : List (Point evmTarget EvmLabel)}

/-- Semantic preservation of the lowering, for a run to the exit. The listing `l` of the
diagram is a part of a listing `pre ++ l ++ post`, with each label of `l` at its address and at
most `2 ^ 16` bytes before the end of `l`. A run of the diagram from the input case `0` to the
exit `0` is a run of the machine from the first opcode of `l`, with the input values as the
stack, to the first opcode of `post`, with the output values as the stack, the same memory, and
a storage related to the final state. -/
theorem lowerDiagram_runs (hl : lowerDiagram ops w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hrel : Rel s σ) :
    ∃ σ', Rel s' σ' ∧ Machine.Goes cd (assembleAt addr (pre ++ l ++ post))
      ⟨(assembleAt addr pre).length, inVals.map enc, mem, σ⟩
      ⟨(assembleAt addr (pre ++ l)).length, outVals.map enc, mem, σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_of_labelsAt post hlabels hsize) hasBool harity hops hin
    hruns hrel

/-- Semantic preservation of the lowering, for a run that stops. In a listing
`pre ++ l ++ post` as in `lowerDiagram_runs`, a run of the diagram from the input case `0` to
an operation that stops is a run of the machine, from the first opcode of `l` with the input
values as the stack, that ends with a revert. -/
theorem lowerDiagram_stops (hl : lowerDiagram ops w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hrel : Rel s σ) :
    ∃ g, Machine.Ends cd (assembleAt addr (pre ++ l ++ post))
      ⟨(assembleAt addr pre).length, inVals.map enc, mem, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_of_labelsAt post hlabels hsize) hasBool harity hops hin
    hstops hrel

omit [DecidableEq Eff] in
/-- The listing of a lowered diagram is placed in its machine code. -/
theorem placed_assemble (hl : lowerDiagram ops w = some l) :
    Placed (fun ℓ => labelOffset ℓ 0 l) (assemble l) [] l := by
  have hlabels : LabelsAt (fun ℓ => labelOffset ℓ 0 ([] ++ l ++ [])) [] l :=
    labelsAt_labelOffset (pre := []) (post := []) (by
      rw [List.append_nil]
      exact lowerDiagram_binders_nodup hl)
  have hP := placed_of_labelsAt (addr := fun ℓ => labelOffset ℓ 0 ([] ++ l ++ [])) []
    hlabels (Nat.le_of_lt (lowerDiagram_size hl))
  have hnil : [] ++ l ++ [] = l := List.append_nil l
  rw [hnil] at hP
  exact hP

/-- Semantic preservation of the lowering for the program `assemble l`, for a run to the
exit: the machine goes from the first opcode with the input values as the stack to the end of
the program with the output values as the stack. -/
theorem lowerDiagram_runs_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hrel : Rel s σ) :
    ∃ σ', Rel s' σ' ∧ Machine.Goes cd (assemble l) ⟨0, inVals.map enc, mem, σ⟩
      ⟨(assemble l).length, outVals.map enc, mem, σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_assemble hl) hasBool harity hops hin hruns hrel

/-- Semantic preservation of the lowering for the program `assemble l`, for a run that stops:
the run of the machine from the first opcode ends with a revert. -/
theorem lowerDiagram_stops_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v b, asBool v = some b → (enc v ≠ 0 ↔ b = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hrel : Rel s σ) :
    ∃ g, Machine.Ends cd (assemble l) ⟨0, inVals.map enc, mem, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_assemble hl) hasBool harity hops hin hstops hrel

end Theorems

/-! ### The storage layout of a program of the EVM signature -/

/-- The storage layout of a program: the keys of its slots, and the base and the length of
each of its arrays. -/
structure Layout where
  /-- The keys of the slots. -/
  slots : List Nat
  /-- The base and the length of each array. -/
  arrays : List (Nat × Nat)

namespace Layout

/-- Two regions of the storage, each with a first key and a length, have no key in common. -/
def apart (a b : Nat × Nat) : Bool :=
  decide (a.2 = 0 ∨ b.2 = 0 ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1)

/-- Each two regions at different positions of a list have no key in common. -/
def pairwiseApart : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => rest.all (apart a) && pairwiseApart rest

/-- The regions of a layout: the key of each slot, and the keys of each array from its base. -/
def regions (L : Layout) : List (Nat × Nat) :=
  L.slots.map (fun k => (k, 1)) ++ L.arrays

/-- The check of a layout: the key of each slot is a word, each array ends at a key that is at
most `2 ^ 256` and has a length that is a word, and the regions are pairwise apart. -/
def ok (L : Layout) : Bool :=
  L.slots.all (fun k => decide (k < wordMod))
    && L.arrays.all (fun p => decide (p.1 + p.2 ≤ wordMod) && decide (p.2 < wordMod))
    && pairwiseApart L.regions

/-- The layout has the slot or the array of the operation. An operation that is not on the
storage has no condition. -/
def covers (L : Layout) : EvmOp → Bool
  | .const _ => true
  | .add => true
  | .sub => true
  | .mul => true
  | .div => true
  | .mod => true
  | .eq => true
  | .lt => true
  | .gt => true
  | .isZero => true
  | .callvalue => true
  | .sload k => L.slots.contains k
  | .sstore k => L.slots.contains k
  | .aload base len => L.arrays.contains (base, len)
  | .astore base len => L.arrays.contains (base, len)
  | .assertNonZero => true

/-- The layout has the slot or the array of the operation of a box. -/
def coversKind (L : Layout) : BoxKind evmSig → Bool
  | .op o => L.covers o
  | .branch _ => true

/-- The layout has the slot or the array of each storage operation of the boxes of a
diagram. -/
def coversDiagram (L : Layout) (w : WiringDiagram evmSig) : Bool :=
  w.boxes.all fun bspec => L.coversKind bspec.kind

/-- The relation of a state and a storage of the machine: the token of each slot of the layout
has the word of the storage at its key, and the token of each array of the layout has, at each
index below its length, the word of the storage at the key `base + index`. -/
def Rel (L : Layout) (s : State EvmPart) (σ : Nat → Nat) : Prop :=
  (∀ k ∈ L.slots, s (.slot k) = σ k) ∧
    ∀ p ∈ L.arrays, ∀ i, i < p.2 → s (.array p.1 p.2) i = σ (p.1 + i)

/-- The layout owns a key of the storage: the key of one of its slots, or a key of one of its
arrays, from the base of the array to the key before its end. -/
def Owns (L : Layout) (k : Nat) : Prop :=
  k ∈ L.slots ∨ ∃ p ∈ L.arrays, p.1 ≤ k ∧ k < p.1 + p.2

/-- The relation of a layout from a first storage `σ₀`: the relation `Rel` of the state and the
storage, and the storage has the word of `σ₀` at each key that the layout does not own. -/
def RelFrom (L : Layout) (σ₀ : Nat → Nat) (s : State EvmPart) (σ : Nat → Nat) : Prop :=
  L.Rel s σ ∧ ∀ k, ¬ L.Owns k → σ k = σ₀ k

/-- Two regions that are apart have no key in common. -/
theorem apart_keys {a b : Nat × Nat} (h : apart a b = true) {i j : Nat} (hi : i < a.2)
    (hj : j < b.2) : a.1 + i ≠ b.1 + j := by
  have h' : a.2 = 0 ∨ b.2 = 0 ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := of_decide_eq_true h
  omega

/-- Two different regions of a pairwise apart list have no key in common. -/
theorem pairwiseApart_keys : ∀ {xs : List (Nat × Nat)}, pairwiseApart xs = true →
    ∀ {a b : Nat × Nat}, a ∈ xs → b ∈ xs → a ≠ b → ∀ {i j : Nat}, i < a.2 → j < b.2 →
      a.1 + i ≠ b.1 + j
  | [], _, _, _, ha, _, _, _, _, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, hne, i, j, hi, hj => by
      simp only [pairwiseApart, Bool.and_eq_true, List.all_eq_true] at h
      cases List.mem_cons.mp ha with
      | inl hax =>
        cases List.mem_cons.mp hb with
        | inl hbx => exact absurd (hax.trans hbx.symm) hne
        | inr hbxs =>
          subst hax
          exact apart_keys (h.1 b hbxs) hi hj
      | inr haxs =>
        cases List.mem_cons.mp hb with
        | inl hbx =>
          subst hbx
          exact fun heq => apart_keys (h.1 a haxs) hj hi heq.symm
        | inr hbxs => exact pairwiseApart_keys h.2 haxs hbxs hne hi hj

/-- A region of the first part and a region of the second part of a pairwise apart list have
no key in common. -/
theorem pairwiseApart_append_keys : ∀ {xs ys : List (Nat × Nat)},
    pairwiseApart (xs ++ ys) = true → ∀ {a b : Nat × Nat}, a ∈ xs → b ∈ ys →
      ∀ {i j : Nat}, i < a.2 → j < b.2 → a.1 + i ≠ b.1 + j
  | [], _, _, _, _, ha, _, _, _, _, _ => by cases ha
  | x :: xs, ys, h, a, b, ha, hb, i, j, hi, hj => by
      simp only [List.cons_append, pairwiseApart, Bool.and_eq_true, List.all_eq_true] at h
      cases List.mem_cons.mp ha with
      | inl hax =>
        subst hax
        exact apart_keys (h.1 b (List.mem_append_right _ hb)) hi hj
      | inr haxs => exact pairwiseApart_append_keys h.2 haxs hb hi hj

/-- The second part of a pairwise apart list is pairwise apart. -/
theorem pairwiseApart_right : ∀ {xs ys : List (Nat × Nat)},
    pairwiseApart (xs ++ ys) = true → pairwiseApart ys = true
  | [], _, h => h
  | _ :: xs, ys, h => by
      simp only [List.cons_append, pairwiseApart, Bool.and_eq_true] at h
      exact pairwiseApart_right (xs := xs) h.2

section Checks

variable {L : Layout}

/-- The key of a slot of a checked layout is a word. -/
theorem ok_slot (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) : k < wordMod := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1 k hk

/-- An array of a checked layout ends at a key that is at most `2 ^ 256`, and its length is a
word. -/
theorem ok_array (hok : L.ok = true) {p : Nat × Nat} (hp : p ∈ L.arrays) :
    p.1 + p.2 ≤ wordMod ∧ p.2 < wordMod := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact hok.1.2 p hp

/-- No key of an array of a checked layout is the key of a slot. -/
theorem ok_slot_array (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) {p : Nat × Nat}
    (hp : p ∈ L.arrays) {i : Nat} (hi : i < p.2) : p.1 + i ≠ k := by
  simp only [ok, Bool.and_eq_true] at hok
  have h := pairwiseApart_append_keys (a := (k, 1)) (b := p) (i := 0) (j := i) hok.2
    (List.mem_map.mpr ⟨k, hk, rfl⟩) hp Nat.one_pos hi
  exact fun heq => h heq.symm

/-- Two different arrays of a checked layout have no key in common. -/
theorem ok_array_array (hok : L.ok = true) {p q : Nat × Nat} (hp : p ∈ L.arrays)
    (hq : q ∈ L.arrays) (hne : p ≠ q) {i j : Nat} (hi : i < p.2) (hj : j < q.2) :
    p.1 + i ≠ q.1 + j := by
  simp only [ok, Bool.and_eq_true] at hok
  exact pairwiseApart_keys (pairwiseApart_right hok.2) hp hq hne hi hj

end Checks

end Layout

/-! ### The relation of a layout and the writes of the operations -/

/-- A write of the part that a state has at a token gives the same state. -/
theorem State.set_eq_self {Eff : Type} [DecidableEq Eff] {Part : Eff → Type} (s : State Part)
    (e : Eff) : s.set e (s e) = s := by
  funext e'
  by_cases h : e' = e
  · subst h
    exact State.set_same s e' (s e')
  · exact State.set_other s h (s e)

namespace Layout.Rel

variable {L : Layout} {s : State EvmPart} {σ : Nat → Nat}

/-- A write of the token of the exit keeps the relation. -/
theorem set_exit (h : L.Rel s σ) : L.Rel (s.set .exit ()) σ := by
  have hs : s.set EvmEff.exit () = s := State.set_eq_self s EvmEff.exit
  rw [hs]
  exact h

/-- A write of a slot of a checked layout, in the state and in the storage. -/
theorem set_slot (hok : L.ok = true) (h : L.Rel s σ) {k : Nat} (hk : k ∈ L.slots) (v : Nat) :
    L.Rel (s.set (.slot k) v) (fun j => if j = k then v else σ j) := by
  refine ⟨fun k' hk' => ?_, fun p hp i hi => ?_⟩
  · show s.set (EvmEff.slot k) v (EvmEff.slot k') = if k' = k then v else σ k'
    by_cases hkk : k' = k
    · subst hkk
      rw [State.set_same, if_pos rfl]
    · rw [State.set_other s (fun he => hkk (EvmEff.slot.inj he)) v, if_neg hkk]
      exact h.1 k' hk'
  · show s.set (EvmEff.slot k) v (EvmEff.array p.1 p.2) i =
      if p.1 + i = k then v else σ (p.1 + i)
    rw [State.set_other s (e := EvmEff.slot k) (e' := EvmEff.array p.1 p.2)
      (fun he => by cases he) v, if_neg (ok_slot_array hok hk hp hi)]
    exact h.2 p hp i hi

/-- A write of an index of an array of a checked layout, in the state and in the storage. -/
theorem set_array (hok : L.ok = true) (h : L.Rel s σ) {base len : Nat}
    (hp : (base, len) ∈ L.arrays) {i : Nat} (hi : i < len) (v : Nat) :
    L.Rel (s.set (.array base len) (setIndex (s (.array base len)) i v))
      (fun j => if j = base + i then v else σ j) := by
  refine ⟨fun k hk => ?_, fun q hq j hj => ?_⟩
  · show s.set (EvmEff.array base len) (setIndex (s (.array base len)) i v) (EvmEff.slot k) =
      if k = base + i then v else σ k
    rw [State.set_other s (e := EvmEff.array base len) (e' := EvmEff.slot k)
      (fun he => by cases he),
      if_neg (fun hkk => ok_slot_array hok hk hp (i := i) hi hkk.symm)]
    exact h.1 k hk
  · obtain ⟨qb, ql⟩ := q
    have hj' : j < ql := hj
    show s.set (EvmEff.array base len) (setIndex (s (.array base len)) i v)
      (EvmEff.array qb ql) j = if qb + j = base + i then v else σ (qb + j)
    by_cases hqp : (qb, ql) = (base, len)
    · cases hqp
      rw [State.set_same]
      unfold setIndex
      by_cases hji : j = i
      · rw [if_pos hji, if_pos (by rw [hji])]
      · rw [if_neg hji, if_neg (by omega)]
        exact h.2 (base, len) hp j hj
    · have hne : EvmEff.array qb ql ≠ EvmEff.array base len := by
        intro he
        cases he
        exact hqp rfl
      rw [State.set_other s hne, if_neg (ok_array_array hok hq hp hqp (i := j) (j := i) hj hi)]
      exact h.2 (qb, ql) hq j hj

end Layout.Rel

namespace Layout.RelFrom

variable {L : Layout} {s : State EvmPart} {σ₀ σ : Nat → Nat}

/-- A state and a storage in the relation of a layout are in its relation from this storage. -/
theorem refl (h : L.Rel s σ) : L.RelFrom σ s σ :=
  ⟨h, fun _ _ => rfl⟩

/-- A write of the token of the exit keeps the relation. -/
theorem set_exit (h : L.RelFrom σ₀ s σ) : L.RelFrom σ₀ (s.set .exit ()) σ :=
  ⟨h.1.set_exit, h.2⟩

/-- A write of a slot of a checked layout, in the state and in the storage: the key of the
slot is a key of the layout. -/
theorem set_slot (hok : L.ok = true) (h : L.RelFrom σ₀ s σ) {k : Nat} (hk : k ∈ L.slots)
    (v : Nat) : L.RelFrom σ₀ (s.set (.slot k) v) (fun j => if j = k then v else σ j) := by
  refine ⟨h.1.set_slot hok hk v, fun j hj => ?_⟩
  have hne : j ≠ k := fun hjk => hj (Or.inl (hjk.symm ▸ hk))
  show (if j = k then v else σ j) = σ₀ j
  rw [if_neg hne]
  exact h.2 j hj

/-- A write of an index of an array of a checked layout, in the state and in the storage: the
key of the index is a key of the layout. -/
theorem set_array (hok : L.ok = true) (h : L.RelFrom σ₀ s σ) {base len : Nat}
    (hp : (base, len) ∈ L.arrays) {i : Nat} (hi : i < len) (v : Nat) :
    L.RelFrom σ₀ (s.set (.array base len) (setIndex (s (.array base len)) i v))
      (fun j => if j = base + i then v else σ j) := by
  refine ⟨h.1.set_array hok hp hi v, fun j hj => ?_⟩
  have hne : j ≠ base + i := fun hjk =>
    hj (Or.inr ⟨(base, len), hp, hjk.symm ▸ Nat.le_add_right base i,
      hjk.symm ▸ Nat.add_lt_add_left hi base⟩)
  show (if j = base + i then v else σ j) = σ₀ j
  rw [if_neg hne]
  exact h.2 j hj

end Layout.RelFrom

/-! ### The soundness of the code of the operations of the EVM signature -/

section Outcomes

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

/-- An operation with a result has a result of its evaluation on the parts of its tokens. -/
theorem OpSem.stepOutcome_ok {sem : OpSem S Val Part} {o : S.Op} {args : List (Tagged Val)}
    {s : State Part} {outs : List (Tagged Val)} {s' : State Part}
    (h : sem.stepOutcome o args s = .ok (outs, s')) :
    ∃ fp', sem.eval o args (readFootprint s (S.effects o)) = some (outs, fp') ∧
      s' = applyFootprint s fp' := by
  have hg := (sem.stepGlobal_eq_some_iff o args s (outs, s')).mpr h
  unfold OpSem.stepGlobal at hg
  cases he : sem.eval o args (readFootprint s (S.effects o)) with
  | none => rw [he] at hg; cases hg
  | some res =>
    obtain ⟨outs', fp'⟩ := res
    rw [he] at hg
    cases hg
    exact ⟨fp', rfl, rfl⟩

/-- An operation that stops the run has the stop flag on the parts of its tokens. -/
theorem OpSem.stepOutcome_stop {sem : OpSem S Val Part} {o : S.Op} {args : List (Tagged Val)}
    {s : State Part} (h : sem.stepOutcome o args s = .stop) :
    sem.stopsOn o args (readFootprint s (S.effects o)) = true := by
  unfold OpSem.stepOutcome OpSem.outcome at h
  cases he : sem.eval o args (readFootprint s (S.effects o)) with
  | some res =>
    rw [he] at h
    cases h
  | none =>
    rw [he] at h
    cases hs : sem.stopsOn o args (readFootprint s (S.effects o)) with
    | true => rfl
    | false =>
      rw [hs] at h
      cases h

end Outcomes

/-- The number of the bytes of a value less one is at most the fuel. -/
theorem byteWidth_le : ∀ (fuel v : Nat), byteWidth fuel v ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, v => by
      unfold byteWidth
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (byteWidth_le fuel (v / 256))

/-- A value of at most `fuel + 1` bytes is below the power of `256` of its number of bytes. -/
theorem lt_pow_byteWidth : ∀ (fuel v : Nat), v < 256 ^ (fuel + 1) →
    v < 256 ^ (byteWidth fuel v + 1)
  | 0, _, h => h
  | fuel + 1, v, h => by
      unfold byteWidth
      split
      · rename_i hv
        rw [Nat.zero_add, Nat.pow_one]
        exact hv
      · rw [Nat.pow_succ] at h
        have ih := lt_pow_byteWidth fuel (v / 256)
          ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
        rw [Nat.pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by decide)).mp ih

/-- The modulus of a word is the power of `256` of 32 bytes. -/
theorem wordMod_eq_pow_bytes : wordMod = 256 ^ (31 + 1) := Nat.pow_mul 2 8 32

section EvmOperations

variable {cd : CallData} {code : List Opcode} {addr : EvmLabel → Nat}
  {before : List (Point evmTarget EvmLabel)} {st mem : List Nat} {σ : Nat → Nat}

/-- The `PUSH` of a word puts the word on the stack. -/
theorem goes_pushWord {v p : Nat} (hv : v < wordMod) (ho : nth? code p = some (pushWord v))
    (hb : st.length + 1 ≤ 1024) :
    Machine.Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, v :: st, mem, σ⟩ := by
  unfold pushWord at ho
  by_cases h0 : v = 0
  · rw [if_pos h0] at ho
    subst h0
    exact Machine.goes_push0 ho hb
  · rw [if_neg h0] at ho
    have hpush := Machine.goes_push (cd := cd) (st := st) (mem := mem) (σ := σ) _ v ho hb
    have hgo : Machine.Goes cd code ⟨p, st, mem, σ⟩
        ⟨p + 1, v % 256 ^ (byteWidth 31 v % 32 + 1) :: st, mem, σ⟩ := hpush
    have hw : byteWidth 31 v % 32 = byteWidth 31 v :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (byteWidth_le 31 v))
    have hmod : v % 256 ^ (byteWidth 31 v % 32 + 1) = v := by
      rw [hw]
      exact Nat.mod_eq_of_lt
        (lt_pow_byteWidth 31 v (Nat.lt_of_lt_of_eq hv wordMod_eq_pow_bytes))
    rwa [hmod] at hgo

/-- The index after a listing of opcodes that follows a listing. -/
theorem pcAfter_plainPoints_append (addr : EvmLabel → Nat)
    (before : List (Point evmTarget EvmLabel)) (c : List Opcode) :
    pcAfter addr (before ++ plainPoints c) = pcAfter addr before + c.length := by
  rw [pcAfter_append, pcAfter_plainPoints]

/-- The test of an index on top of the stack: the machine goes through the test at an index
below `len`, and its run ends with a revert at each other index. -/
theorem boundTest_runs {len : Nat} (hlen : len < wordMod) {ℓ : EvmLabel}
    {f : List (Point evmTarget EvmLabel)} (hP : Placed addr code before (boundTest len ℓ ++ f))
    {i : Nat} (hb : st.length + 3 ≤ 1024) :
    (i < len → Machine.Goes cd code ⟨pcAfter addr before, i :: st, mem, σ⟩
        ⟨pcAfter addr (before ++ boundTest len ℓ), i :: st, mem, σ⟩) ∧
      (len ≤ i → ∃ g, Machine.Ends cd code ⟨pcAfter addr before, i :: st, mem, σ⟩ g none) := by
  have hP₀ : Placed addr code before
      (plainPoints [.dup ⟨0, by decide⟩, pushWord len, .gt] ++
        (.jump .iftrue ℓ :: (plainPoints [.push0, .push0, .revert] ++ (.label ℓ :: f)))) := hP
  have hc := hP₀.plainPoints_at
  have hP₁ := hP₀.right
  have hP₂ := hP₁.tail
  have hP₃ := hP₂.right
  have hℓ := hP₃.label_at
  have hprefix : Machine.Goes cd code ⟨pcAfter addr before, i :: st, mem, σ⟩
      ⟨pcAfter addr (before ++ plainPoints [.dup ⟨0, by decide⟩, pushWord len, .gt]),
        (if i < len then 1 else 0) :: i :: st, mem, σ⟩ := by
    rw [pcAfter_plainPoints_append]
    exact ((Machine.goes_dup (st := i :: st) ⟨0, by decide⟩ hc.head rfl
      (by simp only [List.length_cons]; omega)).trans
        (goes_pushWord (st := i :: i :: st) hlen hc.tail.head
          (by simp only [List.length_cons]; omega))).trans
        (Machine.goes_gt (st := i :: st) hc.tail.tail.head
          (by simp only [List.length_cons]; omega))
  constructor
  · intro hi
    rw [if_pos hi] at hprefix
    have hjump := hP₁.goes_iftrue_taken (cd := cd) (st := i :: st) (mem := mem) (σ := σ)
      hℓ.1 hℓ.2 Nat.one_ne_zero (by simp only [List.length_cons]; omega)
    rw [← pcAfter_label addr _ ℓ] at hjump
    have hlist : before ++ plainPoints [.dup ⟨0, by decide⟩, pushWord len, .gt] ++
        [.jump .iftrue ℓ] ++ plainPoints [.push0, .push0, .revert] ++ [.label ℓ] =
          before ++ boundTest len ℓ := by
      simp only [boundTest, plainPoints, List.map, List.append_assoc, List.cons_append,
        List.nil_append]
    rw [hlist] at hjump
    exact hprefix.trans hjump
  · intro hi
    rw [if_neg (Nat.not_lt.mpr hi)] at hprefix
    exact (hprefix.trans (hP₁.goes_iftrue_skipped hℓ.1
      (by simp only [List.length_cons]; omega))).ends
        (Machine.ends_push0_revert hP₂.plainPoints_at (by simp only [List.length_cons]; omega))

variable {L : Layout} {σ₀ : Nat → Nat}

/-- The soundness of the code of an operation that reads no token and does not stop, with one
opcode that takes the words of the arguments to the words of the outputs. -/
theorem sound_pure {o : EvmOp} {op : Opcode}
    (hcode : ∀ ψ key, evmOpCode.code o ψ key = [.plain op])
    (hstops : ∀ args fp, (evmOpSem cd.callvalue).stopsOn o args fp = false)
    (hrun : ∀ {args : List (Tagged EvmVal)} {fp : Footprint EvmPart}
      {outs : List (Tagged EvmVal)} {fp' : Footprint EvmPart},
      (evmOpSem cd.callvalue).eval o args fp = some (outs, fp') →
      fp' = [] ∧ ∀ (code : List Opcode) (p : Nat) (rest mem : List Nat) (σ : Nat → Nat),
        nth? code p = some op → args.length + evmOpCode.extra o + rest.length ≤ 1024 →
        Machine.Goes cd code ⟨p, args.map wordOf ++ rest, mem, σ⟩
          ⟨p + 1, outs.map wordOf ++ rest, mem, σ⟩) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd o where
  ok := by
    intro addr code before ψ key args outs s s' σ rest mem hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    obtain ⟨rfl, hgo⟩ := hrun heval
    rw [hcode] at hP ⊢
    have hgo' := hgo code _ rest mem σ hP.plain_at hdepth
    rw [← pcAfter_plain] at hgo'
    exact ⟨σ, hrel, hgo'⟩
  stop := by
    intro addr code before ψ key args s σ rest mem hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    rw [hstops] at hs
    cases hs

/-- The soundness of the code of an operation on two words with one opcode: the operation and
the opcode have the same function of two words. -/
theorem sound_binary_opcode {o : EvmOp} {op : Opcode} {f : Nat → Nat → Nat}
    (hcode : evmOpCode.code o = fun _ _ => [.plain op])
    (hextra : evmOpCode.extra o = 0)
    (heval : (evmOpSem cd.callvalue).eval o = fun args _ => binary f args)
    (hstops : (evmOpSem cd.callvalue).stopsOn o = fun _ _ => false)
    (hexec : (fun (code : List Opcode) (m : Machine) => m.exec cd code op) =
      fun _ m => m.binary f) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd o := by
  refine sound_pure (fun ψ key => congrFun (congrFun hcode ψ) key)
    (fun args fp => congrFun (congrFun hstops args) fp) ?_
  intro args fp outs fp' h
  have h' : binary f args = some (outs, fp') :=
    (congrFun (congrFun heval args) fp).symm.trans h
  cases args with
  | nil => cases h'
  | cons x rest₁ =>
    cases rest₁ with
    | nil => cases h'
    | cons y rest₂ =>
      cases rest₂ with
      | cons _ _ => cases h'
      | nil =>
        cases h'
        refine ⟨rfl, fun code p rest mem σ ho hd => ?_⟩
        rw [hextra] at hd
        have hd' : 2 + 0 + rest.length ≤ 1024 := hd
        show Machine.Goes cd code ⟨p, wordOf x :: wordOf y :: rest, mem, σ⟩
          ⟨p + 1, f (wordOf x) (wordOf y) :: rest, mem, σ⟩
        exact Machine.goes_binary ho (fun m => congrFun (congrFun hexec code) m) (by omega)

/-- The code of a constant is sound: a `PUSH` of its word. -/
theorem sound_const (n : Nat) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd (.const n) := by
  refine sound_pure (op := pushWord (wrap256 n)) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro args fp outs fp' h
  cases args with
  | cons _ _ => cases h
  | nil =>
    cases h
    refine ⟨rfl, fun code p rest mem σ ho hd => ?_⟩
    have hd' : 0 + 1 + rest.length ≤ 1024 := hd
    show Machine.Goes cd code ⟨p, rest, mem, σ⟩ ⟨p + 1, wrap256 n :: rest, mem, σ⟩
    exact goes_pushWord (Nat.mod_lt n (Nat.two_pow_pos 256)) ho (by omega)

/-- The code of `callvalue` is sound: `CALLVALUE` in a call with the same value. -/
theorem sound_callvalue :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd .callvalue := by
  refine sound_pure (op := .callvalue) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro args fp outs fp' h
  cases args with
  | cons _ _ => cases h
  | nil =>
    cases h
    refine ⟨rfl, fun code p rest mem σ ho hd => ?_⟩
    have hd' : 0 + 1 + rest.length ≤ 1024 := hd
    show Machine.Goes cd code ⟨p, rest, mem, σ⟩
      ⟨p + 1, wrap256 cd.callvalue :: rest, mem, σ⟩
    exact Machine.goes_callvalue ho (by omega)

/-- The code of `isZero` is sound: `ISZERO`. -/
theorem sound_isZero :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd .isZero := by
  refine sound_pure (op := .iszero) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro args fp outs fp' h
  cases args with
  | nil => cases h
  | cons x rest₁ =>
    cases rest₁ with
    | cons _ _ => cases h
    | nil =>
      cases h
      refine ⟨rfl, fun code p rest mem σ ho hd => ?_⟩
      have hd' : 1 + 0 + rest.length ≤ 1024 := hd
      show Machine.Goes cd code ⟨p, wordOf x :: rest, mem, σ⟩
        ⟨p + 1, (if wordOf x = 0 then 1 else 0) :: rest, mem, σ⟩
      exact Machine.goes_iszero ho (by omega)

/-- The code of the read of a slot of a checked layout is sound. -/
theorem sound_sload (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd (.sload k) where
  ok := by
    intro addr code before ψ key args outs s s' σ rest mem hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | cons _ _ => cases heval
    | nil =>
      cases heval
      have hc : CodeAt code (pcAfter addr before) [pushWord k, .sload] :=
        Placed.plainPoints_only (c := [pushWord k, .sload]) hP
      have hd : rest.length + 1 ≤ 1024 := by
        have hd' : 0 + 1 + rest.length ≤ 1024 := hdepth
        omega
      refine ⟨σ, ?_, ?_⟩
      · show L.RelFrom σ₀ (s.set (EvmEff.slot k) (s (EvmEff.slot k))) σ
        rw [State.set_eq_self]
        exact hrel
      · show Machine.Goes cd code ⟨pcAfter addr before, rest, mem, σ⟩
          ⟨pcAfter addr (before ++ plainPoints [pushWord k, .sload]),
            s (EvmEff.slot k) :: rest, mem, σ⟩
        rw [pcAfter_plainPoints_append, hrel.1.1 k hk]
        exact (goes_pushWord (Layout.ok_slot hok hk) hc.head hd).trans
          (Machine.goes_sload hc.tail.head hd)
  stop := by
    intro addr code before ψ key args s σ rest mem hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of the write of a slot of a checked layout is sound. -/
theorem sound_sstore (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd (.sstore k) where
  ok := by
    intro addr code before ψ key args outs s s' σ rest mem hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | nil => cases heval
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases heval
      | nil =>
        cases heval
        have hc : CodeAt code (pcAfter addr before) [pushWord k, .sstore] :=
          Placed.plainPoints_only (c := [pushWord k, .sstore]) hP
        have hd : rest.length + 2 ≤ 1024 := by
          have hd' : 1 + 1 + rest.length ≤ 1024 := hdepth
          omega
        refine ⟨fun j => if j = k then wordOf x else σ j, ?_, ?_⟩
        · exact Layout.RelFrom.set_slot hok hrel hk (wordOf x)
        · show Machine.Goes cd code ⟨pcAfter addr before, wordOf x :: rest, mem, σ⟩
            ⟨pcAfter addr (before ++ plainPoints [pushWord k, .sstore]), rest, mem,
              fun j => if j = k then wordOf x else σ j⟩
          rw [pcAfter_plainPoints_append]
          exact (goes_pushWord (st := wordOf x :: rest) (Layout.ok_slot hok hk) hc.head hd).trans
            (Machine.goes_sstore hc.tail.head (Nat.le_of_succ_le (Nat.le_of_succ_le hd)))
  stop := by
    intro addr code before ψ key args s σ rest mem hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of the read of an array of a checked layout is sound: the machine reverts at an
index that is not below the length. -/
theorem sound_aload (hok : L.ok = true) {base len : Nat} (hp : (base, len) ∈ L.arrays) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd (.aload base len) where
  ok := by
    intro addr code before ψ key args outs s s' σ rest mem hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    obtain ⟨hend, hlen⟩ := Layout.ok_array hok hp
    cases args with
    | nil => cases heval
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases heval
      | nil =>
        have heval' : (if wordOf x < len then
            some (([word (s (EvmEff.array base len) (wordOf x))],
              [⟨EvmEff.array base len, s (EvmEff.array base len)⟩, ⟨EvmEff.exit, ()⟩]) :
              List (Tagged EvmVal) × Footprint EvmPart)
            else none) = some (outs, fp') := heval
        by_cases hi : wordOf x < len
        · rw [if_pos hi] at heval'
          cases heval'
          have hP' : Placed addr code before
              (boundTest len (key 0, .word :: ψ) ++
                plainPoints [pushWord base, .add, .sload]) := hP
          have hc := hP'.right.plainPoints_only
          have hd : rest.length + 3 ≤ 1024 := by
            have hd' : 1 + 2 + rest.length ≤ 1024 := hdepth
            omega
          have hσ : s (EvmEff.array base len) (wordOf x) = σ (base + wordOf x) :=
            hrel.1.2 (base, len) hp (wordOf x) hi
          have hsum : wrap256 (base + wordOf x) = base + wordOf x :=
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) hend)
          refine ⟨σ, ?_, ?_⟩
          · have hrel' : L.RelFrom σ₀
                (s.set (EvmEff.array base len) (s (EvmEff.array base len))) σ := by
              rw [State.set_eq_self]
              exact hrel
            exact hrel'.set_exit
          · show Machine.Goes cd code ⟨pcAfter addr before, wordOf x :: rest, mem, σ⟩
              ⟨pcAfter addr (before ++ (boundTest len (key 0, .word :: ψ) ++
                plainPoints [pushWord base, .add, .sload])),
                s (EvmEff.array base len) (wordOf x) :: rest, mem, σ⟩
            rw [← List.append_assoc, pcAfter_plainPoints_append, hσ]
            have g₁ := goes_pushWord (cd := cd) (st := wordOf x :: rest) (mem := mem) (σ := σ)
              (v := base)
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hi)) hend)
              hc.head (by simp only [List.length_cons]; omega)
            have g₂ := Machine.goes_add (cd := cd) (st := rest) (mem := mem) (σ := σ)
              (a := base) (b := wordOf x) hc.tail.head (by omega)
            rw [hsum] at g₂
            have g₃ := Machine.goes_sload (cd := cd) (st := rest) (mem := mem) (σ := σ)
              (k := base + wordOf x) hc.tail.tail.head (by omega)
            exact (((boundTest_runs hlen hP' hd).1 hi).trans g₁).trans (g₂.trans g₃)
        · rw [if_neg hi] at heval'
          cases heval'
  stop := by
    intro addr code before ψ key args s σ rest mem hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    obtain ⟨hend, hlen⟩ := Layout.ok_array hok hp
    cases args with
    | nil => cases hs
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases hs
      | nil =>
        have hi : len ≤ wordOf x := of_decide_eq_true hs
        have hP' : Placed addr code before
            (boundTest len (key 0, .word :: ψ) ++
              plainPoints [pushWord base, .add, .sload]) := hP
        have hd : rest.length + 3 ≤ 1024 := by
          have hd' : 1 + 2 + rest.length ≤ 1024 := hdepth
          omega
        exact (boundTest_runs hlen hP' hd).2 hi

/-- The code of the write of an array of a checked layout is sound: the machine reverts at an
index that is not below the length. -/
theorem sound_astore (hok : L.ok = true) {base len : Nat} (hp : (base, len) ∈ L.arrays) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd (.astore base len) where
  ok := by
    intro addr code before ψ key args outs s s' σ rest mem hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    obtain ⟨hend, hlen⟩ := Layout.ok_array hok hp
    cases args with
    | nil => cases heval
    | cons x rest₁ =>
      cases rest₁ with
      | nil => cases heval
      | cons y rest₂ =>
        cases rest₂ with
        | cons _ _ => cases heval
        | nil =>
          have heval' : (if wordOf x < len then
              some (([], [⟨EvmEff.array base len,
                  setIndex (s (EvmEff.array base len)) (wordOf x) (wordOf y)⟩,
                ⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)
              else none) = some (outs, fp') := heval
          by_cases hi : wordOf x < len
          · rw [if_pos hi] at heval'
            cases heval'
            have hP' : Placed addr code before
                (boundTest len (key 0, .word :: .word :: ψ) ++
                  plainPoints [pushWord base, .add, .sstore]) := hP
            have hc := hP'.right.plainPoints_only
            have hd : rest.length + 4 ≤ 1024 := by
              have hd' : 2 + 2 + rest.length ≤ 1024 := hdepth
              omega
            have hsum : wrap256 (base + wordOf x) = base + wordOf x :=
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) hend)
            refine ⟨fun j => if j = base + wordOf x then wordOf y else σ j, ?_, ?_⟩
            · exact (Layout.RelFrom.set_array hok hrel hp hi (wordOf y)).set_exit
            · show Machine.Goes cd code
                ⟨pcAfter addr before, wordOf x :: wordOf y :: rest, mem, σ⟩
                ⟨pcAfter addr (before ++ (boundTest len (key 0, .word :: .word :: ψ) ++
                  plainPoints [pushWord base, .add, .sstore])), rest, mem,
                  fun j => if j = base + wordOf x then wordOf y else σ j⟩
              rw [← List.append_assoc, pcAfter_plainPoints_append]
              have g₁ := goes_pushWord (cd := cd) (st := wordOf x :: wordOf y :: rest)
                (mem := mem) (σ := σ) (v := base)
                (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hi)) hend)
                hc.head (by simp only [List.length_cons]; omega)
              have g₂ := Machine.goes_add (cd := cd) (st := wordOf y :: rest) (mem := mem)
                (σ := σ) (a := base) (b := wordOf x) hc.tail.head
                (by simp only [List.length_cons]; omega)
              rw [hsum] at g₂
              have g₃ := Machine.goes_sstore (cd := cd) (st := rest) (mem := mem) (σ := σ)
                (k := base + wordOf x) (v := wordOf y) hc.tail.tail.head (by omega)
              exact (((boundTest_runs (st := wordOf y :: rest) hlen hP'
                (by simp only [List.length_cons]; omega)).1 hi).trans g₁).trans (g₂.trans g₃)
          · rw [if_neg hi] at heval'
            cases heval'
  stop := by
    intro addr code before ψ key args s σ rest mem hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    obtain ⟨hend, hlen⟩ := Layout.ok_array hok hp
    cases args with
    | nil => cases hs
    | cons x rest₁ =>
      cases rest₁ with
      | nil => cases hs
      | cons y rest₂ =>
        cases rest₂ with
        | cons _ _ => cases hs
        | nil =>
          have hi : len ≤ wordOf x := of_decide_eq_true hs
          have hP' : Placed addr code before
              (boundTest len (key 0, .word :: .word :: ψ) ++
                plainPoints [pushWord base, .add, .sstore]) := hP
          have hd' : 2 + 2 + rest.length ≤ 1024 := hdepth
          exact (boundTest_runs (st := wordOf y :: rest) hlen hP'
            (by simp only [List.length_cons]; omega)).2 hi

/-- The code of `assertNonZero` is sound: the machine reverts at the word `0`. -/
theorem sound_assertNonZero :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd .assertNonZero where
  ok := by
    intro addr code before ψ key args outs s s' σ rest mem hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | nil => cases heval
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases heval
      | nil =>
        have heval' : (if wordOf x = 0 then none else
            some (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) =
              some (outs, fp') := heval
        by_cases hx : wordOf x = 0
        · rw [if_pos hx] at heval'
          cases heval'
        · rw [if_neg hx] at heval'
          cases heval'
          have hP' : Placed addr code before
              (.jump .iftrue (key 0, ψ) ::
                (plainPoints [.push0, .push0, .revert] ++ [.label (key 0, ψ)])) := hP
          have hℓ := hP'.tail.right.label_at
          have hd' : 1 + 1 + rest.length ≤ 1024 := hdepth
          have hgo := hP'.goes_iftrue_taken (cd := cd) (st := rest) (mem := mem) (σ := σ)
            hℓ.1 hℓ.2 hx (by omega)
          rw [← pcAfter_label addr _ (key 0, ψ)] at hgo
          have hlist : before ++ [Point.jump EvmJump.iftrue (key 0, ψ)] ++
              plainPoints [.push0, .push0, .revert] ++ [Point.label (key 0, ψ)] =
                before ++ evmOpCode.code EvmOp.assertNonZero ψ key := by
            simp only [evmOpCode, plainPoints, List.map, List.append_assoc, List.cons_append,
              List.nil_append]
          rw [hlist] at hgo
          exact ⟨σ, hrel.set_exit, hgo⟩
  stop := by
    intro addr code before ψ key args s σ rest mem hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    cases args with
    | nil => cases hs
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases hs
      | nil =>
        have hx : wordOf x = 0 := of_decide_eq_true hs
        have hP' : Placed addr code before
            (.jump .iftrue (key 0, ψ) ::
              (plainPoints [.push0, .push0, .revert] ++ [.label (key 0, ψ)])) := hP
        have hℓ := hP'.tail.right.label_at
        have hd' : 1 + 1 + rest.length ≤ 1024 := hdepth
        show ∃ g, Machine.Ends cd code ⟨pcAfter addr before, wordOf x :: rest, mem, σ⟩ g none
        rw [hx]
        exact (hP'.goes_iftrue_skipped hℓ.1 (by omega)).ends
          (Machine.ends_push0_revert hP'.tail.plainPoints_at (by omega))

/-- The code of each operation of `evmSig` that a checked layout covers is sound, for the
relation of the layout. -/
theorem evmOpCode_sound (hok : L.ok = true) (cd : CallData) {o : EvmOp}
    (hcov : L.covers o = true) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd o := by
  cases o with
  | const n => exact sound_const n
  | add => exact sound_binary_opcode (o := .add) (op := .add) rfl rfl rfl rfl rfl
  | sub => exact sound_binary_opcode (o := .sub) (op := .sub) rfl rfl rfl rfl rfl
  | mul => exact sound_binary_opcode (o := .mul) (op := .mul) rfl rfl rfl rfl rfl
  | div => exact sound_binary_opcode (o := .div) (op := .div) rfl rfl rfl rfl rfl
  | mod => exact sound_binary_opcode (o := .mod) (op := .mod) rfl rfl rfl rfl rfl
  | eq => exact sound_binary_opcode (o := .eq) (op := .eq) rfl rfl rfl rfl rfl
  | lt => exact sound_binary_opcode (o := .lt) (op := .lt) rfl rfl rfl rfl rfl
  | gt => exact sound_binary_opcode (o := .gt) (op := .gt) rfl rfl rfl rfl rfl
  | isZero => exact sound_isZero
  | callvalue => exact sound_callvalue
  | sload k => exact sound_sload hok (List.contains_iff_mem.mp hcov)
  | sstore k => exact sound_sstore hok (List.contains_iff_mem.mp hcov)
  | aload base len => exact sound_aload hok (List.contains_iff_mem.mp hcov)
  | astore base len => exact sound_astore hok (List.contains_iff_mem.mp hcov)
  | assertNonZero => exact sound_assertNonZero

end EvmOperations

/-! ### The theorems for the EVM signature -/

/-- A word is true when it is not `0`. -/
theorem evmAsBool_wordOf (v : Tagged EvmVal) (b : Bool) (h : evmAsBool v = some b) :
    wordOf v ≠ 0 ↔ b = true := by
  obtain ⟨ty, n⟩ := v
  cases ty
  cases h
  exact bne_iff_ne.symm

section EvmTheorems

variable {L : Layout} {w : WiringDiagram evmSig} {l pre post : List (Point evmTarget EvmLabel)}
  {addr : EvmLabel → Nat} {cd : CallData} {σ₀ : Nat → Nat}

/-- The code of the operation of each box of a diagram that a checked layout covers is
sound, for the relation of the layout from each first storage. -/
theorem evmOpCode_sound_boxes (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (cd : CallData) : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o →
      evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.RelFrom σ₀) cd o := by
  intro bspec hmem o hkind
  have h := List.all_eq_true.mp hcov bspec hmem
  rw [hkind] at h
  exact evmOpCode_sound hok cd h

/-- Semantic preservation of the lowering of a diagram of `evmSig`, for a run to the exit.
With a checked layout that covers the diagram, and the listing `l` of the diagram in a listing
`pre ++ l ++ post` with each label of `l` at its address, a run of the diagram from the input
case `0` to the exit `0` is a run of the machine from the first opcode of `l`, with the input
words as the stack, to the first opcode of `post`, with the output words as the stack, the same
memory, and a storage in the relation of the layout to the final state. The storage after the
run has the word of the storage before it at each key that the layout does not own. -/
theorem evmLower_runs (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : L.Rel s σ) :
    ∃ σ', L.Rel s' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Goes cd (assembleAt addr (pre ++ l ++ post))
        ⟨(assembleAt addr pre).length, inVals.map wordOf, mem, σ⟩
        ⟨(assembleAt addr (pre ++ l)).length, outVals.map wordOf, mem, σ'⟩ := by
  obtain ⟨σ', ⟨hrel', hframe⟩, hgo⟩ := lowerDiagram_runs (post := post) (mem := mem) hl hlabels
    hsize evmAsBool_wordOf (evmOpSem_outArity cd.callvalue)
    (evmOpCode_sound_boxes (σ₀ := σ) hok hcov cd) hin hruns (Layout.RelFrom.refl hrel)
  exact ⟨σ', hrel', hframe, hgo⟩

/-- Semantic preservation of the lowering of a diagram of `evmSig`, for a run that stops: the
run of the machine, from the first opcode of `l` with the input words as the stack, ends with
a revert. -/
theorem evmLower_stops (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd (assembleAt addr (pre ++ l ++ post))
      ⟨(assembleAt addr pre).length, inVals.map wordOf, mem, σ⟩ g none :=
  lowerDiagram_stops hl hlabels hsize evmAsBool_wordOf (evmOpSem_outArity cd.callvalue)
    (evmOpCode_sound_boxes (σ₀ := σ) hok hcov cd) hin hstops (Layout.RelFrom.refl hrel)

/-- Semantic preservation of the lowering of a diagram of `evmSig` for the program
`assemble l`, for a run to the exit. -/
theorem evmLower_runs_assemble (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : L.Rel s σ) :
    ∃ σ', L.Rel s' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Goes cd (assemble l) ⟨0, inVals.map wordOf, mem, σ⟩
        ⟨(assemble l).length, outVals.map wordOf, mem, σ'⟩ := by
  obtain ⟨σ', ⟨hrel', hframe⟩, hgo⟩ := lowerDiagram_runs_assemble (mem := mem) hl
    evmAsBool_wordOf (evmOpSem_outArity cd.callvalue)
    (evmOpCode_sound_boxes (σ₀ := σ) hok hcov cd) hin hruns (Layout.RelFrom.refl hrel)
  exact ⟨σ', hrel', hframe, hgo⟩

/-- Semantic preservation of the lowering of a diagram of `evmSig` for the program
`assemble l`, for a run that stops. -/
theorem evmLower_stops_assemble (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd (assemble l) ⟨0, inVals.map wordOf, mem, σ⟩ g none :=
  lowerDiagram_stops_assemble hl evmAsBool_wordOf (evmOpSem_outArity cd.callvalue)
    (evmOpCode_sound_boxes (σ₀ := σ) hok hcov cd) hin hstops (Layout.RelFrom.refl hrel)

end EvmTheorems

end Sonatina
