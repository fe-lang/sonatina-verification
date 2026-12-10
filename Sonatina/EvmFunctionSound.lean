import Sonatina.EvmFunction
import Sonatina.EvmOpCodeSound
import Sonatina.EvmFallthroughSound

/-!
# Semantic preservation of the compilation of a function

The machine code of a MiniStele function (`compileFunction`) runs the calls of the function.

A call starts at the first opcode with no word on the stack and no word in the memory. The
data `cd` of the call has the four bytes of the selector and one word for each argument:
`cd.args n` is the words of `n` arguments, the word of the data at the position `4 + 32 * i`
for the argument `i`.

- `compileFunction_returns`: with a checked layout of the storage that covers the function
  (`Layout.ok`, `Layout.coversFunction`), a call of the function with returned words is a run
  of the machine code that returns these words. The storage at the end is in the relation of
  the layout to the storage of the result (`Layout.Rel`), and it has the word of the storage
  before the call at each key that the layout does not own (`Layout.Owns`).
- `compileFunction_reverts`: a call that reverts is a run that ends with a revert.
- `compileFunction_short`: a call with data shorter than the selector and the arguments is a
  run that ends with a revert.
- `compileFunction_codeSize`: the machine code has less than `2 ^ 16` bytes.
- `compileDiagram_returns`, `compileDiagram_reverts`, `compileDiagram_short`: the same for the
  machine code of a diagram of `evmSig` (`compileDiagram evmOpCode`) and the runs of the
  diagram.

Each run is a run to an end with a bound of its gas (`Machine.Ends`).

The proof has the three parts of the code of a call.

1. The entry and the exit (`FramePlaced`): the test of the size of the data (`goes_sizeTest`),
   the variables at the entry (`goes_loadVars`), and the write of the returned words to the
   memory with the return (`ends_returnOps`), in the listing of the call around the lowered
   diagram (`lowerDiagram_framePlaced`).
2. The diagram: the run theorems of the lowering (`evmLower_runs`, `evmLower_stops`) for the
   diagram of the body (`MiniStele.lower_runs`, `MiniStele.lower_stops`), in the same listing
   (`frameListing_returns`, `frameListing_reverts`, `functionListing_returns`,
   `functionListing_reverts`).
3. Fallthrough: the machine code is the listing with fallthrough, and a run of the listing to
   an end is a run of the listing with fallthrough to the same end with at most its gas
   (`frameListing_fallthrough`, an instance of `fallthrough_ends`).

Reference: X. Leroy, "Formal verification of a realistic compiler", Communications of the ACM
52(7), 2009 (semantic preservation by a forward simulation).
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower

/-- The argument words of the data of a call with `n` arguments: argument `i` is the word of
the data at the position `4 + 32 * i`. -/
def CallData.args (cd : CallData) (n : Nat) : List Nat :=
  (List.range n).map fun i => wrap256 (cd.word (4 + 32 * i))

/-- A call with `n` arguments has `n` argument words. -/
theorem CallData.length_args (cd : CallData) (n : Nat) : (cd.args n).length = n := by
  unfold CallData.args
  rw [List.length_map, List.length_range]

/-! ### Listings -/

/-- A listing of opcodes binds no label. -/
theorem binders_plainPoints : ∀ c : List Opcode, binders (plainPoints c) = []
  | [] => rfl
  | _ :: c => binders_plainPoints c

/-- A listing of opcodes has no reference to a label. -/
theorem references_plainPoints : ∀ c : List Opcode, references (plainPoints c) = []
  | [] => rfl
  | _ :: c => references_plainPoints c

/-- A listing that binds no label two times, of at most `2 ^ 16` bytes, is placed in its
machine code. -/
theorem placed_of_nodup {W : List (Point evmTarget EvmLabel)} (hn : (binders W).Nodup)
    (hs : listingSize W ≤ 2 ^ 16) : Placed (fun ℓ => labelOffset ℓ 0 W) (assemble W) [] W := by
  have hnil : [] ++ W ++ [] = W := List.append_nil W
  have hlabels : LabelsAt (fun ℓ => labelOffset ℓ 0 ([] ++ W ++ [])) [] W :=
    labelsAt_labelOffset (pre := []) (post := []) (by rw [hnil]; exact hn)
  have hP := placed_of_labelsAt (addr := fun ℓ => labelOffset ℓ 0 ([] ++ W ++ [])) [] hlabels hs
  rw [hnil] at hP
  exact hP

/-- The input stack depth of a lowered diagram is at most 1024 words. -/
theorem lowerDiagram_inputs_depth {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S}
    {w : WiringDiagram S} {l : List (Point evmTarget EvmLabel)}
    (h : lowerDiagram ops w = some l) :
    outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) ≤ 1024 :=
  lowerDiagram_entry_stk_le h

/-! ### The runs of the entry and of the exit -/

section Runs

variable {cd : CallData} {code : List Opcode} {mem : List Nat} {aw : Nat} {σ : Nat → Nat}

/-- The test of the size of the data: the flag is `1` when the data is shorter than the
selector and the arguments, and `0` when it is not. -/
theorem goes_sizeTest {params p : Nat} {st : List Nat} (hc : CodeAt code p (sizeTest params))
    (hb : st.length + 2 ≤ 1024) (hw : 4 + 32 * params < wordMod) :
    Machine.Goes cd code ⟨p, st, mem, aw, σ⟩
      ⟨p + (sizeTest params).length,
        (if wrap256 cd.size < 4 + 32 * params then 1 else 0) :: st, mem, aw, σ⟩ := by
  have hc' : CodeAt code p [pushWord (4 + 32 * params), .calldatasize, .lt] := hc
  have h1 : Machine.Goes cd code ⟨p, st, mem, aw, σ⟩
      ⟨p + 1, (4 + 32 * params) :: st, mem, aw, σ⟩ :=
    goes_pushWord hw hc'.head (by omega)
  have h2 : Machine.Goes cd code ⟨p + 1, (4 + 32 * params) :: st, mem, aw, σ⟩
      ⟨p + 1 + 1, wrap256 cd.size :: (4 + 32 * params) :: st, mem, aw, σ⟩ :=
    Machine.goes_calldatasize hc'.tail.head (by simp only [List.length_cons]; omega)
  have h3 : Machine.Goes cd code
      ⟨p + 1 + 1, wrap256 cd.size :: (4 + 32 * params) :: st, mem, aw, σ⟩
      ⟨p + 1 + 1 + 1, (if wrap256 cd.size < 4 + 32 * params then 1 else 0) :: st, mem, aw, σ⟩ :=
    Machine.goes_lt hc'.tail.tail.head (by omega)
  exact (h1.trans h2).trans h3

/-- `PUSH0` `n` times puts `n` words `0` on the stack. -/
theorem goes_push0s : ∀ (n : Nat) {p : Nat} {st : List Nat},
    CodeAt code p (List.replicate n .push0) → st.length + n ≤ 1024 →
    Machine.Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + n, List.replicate n 0 ++ st, mem, aw, σ⟩
  | 0, _, _, _, _ => Machine.Goes.refl _
  | n + 1, p, st, hc, hb => by
      have h1 : Machine.Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, 0 :: st, mem, aw, σ⟩ :=
        Machine.goes_push0 (CodeAt.head (frag := List.replicate n .push0) hc) (by omega)
      have h2 := goes_push0s n (p := p + 1) (st := 0 :: st)
        (CodeAt.tail (frag := List.replicate n .push0) hc)
        (by simp only [List.length_cons]; omega)
      have he : List.replicate n 0 ++ 0 :: st = List.replicate (n + 1) 0 ++ st := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [he, Nat.add_assoc, Nat.add_comm 1 n] at h2
      exact h1.trans h2

/-- The number of the opcodes of the load of `n` arguments. -/
theorem length_loadArgs : ∀ n : Nat, (loadArgs n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
      show (loadArgs n).length + 1 + 1 = 2 * (n + 1)
      rw [length_loadArgs n]
      omega

/-- The load of the arguments puts the argument words on the stack, the first one on top. -/
theorem goes_loadArgs : ∀ (n : Nat) {p : Nat} {st : List Nat},
    CodeAt code p (loadArgs n) → st.length + n ≤ 1024 → 4 + 32 * n ≤ wordMod →
    Machine.Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 2 * n, cd.args n ++ st, mem, aw, σ⟩
  | 0, _, _, _, _, _ => Machine.Goes.refl _
  | n + 1, p, st, hc, hb, hw => by
      have hc' : CodeAt code p (pushWord (4 + 32 * n) :: .calldataload :: loadArgs n) := hc
      have h1 : Machine.Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, (4 + 32 * n) :: st, mem, aw, σ⟩ :=
        goes_pushWord (by omega) hc'.head (by omega)
      have h2 : Machine.Goes cd code ⟨p + 1, (4 + 32 * n) :: st, mem, aw, σ⟩
          ⟨p + 1 + 1, wrap256 (cd.word (4 + 32 * n)) :: st, mem, aw, σ⟩ :=
        Machine.goes_calldataload hc'.tail.head (by omega)
      have h3 := goes_loadArgs n (p := p + 1 + 1) (st := wrap256 (cd.word (4 + 32 * n)) :: st)
        hc'.tail.tail (by simp only [List.length_cons]; omega) (by omega)
      have he : cd.args n ++ wrap256 (cd.word (4 + 32 * n)) :: st = cd.args (n + 1) ++ st := by
        unfold CallData.args
        rw [List.range_succ, List.map_append, List.append_assoc]
        rfl
      rw [he, show p + 1 + 1 + 2 * n = p + 2 * (n + 1) by omega] at h3
      exact (h1.trans h2).trans h3

/-- The entry code puts the variables on the stack: the argument words, the first one on top,
and the word `0` for each local variable. -/
theorem goes_loadVars {params locals p : Nat} {st : List Nat}
    (hc : CodeAt code p (loadVars params locals)) (hb : st.length + (params + locals) ≤ 1024)
    (hw : 4 + 32 * params ≤ wordMod) :
    Machine.Goes cd code ⟨p, st, mem, aw, σ⟩
      ⟨p + (loadVars params locals).length,
        cd.args params ++ List.replicate locals 0 ++ st, mem, aw, σ⟩ := by
  have hc' : CodeAt code p (List.replicate locals .push0 ++ loadArgs params) := hc
  have h1 := goes_push0s (cd := cd) (mem := mem) (aw := aw) (σ := σ) locals (st := st) hc'.left
    (by omega)
  have hr := hc'.right
  rw [List.length_replicate] at hr
  have h2 := goes_loadArgs (cd := cd) (mem := mem) (aw := aw) (σ := σ) params
    (st := List.replicate locals 0 ++ st) hr
    (by rw [List.length_append, List.length_replicate]; omega) hw
  have hlen : (loadVars params locals).length = locals + 2 * params := by
    show (List.replicate locals Opcode.push0 ++ loadArgs params).length = _
    rw [List.length_append, List.length_replicate, length_loadArgs]
  rw [hlen, List.append_assoc, ← Nat.add_assoc]
  exact h1.trans h2

/-- Storing spilled call arguments `start .. start + count - 1` (`12 ≤ start`) writes them into
spill memory slots `start - 12 .. start - 12 + count - 1` and preserves all other slots. -/
theorem goes_storeSpillArgs : ∀ (start count : Nat) {p : Nat} {mem : List Nat} {aw : Nat},
    12 ≤ start → CodeAt code p (storeSpillArgs start count) →
    4 + 32 * (start + count) ≤ wordMod →
    ∃ mem' aw',
      (∀ k < start - 12, memRead mem' k = memRead mem k) ∧
      (∀ k, start - 12 + count ≤ k → memRead mem' k = memRead mem k) ∧
      (∀ j < count, memRead mem' (start - 12 + j) = wrap256 (cd.word (4 + 32 * (start + j)))) ∧
      Machine.Goes cd code ⟨p, [], mem, aw, σ⟩
        ⟨p + (storeSpillArgs start count).length, [], mem', aw', σ⟩
  | _, 0, _, mem, aw, _, _, _ =>
      ⟨mem, aw, fun _ _ => rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
        Machine.Goes.refl _⟩
  | start, count + 1, p, mem, aw, h12, hc, hw => by
      have hc' : CodeAt code p
          (pushWord (4 + 32 * start) :: .calldataload :: pushWord (32 * (start - 12)) :: .mstore ::
            storeSpillArgs (start + 1) count) := hc
      have h1 : Machine.Goes cd code ⟨p, [], mem, aw, σ⟩
          ⟨p + 1, [4 + 32 * start], mem, aw, σ⟩ :=
        goes_pushWord (by omega) hc'.head (by decide)
      have h2 : Machine.Goes cd code ⟨p + 1, [4 + 32 * start], mem, aw, σ⟩
          ⟨p + 1 + 1, [wrap256 (cd.word (4 + 32 * start))], mem, aw, σ⟩ :=
        Machine.goes_calldataload hc'.tail.head (by decide)
      have h3 : Machine.Goes cd code ⟨p + 1 + 1, [wrap256 (cd.word (4 + 32 * start))], mem, aw, σ⟩
          ⟨p + 1 + 1 + 1, [32 * (start - 12), wrap256 (cd.word (4 + 32 * start))], mem, aw, σ⟩ :=
        goes_pushWord (by omega) hc'.tail.tail.head (by simp only [List.length_cons, List.length_nil]; omega)
      have h4 : Machine.Goes cd code
          ⟨p + 1 + 1 + 1, [32 * (start - 12), wrap256 (cd.word (4 + 32 * start))], mem, aw, σ⟩
          ⟨p + 1 + 1 + 1 + 1, [], memWrite mem (start - 12) (wrap256 (cd.word (4 + 32 * start))),
            maxNat aw (start - 12 + 1), σ⟩ :=
        Machine.goes_mstore_at hc'.tail.tail.tail.head (by decide)
      obtain ⟨mem', aw', hlo, hhi, hmid, h5⟩ := goes_storeSpillArgs (start + 1) count
        (p := p + 1 + 1 + 1 + 1)
        (mem := memWrite mem (start - 12) (wrap256 (cd.word (4 + 32 * start))))
        (aw := maxNat aw (start - 12 + 1)) (by omega) hc'.tail.tail.tail.tail (by omega)
      have hlen : p + 1 + 1 + 1 + 1 + (storeSpillArgs (start + 1) count).length =
          p + (storeSpillArgs start (count + 1)).length := by
        show p + 1 + 1 + 1 + 1 + (storeSpillArgs (start + 1) count).length =
          p + ((storeSpillArgs (start + 1) count).length + 1 + 1 + 1 + 1)
        omega
      rw [hlen] at h5
      refine ⟨mem', aw', ?_, ?_, ?_, (((h1.trans h2).trans h3).trans h4).trans h5⟩
      · intro k hk
        rw [hlo k (by omega), memRead_memWrite, if_neg (by omega)]
      · intro k hk
        rw [hhi k (by omega), memRead_memWrite, if_neg (by omega)]
      · intro j hj
        cases j with
        | zero =>
            rw [Nat.add_zero, Nat.add_zero, hlo (start - 12) (by omega), memRead_memWrite,
              if_pos rfl]
        | succ j' =>
            have hidx1 : start - 12 + (j' + 1) = start + 1 - 12 + j' := by omega
            have hidx2 : start + (j' + 1) = start + 1 + j' := by omega
            rw [hidx1, hidx2]
            exact hmid j' (by omega)

/-- Indexing into `List.range n` below `n`. -/
private theorem nth?_range_lt : ∀ (n i : Nat), i < n → nth? (List.range n) i = some i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
      rw [List.range_succ]
      by_cases hlt : i < n
      · exact nth?_append_of_some [n] (nth?_range_lt n i hlt)
      · have heq : i = n := by omega
        subst heq
        have hlen : (List.range i).length = i := List.length_range
        have h' := nth?_append_add (List.range i) [i] 0
        rw [hlen, Nat.add_zero] at h'
        exact h'

/-- Indexing into `CallData.args params` below `params`. -/
private theorem nthD_callData_args (cd : CallData) (params i : Nat) (hi : i < params) :
    nthD (cd.args params) i 0 = wrap256 (cd.word (4 + 32 * i)) := by
  have h1 : nth? (cd.args params) i = some (wrap256 (cd.word (4 + 32 * i))) := by
    unfold CallData.args
    rw [nth?_map, nth?_range_lt params i hi]
    rfl
  unfold nthD
  rw [h1]

/-- Taking the first `k` elements of `cd.args params` equals `cd.args (min k params)`. -/
private theorem take_callData_args (cd : CallData) (params k : Nat) (hk : k ≤ params) :
    (cd.args params).take k = cd.args k := by
  unfold CallData.args
  rw [← List.map_take]
  congr 1
  have h : List.range params = List.range k ++ (List.range (params - k)).map (k + ·) := by
    induction params generalizing k with
    | zero =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; rfl
    | succ n ih =>
        by_cases hkn : k ≤ n
        · rw [List.range_succ, ih k hkn]
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, List.range_succ, List.map_append, List.append_assoc]
          have hlast : k + (n - k) = n := by omega
          simp [hlast]
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          simp
  rw [h, List.take_append_of_le_length (by rw [List.length_range]; exact Nat.le_refl _),
    List.take_of_length_le (by rw [List.length_range]; exact Nat.le_refl _)]

/-- Spill-budgeted entry loading: initializes spilled arguments in memory `[0 ..]` and places the
first `outerStk K (params + locals)` variables on the stack. -/
theorem goes_loadVarsK {K params locals p : Nat}
    (hc : CodeAt code p (loadVarsK K params locals))
    (hb : outerStk K (params + locals) ≤ 1024)
    (hw : 4 + 32 * params ≤ wordMod) :
    ∃ mem' aw',
      (∀ j < (params + locals) - outerStk K (params + locals),
        memRead mem' j = nthD (cd.args params ++ List.replicate locals 0)
          (outerStk K (params + locals) + j) 0) ∧
      Machine.Goes cd code ⟨p, [], [], 0, σ⟩
        ⟨p + (loadVarsK K params locals).length,
          (cd.args params ++ List.replicate locals 0).take (outerStk K (params + locals)),
          mem', aw', σ⟩ := by
  by_cases h0 : K = 0
  · subst h0
    have hgo := goes_loadVars (cd := cd) (mem := []) (aw := 0) (σ := σ) (st := []) hc
      (by simp only [List.length_nil, Nat.zero_add]; exact hb) hw
    rw [List.append_nil] at hgo
    have htake : (cd.args params ++ List.replicate locals 0).take (params + locals) =
        cd.args params ++ List.replicate locals 0 :=
      List.take_of_length_le (by rw [List.length_append, CallData.length_args, List.length_replicate]; exact Nat.le_refl _)
    refine ⟨[], 0, fun _ hj => by simp [outerStk] at hj, ?_⟩
    simpa [outerStk, htake] using hgo
  · have hc' : CodeAt code p
        (storeSpillArgs 12 (params - 12) ++
          loadVars (minNat 12 params) (minNat 12 (params + locals) - minNat 12 params)) := by
      unfold loadVarsK at hc
      rw [if_neg h0] at hc
      exact hc
    have hwSp : 4 + 32 * (12 + (params - 12)) ≤ wordMod := by
      by_cases hp : 12 ≤ params
      · omega
      · have hzero : params - 12 = 0 := by omega
        rw [hzero]
        exact Nat.le_trans (by decide : 4 + 32 * (12 + 0) ≤ 2 ^ 16) (by decide)
    obtain ⟨mem', aw', _, hhi, hmid, h1⟩ := goes_storeSpillArgs (cd := cd) (σ := σ) 12 (params - 12)
      (mem := []) (aw := 0) (Nat.le_refl 12) hc'.left hwSp
    have hstkP_le : minNat 12 params ≤ params := by unfold minNat; split <;> omega
    have hstkSum : minNat 12 params + (minNat 12 (params + locals) - minNat 12 params) =
        minNat 12 (params + locals) := by
      unfold minNat; split <;> split <;> omega
    have h2 := goes_loadVars (cd := cd) (mem := mem') (aw := aw') (σ := σ) (st := []) hc'.right
      (by simp only [List.length_nil, Nat.zero_add, hstkSum]; unfold minNat; split <;> omega)
      (by omega)
    rw [List.append_nil] at h2
    have hlen : (loadVarsK K params locals).length =
        (storeSpillArgs 12 (params - 12)).length +
          (loadVars (minNat 12 params) (minNat 12 (params + locals) - minNat 12 params)).length := by
      unfold loadVarsK; rw [if_neg h0, List.length_append]
    have hstkEq : cd.args (minNat 12 params) ++
          List.replicate (minNat 12 (params + locals) - minNat 12 params) 0 =
        (cd.args params ++ List.replicate locals 0).take (outerStk K (params + locals)) := by
      unfold outerStk; rw [if_neg h0]
      rw [List.take_append]
      have hargLen : (cd.args params).length = params := CallData.length_args cd params
      rw [hargLen]
      have htakeA : (cd.args params).take (minNat 12 (params + locals)) = cd.args (minNat 12 params) := by
        by_cases hle : minNat 12 (params + locals) ≤ params
        · have heq : minNat 12 (params + locals) = minNat 12 params := by
            unfold minNat at hle ⊢
            by_cases h1 : 12 ≤ params + locals <;> by_cases h2 : 12 ≤ params
            · rw [if_pos h1, if_pos h2]
            · rw [if_pos h1] at hle; omega
            · omega
            · rw [if_neg h1] at hle; rw [if_neg h1, if_neg h2]; omega
          rw [heq]
          exact take_callData_args cd params (minNat 12 params) hstkP_le
        · have hlt12 : ¬ 12 ≤ params := by
            unfold minNat at hle
            split at hle <;> omega
          have heq : minNat 12 params = params := by
            unfold minNat
            rw [if_neg hlt12]
          rw [heq]
          exact List.take_of_length_le (by rw [hargLen]; omega)
      have htakeL : (List.replicate locals 0).take (minNat 12 (params + locals) - params) =
          List.replicate (minNat 12 (params + locals) - minNat 12 params) 0 := by
        rw [List.take_replicate]
        congr 1
        unfold minNat; split <;> split <;> omega
      rw [htakeA, htakeL]
    refine ⟨mem', aw', ?_, ?_⟩
    · intro j hj
      unfold outerStk at hj ⊢
      rw [if_neg h0] at hj ⊢
      have hgt12 : 12 < params + locals := by unfold minNat at hj; split at hj <;> omega
      have hmin12 : minNat 12 (params + locals) = 12 := by unfold minNat; rw [if_pos (by omega)]
      rw [hmin12] at hj ⊢
      by_cases hjp : j < params - 12
      · have hread := hmid j hjp
        simp only [Nat.sub_self, Nat.zero_add] at hread
        rw [hread, nthD_append_lt _ _ _ (by rw [CallData.length_args]; omega)]
        exact (nthD_callData_args cd params (12 + j) (by omega)).symm
      · have hread := hhi j (by omega)
        have hnil : memRead [] j = 0 := by unfold memRead; cases j <;> rfl
        rw [hread, hnil]
        have hsub : params + (12 + j - params) = 12 + j := by omega
        have hnth := nthD_append_add (cd.args params) (List.replicate locals 0) (12 + j - params) 0
        rw [CallData.length_args, hsub] at hnth
        rw [hnth]
        have hrep : ∀ n k, nthD (List.replicate n 0) k 0 = 0 := by
          intro n; induction n with
          | zero => intro k; cases k <;> rfl
          | succ n ih => intro k; cases k with | zero => rfl | succ k' => exact ih k'
        exact (hrep locals _).symm
    · rw [hlen, ← Nat.add_assoc, ← hstkEq]
      exact h1.trans h2

/-- The number of the opcodes of the write of the returned words. -/
theorem length_storeVars : ∀ (rets : List Nat) (j : Nat),
    (storeVars j rets).length = 3 * rets.length
  | [], _ => rfl
  | _ :: rs, j => by
      show (storeVars (j + 1) rs).length + 1 + 1 + 1 = 3 * (rs.length + 1)
      rw [length_storeVars rs (j + 1)]
      omega

/-- The write of the returned words writes the words of the stack at the indices `rets` into
consecutive memory slots starting at `j`, leaving all slots below `j` and the stack unchanged. -/
theorem goes_storeVars {env : List Nat} : ∀ (rets : List Nat) (j : Nat) {p : Nat}
    {mem : List Nat} {aw : Nat}, CodeAt code p (storeVars j rets) →
    (∀ r ∈ rets, r < env.length ∧ r < 16) → env.length + 2 ≤ 1024 →
    32 * (j + rets.length) < wordMod →
    ∃ mem' aw', (∀ k < j, memRead mem' k = memRead mem k) ∧
      memSlice mem' j rets.length = rets.map (fun r => nthD env r 0) ∧
      Machine.Goes cd code ⟨p, env, mem, aw, σ⟩
        ⟨p + (storeVars j rets).length, env, mem', aw', σ⟩
  | [], _, _, mem, aw, _, _, _, _ => ⟨mem, aw, fun _ _ => rfl, rfl, Machine.Goes.refl _⟩
  | r :: rest, j, p, mem, aw, hc, hr, hb, hw => by
      obtain ⟨hrl, hr16⟩ := hr r List.mem_cons_self
      have hc' : CodeAt code p
          (Opcode.dup ⟨r, hr16⟩ :: pushWord (32 * j) :: Opcode.mstore
            :: storeVars (j + 1) rest) := by
        rw [← dupVar_eq hr16]
        exact hc
      have h1 : Machine.Goes cd code ⟨p, env, mem, aw, σ⟩
          ⟨p + 1, nthD env r 0 :: env, mem, aw, σ⟩ :=
        Machine.goes_dup ⟨r, hr16⟩ hc'.head (nth?_nthD env r 0 hrl) (by omega)
      have h2 : Machine.Goes cd code ⟨p + 1, nthD env r 0 :: env, mem, aw, σ⟩
          ⟨p + 1 + 1, 32 * j :: nthD env r 0 :: env, mem, aw, σ⟩ :=
        goes_pushWord (by simp only [List.length_cons] at hw; omega) hc'.tail.head
          (by simp only [List.length_cons]; omega)
      have h3 : Machine.Goes cd code ⟨p + 1 + 1, 32 * j :: nthD env r 0 :: env, mem, aw, σ⟩
          ⟨p + 1 + 1 + 1, env, memWrite mem j (nthD env r 0), maxNat aw (j + 1), σ⟩ :=
        Machine.goes_mstore_at hc'.tail.tail.head (by omega)
      obtain ⟨mem', aw', hpre, hsuf, h4⟩ := goes_storeVars (env := env) rest (j + 1)
        (p := p + 1 + 1 + 1) (mem := memWrite mem j (nthD env r 0)) (aw := maxNat aw (j + 1))
        hc'.tail.tail.tail (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hb
        (by simp only [List.length_cons] at hw; omega)
      have hlen : p + 1 + 1 + 1 + (storeVars (j + 1) rest).length
          = p + (storeVars j (r :: rest)).length := by
        rw [length_storeVars, length_storeVars, List.length_cons]
        omega
      rw [hlen] at h4
      refine ⟨mem', aw', ?_, ?_, ((h1.trans h2).trans h3).trans h4⟩
      · intro k hk
        rw [hpre k (Nat.lt_trans hk (Nat.lt_succ_self j)), memRead_memWrite,
          if_neg (Nat.ne_of_lt hk)]
      · show memRead mem' j :: memSlice mem' (j + 1) rest.length = _
        rw [hpre j (Nat.lt_succ_self j), memRead_memWrite, if_pos rfl, hsuf]
        rfl

/-- The exit code ends the run with the words of the stack at the indices `rets` and with the
storage, starting from any memory and active-words count. -/
theorem ends_returnOps {env : List Nat} {rets : List Nat} {p : Nat}
    (hc : CodeAt code p (returnOps rets)) (hr : ∀ r ∈ rets, r < env.length ∧ r < 16)
    (hb : rets ≠ [] → env.length + 2 ≤ 1024) (hw : 32 * rets.length < wordMod) :
    ∃ g, Machine.Ends cd code ⟨p, env, mem, aw, σ⟩ g
      (some (rets.map (fun r => nthD env r 0), σ)) := by
  cases rets with
  | nil => exact Machine.ends_stop (CodeAt.head (frag := []) hc)
  | cons r rs =>
      have hb' := hb (List.cons_ne_nil r rs)
      have hc' : CodeAt code p (storeVars 0 (r :: rs)
          ++ [pushWord (32 * (r :: rs).length), .push0, .ret]) := hc
      obtain ⟨mem', aw', _, hslice, h1⟩ := goes_storeVars (cd := cd) (σ := σ) (env := env)
        (r :: rs) 0 (mem := mem) (aw := aw) hc'.left hr hb' (by rw [Nat.zero_add]; exact hw)
      have hc2 := hc'.right
      have h2 : Machine.Goes cd code
          ⟨p + (storeVars 0 (r :: rs)).length, env, mem', aw', σ⟩
          ⟨p + (storeVars 0 (r :: rs)).length + 1, 32 * (r :: rs).length :: env, mem', aw', σ⟩ :=
        goes_pushWord hw hc2.head (by omega)
      have h3 : Machine.Goes cd code
          ⟨p + (storeVars 0 (r :: rs)).length + 1, 32 * (r :: rs).length :: env, mem', aw', σ⟩
          ⟨p + (storeVars 0 (r :: rs)).length + 1 + 1, 0 :: 32 * (r :: rs).length :: env,
            mem', aw', σ⟩ :=
        Machine.goes_push0 hc2.tail.head (by simp only [List.length_cons]; omega)
      have hend : ∃ g, Machine.Ends cd code
          ⟨p + (storeVars 0 (r :: rs)).length + 1 + 1, 0 :: 32 * (r :: rs).length :: env,
            mem', aw', σ⟩ g
          (some ((r :: rs).map (fun r => nthD env r 0), σ)) := by
        have h := Machine.ends_return_slice (cd := cd) (st := env)
          (mem := mem') (aw := aw') (σ := σ) (off := 0) (len := (r :: rs).length)
          hc2.tail.tail.head
        rwa [hslice] at h
      exact ((h1.trans h2).trans h3).ends hend

/-- Indexing into `xs.take k` below `k`. -/
private theorem nth?_take_lt : ∀ (k : Nat) (xs : List Nat) (i : Nat),
    i < k → nth? (xs.take k) i = nth? xs i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | k + 1, _ :: xs, i + 1, h => nth?_take_lt k xs i (Nat.lt_of_succ_lt_succ h)

/-- Fetching variable `r < outs` under spill budget `K > 0` pushes `nthD env r 0` onto the stack
without modifying memory. -/
theorem goes_fetchVarK {K outs r p : Nat} {env : List Nat}
    (hK : K ≠ 0) (henv : env.length = outs) (hr : r < outs)
    (hsp : ∀ j < outs - minNat 12 outs, memRead mem j = nthD env (minNat 12 outs + j) 0)
    (hc : CodeAt code p (fetchVarK K r))
    (hw : 32 * (r - 12) < wordMod) :
    ∃ aw', Machine.Goes cd code
      ⟨p, env.take (minNat 12 outs), mem, aw, σ⟩
      ⟨p + (fetchVarK K r).length, nthD env r 0 :: env.take (minNat 12 outs), mem, aw', σ⟩ := by
  have htakeLen : (env.take (minNat 12 outs)).length = minNat 12 outs := by
    rw [List.length_take, henv]
    unfold minNat; split <;> omega
  have h12 : minNat 12 outs ≤ 12 := by unfold minNat; split <;> omega
  by_cases hr12 : r < 12
  · have hfetch : fetchVarK K r = [dupVar r] := by
      unfold fetchVarK; rw [if_pos (.inr hr12)]
    have hr16 : r < 16 := by omega
    have hc' : CodeAt code p [.dup ⟨r, hr16⟩] := by
      rw [← dupVar_eq hr16, ← hfetch]; exact hc
    have hrMin : r < minNat 12 outs := by unfold minNat; split <;> omega
    have hnth : nth? (env.take (minNat 12 outs)) r = some (nthD env r 0) := by
      rw [nth?_take_lt _ _ _ hrMin]
      exact nth?_nthD env r 0 (henv ▸ hr)
    refine ⟨aw, ?_⟩
    rw [hfetch]
    exact Machine.goes_dup ⟨r, hr16⟩ hc'.head hnth (by rw [htakeLen]; omega)
  · have hfetch : fetchVarK K r = [pushWord (32 * (r - 12)), .mload] := by
      unfold fetchVarK; rw [if_neg (by intro h; rcases h with h | h <;> omega)]
    have hc' : CodeAt code p [pushWord (32 * (r - 12)), .mload] := by
      rw [← hfetch]; exact hc
    have hmin12 : minNat 12 outs = 12 := by unfold minNat; rw [if_pos (by omega)]
    have h1 : Machine.Goes cd code
        ⟨p, env.take (minNat 12 outs), mem, aw, σ⟩
        ⟨p + 1, 32 * (r - 12) :: env.take (minNat 12 outs), mem, aw, σ⟩ :=
      goes_pushWord hw hc'.head (by rw [htakeLen]; omega)
    have h2 : Machine.Goes cd code
        ⟨p + 1, 32 * (r - 12) :: env.take (minNat 12 outs), mem, aw, σ⟩
        ⟨p + 1 + 1, memRead mem (r - 12) :: env.take (minNat 12 outs), mem,
          maxNat aw (r - 12 + 1), σ⟩ :=
      Machine.goes_mload hc'.tail.head (by rw [htakeLen]; omega)
    have hval : memRead mem (r - 12) = nthD env r 0 := by
      have hread := hsp (r - 12) (by rw [hmin12]; omega)
      rw [hmin12] at hread
      have hadd : 12 + (r - 12) = r := by omega
      rw [hadd] at hread
      exact hread
    rw [hval] at h2
    refine ⟨maxNat aw (r - 12 + 1), ?_⟩
    rw [hfetch]
    exact h1.trans h2

/-- Storing returned variables `rets` starting at slot `j ≥ K` under spill budget `K > 0` writes
them to `mem[j .. j + rets.length - 1]` while preserving every slot `< j` (including all spill
slots `< K`) and the stack. -/
theorem goes_storeVarsK {K outs : Nat} {env : List Nat} (hK : K ≠ 0)
    (henv : env.length = outs) (hKout : outs - minNat 12 outs ≤ K) :
    ∀ (rets : List Nat) (j : Nat) {p : Nat} {mem : List Nat} {aw : Nat},
      K ≤ j →
      (∀ m < outs - minNat 12 outs, memRead mem m = nthD env (minNat 12 outs + m) 0) →
      CodeAt code p (storeVarsK K j rets) →
      (∀ r ∈ rets, r < outs) →
      32 * (j + rets.length) < wordMod →
      ∃ mem' aw',
        (∀ k < j, memRead mem' k = memRead mem k) ∧
        memSlice mem' j rets.length = rets.map (fun r => nthD env r 0) ∧
        Machine.Goes cd code ⟨p, env.take (minNat 12 outs), mem, aw, σ⟩
          ⟨p + (storeVarsK K j rets).length, env.take (minNat 12 outs), mem', aw', σ⟩
  | [], _, _, mem, aw, _, _, _, _, _ => ⟨mem, aw, fun _ _ => rfl, rfl, Machine.Goes.refl _⟩
  | r :: rest, j, p, mem, aw, hKj, hsp, hc, hr, hw => by
      have htakeLen : (env.take (minNat 12 outs)).length ≤ 12 := by
        rw [List.length_take, henv]; unfold minNat; split <;> omega
      have hro : r < outs := hr r List.mem_cons_self
      have hc' : CodeAt code p
          (fetchVarK K r ++ ([pushWord (32 * j), .mstore] ++ storeVarsK K (j + 1) rest)) := by
        have hc0 : CodeAt code p
            ((fetchVarK K r ++ [pushWord (32 * j), .mstore]) ++ storeVarsK K (j + 1) rest) := hc
        rwa [List.append_assoc] at hc0
      have hwr : 32 * (r - 12) < wordMod := by
        have hle : r - 12 ≤ K := by
          by_cases hr12 : r < 12
          · omega
          · have hmin12 : minNat 12 outs = 12 := by unfold minNat; rw [if_pos (by omega)]
            omega
        simp only [List.length_cons] at hw
        omega
      obtain ⟨aw₁, h1⟩ := goes_fetchVarK (cd := cd) (mem := mem) (aw := aw) (σ := σ)
        hK henv hro hsp hc'.left hwr
      have hcr := hc'.right
      have h2 : Machine.Goes cd code
          ⟨p + (fetchVarK K r).length, nthD env r 0 :: env.take (minNat 12 outs), mem, aw₁, σ⟩
          ⟨p + (fetchVarK K r).length + 1,
            32 * j :: nthD env r 0 :: env.take (minNat 12 outs), mem, aw₁, σ⟩ :=
        goes_pushWord (by simp only [List.length_cons] at hw; omega) hcr.head
          (by simp only [List.length_cons]; omega)
      have h3 : Machine.Goes cd code
          ⟨p + (fetchVarK K r).length + 1,
            32 * j :: nthD env r 0 :: env.take (minNat 12 outs), mem, aw₁, σ⟩
          ⟨p + (fetchVarK K r).length + 1 + 1,
            env.take (minNat 12 outs), memWrite mem j (nthD env r 0), maxNat aw₁ (j + 1), σ⟩ :=
        Machine.goes_mstore_at hcr.tail.head (by omega)
      have hsp₁ : ∀ m < outs - minNat 12 outs,
          memRead (memWrite mem j (nthD env r 0)) m = nthD env (minNat 12 outs + m) 0 := by
        intro m hm
        rw [memRead_memWrite, if_neg (by omega)]
        exact hsp m hm
      obtain ⟨mem', aw', hpre, hsuf, h4⟩ := goes_storeVarsK hK henv hKout rest (j + 1)
        (p := p + (fetchVarK K r).length + 1 + 1)
        (mem := memWrite mem j (nthD env r 0)) (aw := maxNat aw₁ (j + 1))
        (by omega) hsp₁ hcr.tail.tail (fun x hx => hr x (List.mem_cons_of_mem _ hx))
        (by simp only [List.length_cons] at hw; omega)
      have hlen : p + (fetchVarK K r).length + 1 + 1 + (storeVarsK K (j + 1) rest).length =
          p + (storeVarsK K j (r :: rest)).length := by
        show _ = p + ((fetchVarK K r ++ [pushWord (32 * j), Opcode.mstore]) ++
          storeVarsK K (j + 1) rest).length
        rw [List.length_append, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [hlen] at h4
      refine ⟨mem', aw', ?_, ?_, ((h1.trans h2).trans h3).trans h4⟩
      · intro k hk
        rw [hpre k (Nat.lt_trans hk (Nat.lt_succ_self j)), memRead_memWrite,
          if_neg (Nat.ne_of_lt hk)]
      · show memRead mem' j :: memSlice mem' (j + 1) rest.length = _
        rw [hpre j (Nat.lt_succ_self j), memRead_memWrite, if_pos rfl, hsuf]
        rfl

/-- Spill-budgeted exit code returns `rets.map (fun r => nthD env r 0)` and `σ` from stack
`env.take (outerStk K outs)` and spill memory `mem`. -/
theorem ends_returnOpsK {K outs : Nat} {env : List Nat} {rets : List Nat} {p : Nat}
    (henv : env.length = outs)
    (hsp : ∀ j < outs - outerStk K outs, memRead mem j = nthD env (outerStk K outs + j) 0)
    (hc : CodeAt code p (returnOpsK K rets))
    (hr0 : K = 0 → ∀ r ∈ rets, r < outs ∧ r < 16)
    (hrK : K ≠ 0 → (∀ r ∈ rets, r < outs) ∧ outs - minNat 12 outs ≤ K ∧
      32 * (K + rets.length) < wordMod)
    (hb : rets ≠ [] → outerStk K outs + 2 ≤ 1024)
    (hw0 : K = 0 → 32 * rets.length < wordMod) :
    ∃ g, Machine.Ends cd code ⟨p, env.take (outerStk K outs), mem, aw, σ⟩ g
      (some (rets.map (fun r => nthD env r 0), σ)) := by
  by_cases h0 : K = 0
  · subst h0
    have htake : env.take (outerStk 0 outs) = env :=
      List.take_of_length_le (by simp [outerStk, henv])
    rw [htake]
    exact ends_returnOps hc (by rw [henv]; exact hr0 rfl)
      (by rw [henv]; exact hb) (hw0 rfl)
  · obtain ⟨hr, hKout, hw⟩ := hrK h0
    have hstkEq : outerStk K outs = minNat 12 outs := by unfold outerStk; rw [if_neg h0]
    rw [hstkEq] at hsp hb ⊢
    unfold returnOpsK at hc
    rw [if_neg h0] at hc
    cases rets with
    | nil => exact Machine.ends_stop (CodeAt.head (frag := []) hc)
    | cons r rs =>
        have htakeLen : (env.take (minNat 12 outs)).length ≤ 12 := by
          rw [List.length_take, henv]; unfold minNat; split <;> omega
        have hc' : CodeAt code p (storeVarsK K K (r :: rs) ++
            [pushWord (32 * (r :: rs).length), pushWord (32 * K), .ret]) := hc
        obtain ⟨mem', aw', _, hslice, h1⟩ := goes_storeVarsK (cd := cd) (σ := σ) (env := env)
          h0 henv hKout (r :: rs) K (mem := mem) (aw := aw) (Nat.le_refl K) hsp hc'.left hr hw
        have hc2 := hc'.right
        have h2 : Machine.Goes cd code
            ⟨p + (storeVarsK K K (r :: rs)).length, env.take (minNat 12 outs), mem', aw', σ⟩
            ⟨p + (storeVarsK K K (r :: rs)).length + 1,
              32 * (r :: rs).length :: env.take (minNat 12 outs), mem', aw', σ⟩ :=
          goes_pushWord (by omega) hc2.head (by omega)
        have h3 : Machine.Goes cd code
            ⟨p + (storeVarsK K K (r :: rs)).length + 1,
              32 * (r :: rs).length :: env.take (minNat 12 outs), mem', aw', σ⟩
            ⟨p + (storeVarsK K K (r :: rs)).length + 1 + 1,
              32 * K :: 32 * (r :: rs).length :: env.take (minNat 12 outs), mem', aw', σ⟩ :=
          goes_pushWord (by omega) hc2.tail.head (by simp only [List.length_cons]; omega)
        have hend : ∃ g, Machine.Ends cd code
            ⟨p + (storeVarsK K K (r :: rs)).length + 1 + 1,
              32 * K :: 32 * (r :: rs).length :: env.take (minNat 12 outs), mem', aw', σ⟩ g
            (some ((r :: rs).map (fun r => nthD env r 0), σ)) := by
          have h := Machine.ends_return_slice (cd := cd) (st := env.take (minNat 12 outs))
            (mem := mem') (aw := aw') (σ := σ) (off := K) (len := (r :: rs).length)
            hc2.tail.tail.head
          rwa [hslice] at h
        exact ((h1.trans h2).trans h3).ends hend

end Runs

/-! ### The code around a diagram in its program -/

/-- The listing before the code of a diagram binds no label. -/
theorem binders_codePrefixK (K params locals : Nat) :
    binders (codePrefixK K params locals) = [] := by
  unfold codePrefixK
  rw [binders_append, binders_plainPoints]
  exact binders_plainPoints _

/-- The listing before the code of a diagram has one reference, to the label of the revert. -/
theorem references_codePrefixK (K params locals : Nat) :
    references (codePrefixK K params locals) = [revertLabel] := by
  unfold codePrefixK
  rw [references_append, references_plainPoints]
  exact congrArg (revertLabel :: ·) (references_plainPoints _)

/-- The listing before the code of a diagram binds no label. -/
theorem binders_codePrefix (params locals : Nat) : binders (codePrefix params locals) = [] :=
  binders_codePrefixK 0 params locals

/-- The listing before the code of a diagram has one reference, to the label of the revert. -/
theorem references_codePrefix (params locals : Nat) :
    references (codePrefix params locals) = [revertLabel] :=
  references_codePrefixK 0 params locals

/-- The listing after the code of a diagram under spill budget `K`. -/
theorem codeSuffixK_eq_some {K outs : Nat} {rets : List Nat} {s : List (Point evmTarget EvmLabel)}
    (h : codeSuffixK K outs rets = some s) :
    (K = 0 → ∀ r ∈ rets, r < outs ∧ r < 16) ∧
      (K ≠ 0 → (∀ r ∈ rets, r < outs) ∧ outs - minNat 12 outs ≤ K ∧
        32 * (K + rets.length) < wordMod) ∧
      s = plainPoints (returnOpsK K rets) ++ .label revertLabel :: plainPoints revertCode := by
  unfold codeSuffixK at h
  cases hr : returnVarsK K outs rets with
  | none =>
      rw [hr] at h
      cases h
  | some c =>
      rw [hr] at h
      cases h
      obtain ⟨rfl, h0, hK⟩ := returnVarsK_eq_some hr
      exact ⟨h0, hK, rfl⟩

/-- The listing after the code of a diagram: the exit code, the binder of the label of the
revert, and the revert. -/
theorem codeSuffix_eq_some {outs : Nat} {rets : List Nat} {s : List (Point evmTarget EvmLabel)}
    (h : codeSuffix outs rets = some s) :
    (∀ r ∈ rets, r < outs ∧ r < 16) ∧
      s = plainPoints (returnOps rets) ++ .label revertLabel :: plainPoints revertCode := by
  obtain ⟨h0, _, hs⟩ := codeSuffixK_eq_some (K := 0) h
  exact ⟨h0 rfl, hs⟩

/-- The listing after the code of a diagram binds the label of the revert. -/
theorem binders_codeSuffix (c : List Opcode) :
    binders (plainPoints c ++ .label revertLabel :: plainPoints revertCode) = [revertLabel] := by
  rw [binders_append, binders_plainPoints]
  rfl

/-- The listing after the code of a diagram has no reference to a label. -/
theorem references_codeSuffix (c : List Opcode) :
    references (plainPoints c ++ .label revertLabel :: plainPoints revertCode) = [] := by
  rw [references_append, references_plainPoints]
  rfl

/-- The parts of the code of a call around a diagram under spill budget `K`, in the program `code`
with the addresses `addr`. -/
structure FramePlaced (K : Nat) (code : List Opcode) (addr : EvmLabel → Nat) (params locals : Nat)
    (l : List (Point evmTarget EvmLabel)) (c : List Opcode) : Prop where
  test : CodeAt code 0 (sizeTest params)
  branch : Placed addr code (plainPoints (sizeTest params))
    (.jump .iftrue revertLabel :: plainPoints (loadVarsK K params locals))
  load : CodeAt code
    (pcAfter addr (plainPoints (sizeTest params) ++ [.jump .iftrue revertLabel]))
    (loadVarsK K params locals)
  entry : pcAfter addr (codePrefixK K params locals) =
    pcAfter addr (plainPoints (sizeTest params) ++ [.jump .iftrue revertLabel])
      + (loadVarsK K params locals).length
  exit : CodeAt code (pcAfter addr (codePrefixK K params locals ++ l)) c
  revertAddr : addr revertLabel < 2 ^ 16
  revert : ∃ k, jumpTarget code (addr revertLabel) = some k ∧ CodeAt code (k + 1) revertCode

/-- The parts of a placed listing of a call around a diagram are in the program. -/
theorem FramePlaced.of_placed {K : Nat} {code : List Opcode} {addr : EvmLabel → Nat}
    {params locals : Nat} {l : List (Point evmTarget EvmLabel)} {c : List Opcode}
    (hP : Placed addr code [] (codePrefixK K params locals ++ l
      ++ (plainPoints c ++ .label revertLabel :: plainPoints revertCode))) :
    FramePlaced K code addr params locals l c := by
  have hPre : Placed addr code [] (plainPoints (sizeTest params)
      ++ (.jump .iftrue revertLabel :: plainPoints (loadVarsK K params locals))) := by
    have h := hP
    rw [List.append_assoc] at h
    exact h.left
  have hS : Placed addr code (codePrefixK K params locals ++ l)
      (plainPoints c ++ .label revertLabel :: plainPoints revertCode) := hP.right
  have hLab := hS.right
  refine ⟨hPre.left.plainPoints_only, hPre.right, hPre.right.tail.plainPoints_only, ?_,
    hS.plainPoints_at, hLab.label_at.1, _, hLab.label_at.2, ?_⟩
  · have he : codePrefixK K params locals
        = (plainPoints (sizeTest params) ++ [.jump .iftrue revertLabel])
          ++ plainPoints (loadVarsK K params locals) := by
      unfold codePrefixK
      rw [List.append_assoc]
      rfl
    rw [he, pcAfter_append, pcAfter_plainPoints]
  · have h := hLab.tail.plainPoints_only
    rw [pcAfter_label] at h
    exact h

/-! ### The runs of the code around a diagram -/

section FrameRuns

variable {cd : CallData} {K : Nat} {code : List Opcode} {addr : EvmLabel → Nat}
  {params locals : Nat} {l : List (Point evmTarget EvmLabel)} {c : List Opcode} {σ : Nat → Nat}

/-- A call with data shorter than the selector and the arguments reverts. -/
theorem FramePlaced.short (F : FramePlaced K code addr params locals l c)
    (hw : 4 + 32 * params < wordMod) (hshort : wrap256 cd.size < 4 + 32 * params) :
    ∃ g, Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g none := by
  obtain ⟨k, hk, hrev⟩ := F.revert
  have h1 := goes_sizeTest (cd := cd) (mem := []) (aw := 0) (σ := σ) (st := []) F.test (by decide) hw
  rw [if_pos hshort, Nat.zero_add] at h1
  have h2 : Machine.Goes cd code ⟨pcAfter addr (plainPoints (sizeTest params)), [1], [], 0, σ⟩
      ⟨k + 1, [], [], 0, σ⟩ :=
    F.branch.goes_iftrue_taken F.revertAddr hk (by decide) (by decide)
  rw [pcAfter_plainPoints] at h2
  have hrev' : CodeAt code (k + 1) [.push0, .push0, .revert] := hrev
  have h3 : Machine.Goes cd code ⟨k + 1, [], [], 0, σ⟩ ⟨k + 1 + 1, [0], [], 0, σ⟩ :=
    Machine.goes_push0 hrev'.head (by decide)
  have h4 : Machine.Goes cd code ⟨k + 1 + 1, [0], [], 0, σ⟩ ⟨k + 1 + 1 + 1, [0, 0], [], 0, σ⟩ :=
    Machine.goes_push0 hrev'.tail.head (by decide)
  exact (((h1.trans h2).trans h3).trans h4).ends (Machine.ends_revert hrev'.tail.tail.head)

/-- A call with the data of the selector and the arguments comes to the first opcode of the
diagram with the stack-resident variables on the stack and any spilled variables in memory. -/
theorem FramePlaced.goes_entry (F : FramePlaced K code addr params locals l c)
    (hw : 4 + 32 * params < wordMod) (hd : outerStk K (params + locals) ≤ 1024)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * params) :
    ∃ mem' aw',
      (∀ j < (params + locals) - outerStk K (params + locals),
        memRead mem' j = nthD (cd.args params ++ List.replicate locals 0)
          (outerStk K (params + locals) + j) 0) ∧
      Machine.Goes cd code ⟨0, [], [], 0, σ⟩
        ⟨pcAfter addr (codePrefixK K params locals),
          (cd.args params ++ List.replicate locals 0).take (outerStk K (params + locals)),
          mem', aw', σ⟩ := by
  have h1 := goes_sizeTest (cd := cd) (mem := []) (aw := 0) (σ := σ) (st := []) F.test (by decide) hw
  rw [if_neg hlong, Nat.zero_add] at h1
  have h2 := F.branch.goes_iftrue_skipped (cd := cd) (st := []) (mem := []) (aw := 0) (σ := σ)
    F.revertAddr (by decide)
  rw [pcAfter_plainPoints] at h2
  obtain ⟨mem', aw', hsp, h3⟩ := goes_loadVarsK (cd := cd) (σ := σ) F.load hd (Nat.le_of_lt hw)
  rw [← F.entry] at h3
  exact ⟨mem', aw', hsp, (h1.trans h2).trans h3⟩

end FrameRuns

/-! ### The listing of a call around a lowered diagram -/

section Listing

variable {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S} {w : WiringDiagram S}
  {l s : List (Point evmTarget EvmLabel)} {K params locals outs : Nat} {rets : List Nat}

/-- The listing of a call around a lowered diagram binds no label two times. -/
theorem lowerDiagram_nodup_frame (hl : lowerDiagram ops w = some l)
    (hs : codeSuffixK K outs rets = some s) :
    (binders (codePrefixK K params locals ++ l ++ s)).Nodup := by
  obtain ⟨_, _, rfl⟩ := codeSuffixK_eq_some hs
  refine lowerDiagram_nodup_around hl ?_ ?_
  · rw [binders_codePrefixK, binders_codeSuffix]
    exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · rw [binders_codePrefixK, binders_codeSuffix]
    intro ℓ hℓ
    cases List.mem_singleton.mp hℓ
    rfl

/-- The listing of a call around a lowered diagram of at most `2 ^ 16` bytes has its parts in
its machine code. -/
theorem lowerDiagram_framePlaced (hl : lowerDiagram ops w = some l)
    (hs : codeSuffixK K outs rets = some s)
    (hsize : listingSize (codePrefixK K params locals ++ l ++ s) ≤ 2 ^ 16) :
    FramePlaced K (assemble (codePrefixK K params locals ++ l ++ s))
      (fun ℓ => labelOffset ℓ 0 (codePrefixK K params locals ++ l ++ s)) params locals l
      (returnOpsK K rets) := by
  have hn := lowerDiagram_nodup_frame (K := K) (params := params) (locals := locals) hl hs
  obtain ⟨_, _, rfl⟩ := codeSuffixK_eq_some hs
  exact FramePlaced.of_placed (placed_of_nodup hn hsize)

end Listing

section EvmListing

variable {L : Layout} {w : WiringDiagram evmSig} {l s : List (Point evmTarget EvmLabel)}
  {params locals : Nat} {rets : List Nat} {cd : CallData}

/-- Argument position and entry stack-depth bounds of a framed lowered diagram. -/
theorem lowerDiagram_argument_bounds (hl : lowerDiagram evmOpCode w = some l)
    (hsize : listingSize (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s) < 2 ^ 16)
    (hports : w.outerIn.portCount 0 = params + locals) :
    4 + 32 * params < wordMod ∧
      outerStk (diagramSpillSlots w) (params + locals) ≤ 1024 := by
  have hp : params < 2 ^ 16 := by
    have h1 := params_le_listingSize_codePrefixK (diagramSpillSlots w) params locals
    rw [listingSize_append, listingSize_append] at hsize
    omega
  have hd := lowerDiagram_entry_stk_le hl
  rw [hports] at hd
  exact ⟨Nat.lt_of_lt_of_le (m := 2 ^ 32) (by omega) (by decide), hd⟩

/-- A call with data shorter than the selector and the arguments reverts, in the listing of a
call around a lowered diagram. -/
theorem frameListing_short (hl : lowerDiagram evmOpCode w = some l)
    (hs : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) rets = some s)
    (hsize : listingSize (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s) < 2 ^ 16)
    (hports : w.outerIn.portCount 0 = params + locals)
    (hshort : wrap256 cd.size < 4 + 32 * params) (σ : Nat → Nat) :
    ∃ g, Machine.Ends cd (assemble (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s))
      ⟨0, [], [], 0, σ⟩ g none :=
  (lowerDiagram_framePlaced hl hs (Nat.le_of_lt hsize)).short
    (lowerDiagram_argument_bounds hl hsize hports).1 hshort

/-- A run of the diagram to its exit is a call that returns, in the listing of a call around
the lowered diagram. -/
theorem frameListing_returns (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    (hs : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) rets = some s)
    (hsize : listingSize (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s) < 2 ^ 16)
    (hports : w.outerIn.portCount 0 = params + locals)
    (hbound : rets ≠ [] → outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + 2 ≤ 1024)
    (hrets : rets.length < 2 ^ 16)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * params)
    {inVals outVals : List (Tagged EvmVal)} {st st' : State EvmPart} {σ : Nat → Nat}
    (hin : inVals.map wordOf = cd.args params ++ List.replicate locals 0)
    (hout : outVals.length = w.outerOut.portCount 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals st 0 outVals st')
    (hrel : L.Rel st σ) :
    ∃ σ' g, L.Rel st' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Ends cd (assemble (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s))
        ⟨0, [], [], 0, σ⟩ g
        (some (rets.map (fun r => nthD (outVals.map wordOf) r 0), σ')) := by
  have hn := lowerDiagram_nodup_frame (K := diagramSpillSlots w) (params := params)
    (locals := locals) hl hs
  have F := lowerDiagram_framePlaced (K := diagramSpillSlots w) (params := params)
    (locals := locals) hl hs (Nat.le_of_lt hsize)
  obtain ⟨hw, hd⟩ := lowerDiagram_argument_bounds hl hsize hports
  obtain ⟨hr0, hrK, _⟩ := codeSuffixK_eq_some hs
  have hlen : inVals.length = w.outerIn.portCount 0 := by
    have h := congrArg List.length hin
    rw [List.length_map, List.length_append, CallData.length_args, List.length_replicate] at h
    rw [h, hports]
  have hpl : listingSize (codePrefixK (diagramSpillSlots w) params locals ++ l) ≤ 2 ^ 16 := by
    rw [listingSize_append] at hsize
    omega
  obtain ⟨mem₁, aw₁, hspInit, hentry⟩ := F.goes_entry (cd := cd) (σ := σ) hw hd hlong
  have hInit' : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem₁ j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0 := by
    rw [hports, hin]
    exact hspInit
  obtain ⟨mem', aw', σ', hrel', hframe, houtLen, hspOut, hgo⟩ := evmLower_runs (cd := cd)
    (post := s) (mem := mem₁) (aw := aw₁) hok hcov hl (labelsAt_labelOffset hn) hpl hlen hInit'
    hruns hrel
  rw [hin, hports] at hgo
  have hspOut' : ∀ j < w.outerOut.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
      memRead mem' j = nthD (outVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0 := fun j hj =>
    hspOut j (by rw [houtLen]; exact hj)
  have hend := ends_returnOpsK (cd := cd) (mem := mem') (aw := aw') (σ := σ')
    (K := diagramSpillSlots w) (outs := w.outerOut.portCount 0) (env := outVals.map wordOf)
    (rets := rets) (by rw [List.length_map, hout]) hspOut' F.exit hr0 hrK hbound
    (fun _ => Nat.lt_of_lt_of_le (m := 2 ^ 32) (by omega) (by decide))
  obtain ⟨g, hg⟩ := (hentry.trans hgo).ends hend
  exact ⟨σ', g, hrel', hframe, hg⟩

/-- A run of the diagram that stops is a call that reverts, in the listing of a call around
the lowered diagram. -/
theorem frameListing_reverts (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    (hs : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) rets = some s)
    (hsize : listingSize (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s) < 2 ^ 16)
    (hports : w.outerIn.portCount 0 = params + locals)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * params)
    {inVals : List (Tagged EvmVal)} {st : State EvmPart} {σ : Nat → Nat}
    (hin : inVals.map wordOf = cd.args params ++ List.replicate locals 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals st) (hrel : L.Rel st σ) :
    ∃ g, Machine.Ends cd (assemble (codePrefixK (diagramSpillSlots w) params locals ++ l ++ s))
      ⟨0, [], [], 0, σ⟩ g none := by
  have hn := lowerDiagram_nodup_frame (K := diagramSpillSlots w) (params := params)
    (locals := locals) hl hs
  have F := lowerDiagram_framePlaced (K := diagramSpillSlots w) (params := params)
    (locals := locals) hl hs (Nat.le_of_lt hsize)
  obtain ⟨hw, hd⟩ := lowerDiagram_argument_bounds hl hsize hports
  have hlen : inVals.length = w.outerIn.portCount 0 := by
    have h := congrArg List.length hin
    rw [List.length_map, List.length_append, CallData.length_args, List.length_replicate] at h
    rw [h, hports]
  have hpl : listingSize (codePrefixK (diagramSpillSlots w) params locals ++ l) ≤ 2 ^ 16 := by
    rw [listingSize_append] at hsize
    omega
  obtain ⟨mem₁, aw₁, hspInit, hentry⟩ := F.goes_entry (cd := cd) (σ := σ) hw hd hlong
  have hInit' : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem₁ j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0 := by
    rw [hports, hin]
    exact hspInit
  have hend := evmLower_stops (cd := cd) (post := s) (mem := mem₁) (aw := aw₁) hok hcov hl
    (labelsAt_labelOffset hn) hpl hlen hInit' hstops hrel
  rw [hin, hports] at hend
  exact hentry.ends hend

end EvmListing

/-! ### The listing with fallthrough -/

section Fallthrough

variable {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S} {w : WiringDiagram S}
  {l s : List (Point evmTarget EvmLabel)} {K params locals outs : Nat} {rets : List Nat}

/-- Each label that the listing with fallthrough of a call around a lowered diagram refers to
is a label that it binds. -/
theorem fallthrough_frame_closed (hl : lowerDiagram ops w = some l)
    (hs : codeSuffixK K outs rets = some s) :
    ∀ ℓ ∈ references (codePrefixK K params locals ++ fallthrough l ++ s),
      ℓ ∈ binders (codePrefixK K params locals ++ fallthrough l ++ s) := by
  obtain ⟨_, _, rfl⟩ := codeSuffixK_eq_some hs
  intro ℓ hℓ
  rw [references_append, references_append, references_codePrefixK, references_codeSuffix,
    List.append_nil] at hℓ
  rw [binders_append, binders_append, binders_codePrefixK, binders_codeSuffix]
  cases List.mem_append.mp hℓ with
  | inl h =>
      cases List.mem_singleton.mp h
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | inr h =>
      exact List.mem_append_left _
        (List.mem_append_right _ (fallthrough_closed (lowerDiagram_references hl) ℓ h))

/-- The machine code of the listing with fallthrough of a call around a lowered diagram has
at most the bytes of the listing of the call. -/
theorem codeSize_fallthrough_frame :
    codeSize (assemble (codePrefixK K params locals ++ fallthrough l ++ s))
      ≤ listingSize (codePrefixK K params locals ++ l ++ s) := by
  have h := (Elides.append (codePrefixK K params locals) (elides_fallthrough l) s).size_le
  have he : codeSize (assemble (codePrefixK K params locals ++ fallthrough l ++ s))
      = listingSize (codePrefixK K params locals ++ fallthrough l ++ s) :=
    codeSize_assembleAt _ _
  rw [he]
  exact h

end Fallthrough

/-! ### MiniStele -/

/-- The element of a list of words at an index is the variable of MiniStele at the index. -/
theorem nthD_eq_lookup : ∀ (env : List Nat) (r : Nat), nthD env r 0 = MiniStele.lookup env r
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: env, r + 1 => nthD_eq_lookup env r

/-- The words of the values of a list of words. -/
theorem map_wordOf_word : ∀ xs : List Nat, (xs.map word).map wordOf = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (map_wordOf_word xs)

/-- The layout covers each operation of the diagram of a function. -/
def Layout.coversFunction (L : Layout) (f : MiniStele.SFun) : Bool :=
  match MiniStele.lower f.vars f.body with
  | some w => L.coversDiagram w
  | none => false

section Function

variable {L : Layout} {f : MiniStele.SFun} {cd : CallData}
  {w : WiringDiagram evmSig} {l s : List (Point evmTarget EvmLabel)}

/-- A call of a function with a result returns, in the listing of the call around the lowered
diagram of the function. -/
theorem functionListing_returns (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hw : MiniStele.lower f.vars f.body = some w) (hin : w.outerIn.portCount 0 = f.vars)
    (hout : w.outerOut.portCount 0 = f.vars) (hl : lowerDiagram evmOpCode w = some l)
    (hs : codeSuffixK (diagramSpillSlots w) f.vars f.rets = some s)
    (hsize : listingSize (codePrefixK (diagramSpillSlots w) f.params f.locals ++ l ++ s) < 2 ^ 16)
    (hbound : f.rets ≠ [] → outerStk (diagramSpillSlots w) f.vars + 2 ≤ 1024)
    (hrets : f.rets.length < 2 ^ 16)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * f.params)
    {store store' : MiniStele.Store} {env' : List Nat} {σ : Nat → Nat}
    (hexec : MiniStele.ExecSStmt cd.callvalue f.body (f.entry (cd.args f.params)) store
      (some (env', store')))
    (hrel : L.Rel (MiniStele.stateOf store) σ) :
    ∃ σ' g, L.Rel (MiniStele.stateOf store') σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Ends cd (assemble (codePrefixK (diagramSpillSlots w) f.params f.locals ++ l ++ s))
        ⟨0, [], [], 0, σ⟩ g (some (f.returned env', σ')) := by
  have hlen : (f.entry (cd.args f.params)).length = f.vars :=
    f.length_entry (cd.length_args f.params)
  have hlen' : env'.length = f.vars := (hexec.length_eq rfl).trans hlen
  have hruns := MiniStele.lower_runs hexec (by rw [hlen]; exact hw)
  have hs' : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) f.rets = some s := by
    rw [hout]
    exact hs
  obtain ⟨σ', g, hrel', hframe, hg⟩ := frameListing_returns (params := f.params)
    (locals := f.locals) hok hcov hl hs' hsize hin (by rw [hout]; exact hbound) hrets hlong
    (map_wordOf_word _) (by rw [List.length_map, hlen', hout]) hruns hrel
  refine ⟨σ', g, hrel', hframe, ?_⟩
  have he : f.rets.map (fun r => nthD ((env'.map word).map wordOf) r 0) = f.returned env' := by
    rw [map_wordOf_word]
    exact List.map_congr_left fun r _ => nthD_eq_lookup env' r
  rw [he] at hg
  exact hg

/-- A call of a function that reverts is a revert, in the listing of the call around the
lowered diagram of the function. -/
theorem functionListing_reverts (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hw : MiniStele.lower f.vars f.body = some w) (hin : w.outerIn.portCount 0 = f.vars)
    (hout : w.outerOut.portCount 0 = f.vars) (hl : lowerDiagram evmOpCode w = some l)
    (hs : codeSuffixK (diagramSpillSlots w) f.vars f.rets = some s)
    (hsize : listingSize (codePrefixK (diagramSpillSlots w) f.params f.locals ++ l ++ s) < 2 ^ 16)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * f.params)
    {store : MiniStele.Store} {σ : Nat → Nat}
    (hexec : MiniStele.ExecSStmt cd.callvalue f.body (f.entry (cd.args f.params)) store none)
    (hrel : L.Rel (MiniStele.stateOf store) σ) :
    ∃ g, Machine.Ends cd (assemble (codePrefixK (diagramSpillSlots w) f.params f.locals ++ l ++ s))
      ⟨0, [], [], 0, σ⟩ g none := by
  have hlen : (f.entry (cd.args f.params)).length = f.vars :=
    f.length_entry (cd.length_args f.params)
  have hstops := MiniStele.lower_stops hexec (by rw [hlen]; exact hw)
  have hs' : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) f.rets = some s := by
    rw [hout]
    exact hs
  exact frameListing_reverts (params := f.params) (locals := f.locals) hok hcov hl hs' hsize hin
    hlong (map_wordOf_word _) hstops hrel

end Function

/-! ### The machine code of a call -/

section Compiled

variable {L : Layout} {cd : CallData}

/-- The run of the listing with fallthrough of a call around a lowered diagram: a run of the
listing of the call to an end is a run of the listing with fallthrough to the same end, with
at most its gas. -/
theorem frameListing_fallthrough {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S}
    {w : WiringDiagram S} {l s : List (Point evmTarget EvmLabel)} {K params locals outs : Nat}
    {rets : List Nat} (hl : lowerDiagram ops w = some l) (hs : codeSuffixK K outs rets = some s)
    (hsize : listingSize (codePrefixK K params locals ++ l ++ s) < 2 ^ 16)
    (hshape : wellShaped Prod.snd [] [] (codePrefixK K params locals ++ fallthrough l ++ s) = true)
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat} {g : Nat} {r : Option (List Nat × (Nat → Nat))}
    (h : Machine.Ends cd (assemble (codePrefixK K params locals ++ l ++ s)) ⟨0, [], mem, aw, σ⟩ g r) :
    ∃ g', g' ≤ g ∧ Machine.Ends cd
      (assemble (codePrefixK K params locals ++ fallthrough l ++ s)) ⟨0, [], mem, aw, σ⟩ g' r :=
  fallthrough_ends (st := []) (lowerDiagram_nodup_frame hl hs) hsize
    (fallthrough_frame_closed hl hs) hshape h

section Diagram

variable {w : WiringDiagram evmSig} {params locals : Nat} {rets : List Nat}
  {code : List Opcode}

/-- A call of the machine code of a diagram with data shorter than the selector and the
arguments reverts. -/
theorem compileDiagram_short
    (hc : compileDiagram evmOpCode params locals rets w = some code)
    (hshort : wrap256 cd.size < 4 + 32 * params) (σ : Nat → Nat) :
    ∃ g, Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g none := by
  obtain ⟨l, s, hin, hl, hs, rfl, _, hsize, hshape⟩ := compileDiagram_eq_some hc
  obtain ⟨g, hg⟩ := frameListing_short hl hs hsize hin hshort σ
  obtain ⟨g', _, hg'⟩ := frameListing_fallthrough hl hs hsize hshape hg
  exact ⟨g', hg'⟩

/-- Semantic preservation of the machine code of a diagram, for a run to the exit. -/
theorem compileDiagram_returns
    (hc : compileDiagram evmOpCode params locals rets w = some code) (hok : L.ok = true)
    (hcov : L.coversDiagram w = true) (hlong : ¬ wrap256 cd.size < 4 + 32 * params)
    {inVals outVals : List (Tagged EvmVal)} {st st' : State EvmPart} {σ : Nat → Nat}
    (hin : inVals.map wordOf = cd.args params ++ List.replicate locals 0)
    (hout : outVals.length = w.outerOut.portCount 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals st 0 outVals st')
    (hrel : L.Rel st σ) :
    ∃ σ' g, L.Rel st' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g
        (some (rets.map (fun r => nthD (outVals.map wordOf) r 0), σ')) := by
  obtain ⟨_, hbound, hrets⟩ := compileDiagram_bounds hc
  obtain ⟨l, s, hports, hl, hs, rfl, _, hsize, hshape⟩ := compileDiagram_eq_some hc
  obtain ⟨σ', g, hrel', hframe, hg⟩ := frameListing_returns hok hcov hl hs hsize hports
    hbound hrets hlong hin hout hruns hrel
  obtain ⟨g', _, hg'⟩ := frameListing_fallthrough hl hs hsize hshape hg
  exact ⟨σ', g', hrel', hframe, hg'⟩

/-- Semantic preservation of the machine code of a diagram, for a run that stops: the run of
the machine code from its first opcode ends with a revert. -/
theorem compileDiagram_reverts
    (hc : compileDiagram evmOpCode params locals rets w = some code) (hok : L.ok = true)
    (hcov : L.coversDiagram w = true) (hlong : ¬ wrap256 cd.size < 4 + 32 * params)
    {inVals : List (Tagged EvmVal)} {st : State EvmPart} {σ : Nat → Nat}
    (hin : inVals.map wordOf = cd.args params ++ List.replicate locals 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals st) (hrel : L.Rel st σ) :
    ∃ g, Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g none := by
  obtain ⟨l, s, hports, hl, hs, rfl, _, hsize, hshape⟩ := compileDiagram_eq_some hc
  obtain ⟨g, hg⟩ := frameListing_reverts hok hcov hl hs hsize hports hlong hin hstops hrel
  obtain ⟨g', _, hg'⟩ := frameListing_fallthrough hl hs hsize hshape hg
  exact ⟨g', hg'⟩

end Diagram

variable {f : MiniStele.SFun} {code : List Opcode}

/-- The machine code of a function has less than `2 ^ 16` bytes. -/
theorem compileFunction_codeSize (hc : compileFunction f = some code) :
    codeSize code < 2 ^ 16 := by
  obtain ⟨w, l, s, _, _, _, _, _, rfl, _, hsize, _⟩ := compileFunction_eq_some hc
  exact Nat.lt_of_le_of_lt codeSize_fallthrough_frame hsize

/-- A call of the machine code of a function with data shorter than the selector and the
arguments reverts. -/
theorem compileFunction_short (hc : compileFunction f = some code)
    (hshort : wrap256 cd.size < 4 + 32 * f.params) (σ : Nat → Nat) :
    ∃ g, Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g none := by
  obtain ⟨w, l, s, _, hin, hout, hl, hs, rfl, _, hsize, hshape⟩ := compileFunction_eq_some hc
  have hs' : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) f.rets = some s := by
    rw [hout]
    exact hs
  obtain ⟨g, hg⟩ := frameListing_short (params := f.params) (locals := f.locals) hl hs' hsize
    hin hshort σ
  obtain ⟨g', _, hg'⟩ := frameListing_fallthrough hl hs' hsize hshape hg
  exact ⟨g', hg'⟩

/-- Semantic preservation of the compilation of a function, for a call with a result. -/
theorem compileFunction_returns (hc : compileFunction f = some code) (hok : L.ok = true)
    (hcov : L.coversFunction f = true) (hlong : ¬ wrap256 cd.size < 4 + 32 * f.params)
    {store store' : MiniStele.Store} {out : List Nat} {σ : Nat → Nat}
    (hexec : f.Exec cd.callvalue (cd.args f.params) store (some (out, store')))
    (hrel : L.Rel (MiniStele.stateOf store) σ) :
    ∃ σ' g, L.Rel (MiniStele.stateOf store') σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g (some (out, σ')) := by
  obtain ⟨w, l, s, hw, hin, hout, hl, hs, rfl, _, hsize, hshape⟩ := compileFunction_eq_some hc
  obtain ⟨w', hw', _, hbound, hrets⟩ := compileFunction_bounds hc
  cases hw.symm.trans hw'
  have hcov' : L.coversDiagram w = true := by
    unfold Layout.coversFunction at hcov
    rw [hw] at hcov
    exact hcov
  have hs' : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) f.rets = some s := by
    rw [hout]
    exact hs
  obtain ⟨r, hr, hres⟩ := hexec
  cases r with
  | none => cases hres
  | some p =>
      obtain ⟨env', st⟩ := p
      have hres' : some (out, store') = some (f.returned env', st) := hres
      cases hres'
      obtain ⟨σ', g, hrel', hframe, hg⟩ := functionListing_returns hok hcov' hw hin hout hl hs
        hsize hbound hrets hlong hr hrel
      obtain ⟨g', _, hg'⟩ := frameListing_fallthrough hl hs' hsize hshape hg
      exact ⟨σ', g', hrel', hframe, hg'⟩

/-- Semantic preservation of the compilation of a function, for a call that reverts: the run
of the machine code from its first opcode ends with a revert. -/
theorem compileFunction_reverts (hc : compileFunction f = some code) (hok : L.ok = true)
    (hcov : L.coversFunction f = true) (hlong : ¬ wrap256 cd.size < 4 + 32 * f.params)
    {store : MiniStele.Store} {σ : Nat → Nat}
    (hexec : f.Exec cd.callvalue (cd.args f.params) store none)
    (hrel : L.Rel (MiniStele.stateOf store) σ) :
    ∃ g, Machine.Ends cd code ⟨0, [], [], 0, σ⟩ g none := by
  obtain ⟨w, l, s, hw, hin, hout, hl, hs, rfl, _, hsize, hshape⟩ := compileFunction_eq_some hc
  have hcov' : L.coversDiagram w = true := by
    unfold Layout.coversFunction at hcov
    rw [hw] at hcov
    exact hcov
  have hs' : codeSuffixK (diagramSpillSlots w) (w.outerOut.portCount 0) f.rets = some s := by
    rw [hout]
    exact hs
  obtain ⟨r, hr, hres⟩ := hexec
  cases r with
  | some p => cases hres
  | none =>
      obtain ⟨g, hg⟩ := functionListing_reverts hok hcov' hw hin hout hl hs hsize hlong hr hrel
      obtain ⟨g', _, hg'⟩ := frameListing_fallthrough hl hs' hsize hshape hg
      exact ⟨g', hg'⟩

end Compiled

end Sonatina
