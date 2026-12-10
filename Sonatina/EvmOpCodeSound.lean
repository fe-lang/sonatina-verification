import Sonatina.EvmLowerContract
import Sonatina.EvmLayoutHeap
import Sonatina.ListNat

/-!
# Soundness of the code of the EVM operations and the EVM lowering contract

Every operation of `evmSig` covered by a checked storage layout `L` satisfies `OpCode.Sound`
for `evmOpSem cd.callvalue`, `wordOf`, and `L.Framed F` (`evmOpCode_sound`), and therefore
every box of a covered diagram does (`evmOpCode_sound_boxes`).

Instantiates the lowering contract (`EvmLower.evmLowerVerified`) and the composed sharing +
lowering pass (`EvmLower.evmShareThenLower := (shareVerified fuel).trans (evmLowerVerified …)`)
with zero axioms.

At the boundary to `EvmMachine`, projects relational runs of `evmSig` diagrams into machine
runs preserving `Layout.Rel` and non-owned storage (`evmLower_runs_placed`,
`evmLower_stops_placed`, `evmLower_runs`, `evmLower_stops`, `evmLower_runs_assemble`,
`evmLower_stops_assemble`).

References: O'Hearn, Reynolds, Yang, "Local Reasoning about Programs that Alter Data
Structures", CSL 2001, for the frame rule. Rouvoet, Krebbers, Visser, "Intrinsically Typed
Compilation with Nameless Labels", Proc. ACM Program. Lang. 5 (POPL), 2021. Aberlé,
"Compositional Program Verification with Polynomial Functors in Dependent Type Theory",
arXiv:2604.01303, 2026. Wood, "Ethereum: A Secure Decentralised Generalised Transaction
Ledger" (the Ethereum Yellow Paper), Section 9 and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude Prelude.Container ListNat
open scoped Prelude

/-! ### Local helpers -/

/-- The reduction of a number to a word is a word. -/
private theorem wrap256_lt (n : Nat) : wrap256 n < wordMod :=
  Nat.mod_lt n (Nat.two_pow_pos 256)

/-- The key of a slot of a checked layout is a word. -/
private theorem Layout.slot_lt_wordMod {L : Layout} (hok : L.ok = true) {k : Nat}
    (hk : k ∈ L.slots) : k < wordMod :=
  have h : L.slots.all (fun k => decide (k < wordMod)) = true :=
    and_true_left (and_true_left hok)
  of_decide_eq_true (all_of_mem (p := fun k => decide (k < wordMod)) h hk)

/-- An array of a checked layout ends at a key that is at most `2 ^ 256`, and its length is a
word. -/
private theorem Layout.array_le_wordMod {L : Layout} (hok : L.ok = true) {p : Nat × Nat}
    (hp : p ∈ L.arrays) : p.1 + p.2 ≤ wordMod ∧ p.2 < wordMod :=
  have h : L.arrays.all
      (fun p => decide (p.1 + p.2 ≤ wordMod) && decide (p.2 < wordMod)) = true :=
    and_true_right (and_true_left hok)
  have hp' := all_of_mem h hp
  ⟨of_decide_eq_true (and_true_left hp'), of_decide_eq_true (and_true_right hp')⟩

/-- The position of a number below a bound in the list of the numbers below the bound. -/
private def elemIndices {i : Nat} : (n : Nat) → i < n → Elem i (Layout.indices n)
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h =>
    match decideEq i n with
    | .yes e => Identity.transport (fun z : Nat => Elem i (z :: Layout.indices n)) e Elem.here
    | .no differ =>
      .there (elemIndices n
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun e => (differ (Identity.ofEq e)).elim))

/-! ### The arguments of an evaluation -/

/-- A nullary operation with a result has no arguments, outputs `[word v]`, and writes no
footprint. -/
private def nullaryResult {v : Nat} {outs : List (Tagged EvmVal)} {fp' : Footprint EvmPart} :
    (args : List (Tagged EvmVal)) → nullary v args ≡ some (outs, fp') →
      (args ≡ []) × (outs ≡ [word v]) × (fp' ≡ [])
  | [], e =>
    have same : pureResult v ≡ (outs, fp') := Identity.someInject e
    ⟨.refl, (Identity.cong Prod.fst same).symm, (Identity.cong Prod.snd same).symm⟩
  | _ :: _, e => (Identity.noneNotSome e).elim

/-- A unary operation with a result has one argument `x`, outputs `[word (f (wordOf x))]`, and
writes no footprint. -/
private def unaryResult {f : Nat → Nat} {outs : List (Tagged EvmVal)} {fp' : Footprint EvmPart} :
    (args : List (Tagged EvmVal)) → unary f args ≡ some (outs, fp') →
      (x : Tagged EvmVal) × (args ≡ [x]) × (outs ≡ [word (f (wordOf x))]) × (fp' ≡ [])
  | [], e => (Identity.noneNotSome e).elim
  | [x], e =>
    have same : pureResult (f (wordOf x)) ≡ (outs, fp') := Identity.someInject e
    ⟨x, .refl, (Identity.cong Prod.fst same).symm, (Identity.cong Prod.snd same).symm⟩
  | _ :: _ :: _, e => (Identity.noneNotSome e).elim

/-- A family on the lists of arguments with no value at a list of one or more arguments: a
list with a value is the empty list. -/
private def noArgument {M : List (Tagged EvmVal) → Type} :
    (args : List (Tagged EvmVal)) → M args →
      ((x : Tagged EvmVal) → (xs : List (Tagged EvmVal)) → M (x :: xs) → Empty) →
        (args ≡ []) × M []
  | [], m, _ => ⟨.refl, m⟩
  | x :: xs, m, more => (more x xs m).elim

/-- A family on the lists of arguments with no value at the empty list and at a list of two or
more arguments: a list with a value is a list of one argument. -/
private def oneArgument {M : List (Tagged EvmVal) → Type} :
    (args : List (Tagged EvmVal)) → M args → (M [] → Empty) →
      ((x y : Tagged EvmVal) → (zs : List (Tagged EvmVal)) → M (x :: y :: zs) → Empty) →
        (x : Tagged EvmVal) × (args ≡ [x]) × M [x]
  | [], m, empty, _ => (empty m).elim
  | [x], m, _, _ => ⟨x, .refl, m⟩
  | x :: y :: zs, m, _, more => (more x y zs m).elim

/-- A family on the lists of arguments with no value at the empty list, at a list of one
argument, and at a list of three or more arguments: a list with a value is a list of two
arguments. -/
private def twoArguments {M : List (Tagged EvmVal) → Type} :
    (args : List (Tagged EvmVal)) → M args → (M [] → Empty) →
      ((x : Tagged EvmVal) → M [x] → Empty) →
      ((x y z : Tagged EvmVal) → (zs : List (Tagged EvmVal)) → M (x :: y :: z :: zs) → Empty) →
        (x : Tagged EvmVal) × (y : Tagged EvmVal) × (args ≡ [x, y]) × M [x, y]
  | [], m, empty, _, _ => (empty m).elim
  | [x], m, _, one, _ => (one x m).elim
  | [x, y], m, _, _, _ => ⟨x, y, .refl, m⟩
  | x :: y :: z :: zs, m, _, _, more => (more x y z zs m).elim

/-! ### The soundness of the code of the operations of the EVM signature -/

section EvmOperations

variable {cd : CallData} {L : Layout} {F : Heap Nat Nat → Type}

section Paths

variable {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}
  {addr : EvmLabel → Nat} {before : List (Point evmTarget EvmLabel)} {mh sh : Heap Nat Nat}
  {rest : List Nat}

/-- The memory heap, storage heap, equivalence, layout with the frame, and path of the code of
an operation at arguments, outputs, and a state, from the ones at identical arguments, outputs,
and state. -/
private def resultAt {args₀ args outs₀ outs : List (Tagged EvmVal)} {s₀ s' : State EvmPart}
    {n : Nat} (hargs : args₀ ≡ args) (houts : outs₀ ≡ outs) (hs : s₀ ≡ s')
    (through : (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' ×
      L.Framed F s₀ sh' ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (args₀.map wordOf ++ rest, (mh, sh)))
        (Chain.start b (before.length + n) (outs₀.map wordOf ++ rest, (mh', sh')))) :
    (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' ×
      L.Framed F s' sh' ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (args.map wordOf ++ rest, (mh, sh)))
        (Chain.start b (before.length + n) (outs.map wordOf ++ rest, (mh', sh'))) :=
  ⟨through.1, through.2.1, through.2.2.1,
    Identity.transport (fun t : State EvmPart => L.Framed F t through.2.1) hs through.2.2.2.1,
    Identity.transport
      (fun a : List (Tagged EvmVal) =>
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (a.map wordOf ++ rest, (mh, sh)))
          (Chain.start b (before.length + n)
            (outs.map wordOf ++ rest, (through.1, through.2.1))))
      hargs
      (Identity.transport
        (fun r : List (Tagged EvmVal) =>
          Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (args₀.map wordOf ++ rest, (mh, sh)))
            (Chain.start b (before.length + n)
              (r.map wordOf ++ rest, (through.1, through.2.1))))
        houts through.2.2.2.2)⟩

/-- A `boundTest` with an index `i < len` passes through all 8 code points of `boundTest`
leaving `i :: rest` on the stack, preserving the memory heap up to equivalence and the framed
layout. -/
def boundTest_goes_lt {len : Nat} (hlen : len < wordMod) {ℓ : EvmLabel}
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {f : List (Point evmTarget EvmLabel)}
    (hP : PointsAt b.listing before (boundTest len ℓ ++ f)) {i : Nat}
    {s : State EvmPart} (hrel : L.Framed F s sh) (hd : rest.length + 3 ≤ 1024) (hi : i < len) :
    (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' × L.Framed F s sh' ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (i :: rest, (mh, sh)))
        (Chain.start b (before.length + 8) (i :: rest, (mh', sh'))) :=
  let c₁ : List Opcode := [.dup ⟨0, by decide⟩, pushWord len, .gt]
  let c₂ : List Opcode := [.push0, .push0, .revert]
  have hP₁ : PointsAt b.listing before
      (plainPoints c₁ ++ (.jump .iftrue ℓ :: (plainPoints c₂ ++ (.label ℓ :: f)))) := hP
  let step₁ := VerifiedOp.goes (F := F) (c := c₁) (mh := mh)
    (VerifiedOp.boundTest L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr len i
      hlen (rest := rest) (s := s) (ψ := []) hd (by decide))
    rfl hP₁ hrel
  let hP₂ := hP₁.right
  let hP₃ := hP₂.tail
  let g₁ : Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (i :: rest, (mh, sh)))
      (Chain.start b (before ++ plainPoints c₁).length
        (1 :: i :: rest, (step₁.1, step₁.2.1))) :=
    Identity.transport
      (fun n => Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (i :: rest, (mh, sh)))
        (Chain.start b n (1 :: i :: rest, (step₁.1, step₁.2.1))))
      (lengthAppend before (plainPoints c₁)).symm
      (Identity.transport
        (fun flag => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (i :: rest, (mh, sh)))
          (Chain.start b (before.length + 3) (flag :: i :: rest, (step₁.1, step₁.2.1))))
        (iteTrue _ hi)
        step₁.2.2.2.2)
  let g₂ : Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b (before ++ plainPoints c₁).length (1 :: i :: rest, (step₁.1, step₁.2.1)))
      (Chain.start b
        ((((before ++ plainPoints c₁) ++ [Point.jump EvmJump.iftrue ℓ]) ++ plainPoints c₂).length + 1)
        (i :: rest, (step₁.1, step₁.2.1))) :=
    hP₂.goes_iftrue_taken closed hn hP₃.right.head (fun h => nomatch h) hd
  let hlen₈ :
      (((before ++ plainPoints c₁) ++ [Point.jump EvmJump.iftrue ℓ]) ++ plainPoints c₂).length + 1 ≡
        before.length + 8 :=
    (Identity.cong (· + 1)
      ((lengthAppend ((before ++ plainPoints c₁) ++ [Point.jump EvmJump.iftrue ℓ])
          (plainPoints c₂)).trans
        (Identity.cong (· + 3)
          ((lengthAppendSingle (Point.jump EvmJump.iftrue ℓ) (before ++ plainPoints c₁)).trans
            (Identity.cong (· + 1) (lengthAppend before (plainPoints c₁)))))))
  ⟨step₁.1, step₁.2.1, step₁.2.2.1, step₁.2.2.2.1,
    g₁.trans
      (Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b (before ++ plainPoints c₁).length
            (1 :: i :: rest, (step₁.1, step₁.2.1)))
          (Chain.start b n (i :: rest, (step₁.1, step₁.2.1))))
        hlen₈ g₂)⟩

/-- A `boundTest` with an out-of-bounds index `len ≤ i` goes to a revert. -/
def boundTest_goes_ge {len : Nat} (hlen : len < wordMod) {ℓ : EvmLabel}
    {f : List (Point evmTarget EvmLabel)}
    (hP : PointsAt b.listing before (boundTest len ℓ ++ f)) {i : Nat}
    {s : State EvmPart} (hrel : L.Framed F s sh) (hd : rest.length + 3 ≤ 1024) (hi : len ≤ i) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (i :: rest, (mh, sh)))
      (.inl (.inl (.inl Halt.stop))) :=
  let c₁ : List Opcode := [.dup ⟨0, by decide⟩, pushWord len, .gt]
  let c₂ : List Opcode := [.push0, .push0, .revert]
  have hP₁ : PointsAt b.listing before
      (plainPoints c₁ ++ (.jump .iftrue ℓ :: (plainPoints c₂ ++ (.label ℓ :: f)))) := hP
  let step₁ := VerifiedOp.goes (F := F) (c := c₁) (mh := mh)
    (VerifiedOp.boundTest L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr len i
      hlen (rest := rest) (s := s) (ψ := []) hd (by decide))
    rfl hP₁ hrel
  let hP₂ := hP₁.right
  let hP₃ := hP₂.tail
  let g₁ : Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (i :: rest, (mh, sh)))
      (Chain.start b (before ++ plainPoints c₁).length (0 :: i :: rest, (step₁.1, step₁.2.1))) :=
    Identity.transport
      (fun n => Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (i :: rest, (mh, sh)))
        (Chain.start b n (0 :: i :: rest, (step₁.1, step₁.2.1))))
      (lengthAppend before (plainPoints c₁)).symm
      (Identity.transport
        (fun flag => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (i :: rest, (mh, sh)))
          (Chain.start b (before.length + 3) (flag :: i :: rest, (step₁.1, step₁.2.1))))
        (iteFalse _ (Nat.not_lt_of_ge hi))
        step₁.2.2.2.2)
  let g₂ : Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b (before ++ plainPoints c₁).length (0 :: i :: rest, (step₁.1, step₁.2.1)))
      (Chain.start b ((before ++ plainPoints c₁) ++ [Point.jump EvmJump.iftrue ℓ]).length
        (i :: rest, (step₁.1, step₁.2.1))) :=
    Identity.transport
      (fun n => Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before ++ plainPoints c₁).length (0 :: i :: rest, (step₁.1, step₁.2.1)))
        (Chain.start b n (i :: rest, (step₁.1, step₁.2.1))))
      (lengthAppendSingle (Point.jump EvmJump.iftrue ℓ) (before ++ plainPoints c₁)).symm
      (hP₂.goes_iftrue_skipped hd)
  let g₃ : Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b ((before ++ plainPoints c₁) ++ [Point.jump EvmJump.iftrue ℓ]).length
        (i :: rest, (step₁.1, step₁.2.1)))
      (.inl (.inl (.inl Halt.stop))) :=
    VerifiedOp.stops (F := F) (c := c₂) (mh := step₁.1)
      (VerifiedOp.fail L cd VerifiedOp.Reverts (fun _ => VerifiedOp.Assn.never) addr
        Identity.refl (rest := i :: rest) (s := s) (ψ := []) [] hd (by decide))
      rfl hP₃ step₁.2.2.2.1
  (g₁.trans g₂).trans g₃

end Paths

/-- The code of a constant is sound: a `PUSH` of its word. -/
def sound_const (n : Nat) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd (.const n) where
  ok := @fun _ _ _ b addr before _ _ args outs s _ mh _ rest _ _ hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let result := nullaryResult args
      (found.2.1 : nullary (wrap256 n) args ≡ some (outs, found.1))
    have hP' : PointsAt b.listing before (plainPoints [pushWord (wrap256 n)] ++ []) := hP
    have hd : 0 + 1 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.const n) + rest.length ≤ 1024)
        result.1 hdepth
    let through := VerifiedOp.goes (F := F) (c := [pushWord (wrap256 n)]) (mh := mh)
      (VerifiedOp.const L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        (wrap256 n) (wrap256_lt n) (s := s) (ψ := []) (add_le_of_le (Nat.le_refl 1) hd)
        (by decide))
      rfl hP' hrel
    resultAt (args₀ := []) (outs₀ := [word (wrap256 n)]) result.1.symm result.2.1.symm
      (found.2.2.trans (Identity.cong (applyFootprint s) result.2.2)).symm through
  stop := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout _ _ =>
    nomatch ((OpSem.stepOutcome_stop hout).toEq : false = true)

/-- The code of `callvalue` is sound: `CALLVALUE` in a call with the same value. -/
def sound_callvalue :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd .callvalue where
  ok := @fun _ _ _ b addr before _ _ args outs s _ mh _ rest _ _ hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let result := nullaryResult args
      (found.2.1 : nullary (wrap256 cd.callvalue) args ≡ some (outs, found.1))
    have hP' : PointsAt b.listing before (plainPoints [Opcode.callvalue] ++ []) := hP
    have hd : 0 + 1 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra EvmOp.callvalue + rest.length ≤ 1024)
        result.1 hdepth
    let through := VerifiedOp.goes (F := F) (c := [Opcode.callvalue]) (mh := mh)
      (VerifiedOp.callvalue L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        (s := s) (ψ := []) (add_le_of_le (Nat.le_refl 1) hd) (by decide))
      rfl hP' hrel
    resultAt (args₀ := []) (outs₀ := [word (wrap256 cd.callvalue)]) result.1.symm
      result.2.1.symm (found.2.2.trans (Identity.cong (applyFootprint s) result.2.2)).symm
      through
  stop := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout _ _ =>
    nomatch ((OpSem.stepOutcome_stop hout).toEq : false = true)

/-- The code of `isZero` is sound: `ISZERO`. -/
def sound_isZero :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd .isZero where
  ok := @fun _ _ _ b addr before _ _ args outs s _ mh _ rest _ _ hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let result := unaryResult args
      (found.2.1 : unary (fun a => if a = 0 then 1 else 0) args ≡ some (outs, found.1))
    let x := result.1
    have hP' : PointsAt b.listing before (plainPoints [Opcode.iszero] ++ []) := hP
    have hd : 1 + 0 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra EvmOp.isZero + rest.length ≤ 1024)
        result.2.1 hdepth
    let through := VerifiedOp.goes (F := F) (c := [Opcode.iszero]) (mh := mh)
      (VerifiedOp.isZero L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        (a := wordOf x) (s := s) (ψ := []) (add_le_of_le (Nat.le_refl 1) hd))
      rfl hP' hrel
    resultAt (args₀ := [x]) (outs₀ := [word (if wordOf x = 0 then 1 else 0)])
      result.2.1.symm result.2.2.1.symm
      (found.2.2.trans (Identity.cong (applyFootprint s) result.2.2.2)).symm through
  stop := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout _ _ =>
    nomatch ((OpSem.stepOutcome_stop hout).toEq : false = true)

/-- The code of the read of a slot of a checked layout is sound. -/
def sound_sload (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd (.sload k) where
  ok := @fun _ _ _ b addr before _ _ args outs s _ mh sh rest _ _ hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let arg0 := noArgument
      (M := fun a =>
        (evmOpSem cd.callvalue).eval (.sload k) a (readFootprint s (evmSig.effects (.sload k))) ≡
          some (outs, found.1))
      args found.2.1 (fun _ _ e => Identity.noneNotSome e)
    let same : ([word (s (.slot k))], [⟨EvmEff.slot k, s (.slot k)⟩]) ≡ (outs, found.1) :=
      Identity.someInject arg0.2
    have hP' : PointsAt b.listing before (plainPoints [pushWord k, .sload] ++ []) := hP
    have hd : 0 + 1 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.sload k) + rest.length ≤ 1024)
        arg0.1 hdepth
    let idx : Elem k L.slots := elemOfMem L.slots hk
    let through := VerifiedOp.goes (F := F) (c := [pushWord k, .sload]) (mh := mh)
      (VerifiedOp.load L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        (Layout.Access.slot k idx) (Layout.slot_lt_wordMod hok hk) (s := s) (ψ := [])
        (add_le_of_le (Nat.le_refl 1) hd) (by decide))
      rfl hP' hrel
    let through' : (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' ×
        L.Framed F (s.set (.slot k) (s (.slot k))) sh' ×
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (rest, (mh, sh)))
          (Chain.start b (before.length + 2) (s (.slot k) :: rest, (mh', sh'))) :=
      ⟨through.1, through.2.1, through.2.2.1, through.2.2.2.1.set_self (.slot k),
        through.2.2.2.2⟩
    resultAt (args₀ := []) (outs₀ := [word (s (.slot k))]) (s₀ := s.set (.slot k) (s (.slot k)))
      arg0.1.symm (Identity.cong Prod.fst same)
      (found.2.2.trans (Identity.cong (applyFootprint s) (Identity.cong Prod.snd same).symm)).symm
      through'
  stop := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout _ _ =>
    nomatch ((OpSem.stepOutcome_stop hout).toEq : false = true)

/-- The code of the write of a slot of a checked layout is sound. -/
def sound_sstore (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd (.sstore k) where
  ok := @fun _ _ _ b addr before _ _ args outs s _ mh _ rest _ _ hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let arg1 := oneArgument
      (M := fun a =>
        ((args1 a).bind fun v =>
          some (([], [⟨EvmEff.slot k, v⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) ≡
          some (outs, found.1))
      args found.2.1 (fun e => Identity.noneNotSome e) (fun _ _ _ e => Identity.noneNotSome e)
    let x := arg1.1
    let same : (([], [⟨EvmEff.slot k, wordOf x⟩]) : List (Tagged EvmVal) × Footprint EvmPart) ≡
        (outs, found.1) :=
      Identity.someInject arg1.2.2
    have hP' : PointsAt b.listing before (plainPoints [pushWord k, .sstore] ++ []) := hP
    have hd : 1 + 1 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.sstore k) + rest.length ≤ 1024)
        arg1.2.1 hdepth
    let idx : Elem k L.slots := elemOfMem L.slots hk
    let through := VerifiedOp.goes (F := F) (c := [pushWord k, .sstore]) (mh := mh)
      (VerifiedOp.store L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        (Layout.Access.slot k idx) (wordOf x) (Layout.slot_lt_wordMod hok hk) (s := s) (ψ := [])
        (add_le_of_le (Nat.le_refl 2) hd) (by decide))
      rfl hP' hrel
    resultAt (args₀ := [x]) (outs₀ := []) (s₀ := s.set (.slot k) (wordOf x))
      arg1.2.1.symm (Identity.cong Prod.fst same)
      (found.2.2.trans (Identity.cong (applyFootprint s) (Identity.cong Prod.snd same).symm)).symm
      through
  stop := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout _ _ =>
    nomatch ((OpSem.stepOutcome_stop hout).toEq : false = true)

/-- The code of the read of an array of a checked layout is sound: the bytecode goes to a
revert at an index that is not below the length. -/
def sound_aload (hok : L.ok = true) {base len : Nat} (hp : (base, len) ∈ L.arrays) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd (.aload base len) where
  ok := @fun _ _ _ b addr before ψ key args outs s _ mh sh rest closed hn hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let arg1 := oneArgument
      (M := fun a =>
        ((args1 a).bind fun i =>
          if i < len then
            some (([word (s (.array base len) i)],
              [⟨EvmEff.array base len, s (.array base len)⟩, ⟨EvmEff.exit, ()⟩]) :
              List (Tagged EvmVal) × Footprint EvmPart)
          else none) ≡ some (outs, found.1))
      args found.2.1 (fun e => Identity.noneNotSome e) (fun _ _ _ e => Identity.noneNotSome e)
    let x := arg1.1
    let branch := thenOfSome _ arg1.2.2
    let hi : wordOf x < len := branch.1
    let same : ([word (s (.array base len) (wordOf x))],
        [⟨EvmEff.array base len, s (.array base len)⟩, ⟨EvmEff.exit, ()⟩]) ≡ (outs, found.1) :=
      Identity.someInject branch.2
    have hbounds := Layout.array_le_wordMod hok hp
    have hd : 1 + 2 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.aload base len) + rest.length ≤ 1024)
        arg1.2.1 hdepth
    have hd3 : rest.length + 3 ≤ 1024 := add_le_of_le (Nat.le_refl 3) hd
    have hP' : PointsAt b.listing before
        (boundTest len (key 0, .word :: ψ) ++
          plainPoints [pushWord base, .add, .sload]) := hP
    let step₁ := boundTest_goes_lt (F := F) (mh := mh) hbounds.2 closed hn hP' hrel hd3 hi
    let arrElem : Elem (base, len) L.arrays := elemOfMem L.arrays hp
    let idxElem : Elem (wordOf x) (Layout.indices len) := elemIndices len hi
    have hP₂ : PointsAt b.listing (before ++ boundTest len (key 0, .word :: ψ))
        (plainPoints [pushWord base, .add, .sload] ++ []) := hP'.right
    let step₂ := VerifiedOp.goes (F := F) (c := [pushWord base, .add, .sload]) (mh := step₁.1)
      (VerifiedOp.loadIndex L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        base len (wordOf x) arrElem idxElem hbounds.1 hi (rest := rest) (s := s) (ψ := [])
        (Nat.le_of_succ_le hd3) (by decide))
      rfl hP₂ step₁.2.2.2.1
    let g₂ : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before.length + 8) (wordOf x :: rest, (step₁.1, step₁.2.1)))
        (Chain.start b (before.length + 11)
          (s (.array base len) (wordOf x) :: rest, (step₂.1, step₂.2.1))) :=
      Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b n (wordOf x :: rest, (step₁.1, step₁.2.1)))
          (Chain.start b (n + 3)
            (s (.array base len) (wordOf x) :: rest, (step₂.1, step₂.2.1))))
        (lengthAppend before (boundTest len (key 0, .word :: ψ)))
        step₂.2.2.2.2
    let through : (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' ×
        L.Framed F ((s.set (.array base len) (s (.array base len))).set .exit ()) sh' ×
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length ([x].map wordOf ++ rest, (mh, sh)))
          (Chain.start b (before.length + 11)
            ([word (s (.array base len) (wordOf x))].map wordOf ++ rest, (mh', sh'))) :=
      ⟨step₂.1, step₂.2.1, PRSA.eqvTrans step₁.2.2.1 step₂.2.2.1,
        (step₂.2.2.2.1.set_self (.array base len)).set_exit, step₁.2.2.2.2.trans g₂⟩
    resultAt (args₀ := [x]) (outs₀ := [word (s (.array base len) (wordOf x))])
      (s₀ := (s.set (.array base len) (s (.array base len))).set .exit ())
      arg1.2.1.symm (Identity.cong Prod.fst same)
      (found.2.2.trans (Identity.cong (applyFootprint s) (Identity.cong Prod.snd same).symm)).symm
      through
  stop := @fun _ _ _ b addr before ψ key args s mh sh rest _ _ hP hout hrel hdepth =>
    let hs := OpSem.stepOutcome_stop hout
    let arg1 := oneArgument
      (M := fun a =>
        (evmOpSem cd.callvalue).stopsOn (.aload base len) a
          (readFootprint s (evmSig.effects (.aload base len))) ≡ true)
      args hs (fun e => falseNotTrue e) (fun _ _ _ e => falseNotTrue e)
    let x := arg1.1
    have hi : len ≤ wordOf x := of_decide_eq_true arg1.2.2.toEq
    have hbounds := Layout.array_le_wordMod hok hp
    have hd : 1 + 2 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.aload base len) + rest.length ≤ 1024)
        arg1.2.1 hdepth
    have hP' : PointsAt b.listing before
        (boundTest len (key 0, .word :: ψ) ++
          plainPoints [pushWord base, .add, .sload]) := hP
    Identity.transport
      (fun a : List (Tagged EvmVal) =>
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (a.map wordOf ++ rest, (mh, sh)))
          (.inl (.inl (.inl Halt.stop))))
      arg1.2.1.symm
      (boundTest_goes_ge (F := F) (mh := mh) hbounds.2 hP' hrel (add_le_of_le (Nat.le_refl 3) hd) hi)

/-- The code of the write of an array of a checked layout is sound: the bytecode goes to a
revert at an index that is not below the length. -/
def sound_astore (hok : L.ok = true) {base len : Nat} (hp : (base, len) ∈ L.arrays) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd (.astore base len) where
  ok := @fun _ _ _ b addr before ψ key args outs s _ mh sh rest closed hn hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let arg2 := twoArguments
      (M := fun a =>
        ((args2 a).bind fun p =>
          if p.1 < len then
            some (([], [⟨EvmEff.array base len, setIndex (s (.array base len)) p.1 p.2⟩,
              ⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)
          else none) ≡ some (outs, found.1))
      args found.2.1 (fun e => Identity.noneNotSome e) (fun _ e => Identity.noneNotSome e)
      (fun _ _ _ _ e => Identity.noneNotSome e)
    let x := arg2.1
    let y := arg2.2.1
    let branch := thenOfSome _ arg2.2.2.2
    let hi : wordOf x < len := branch.1
    let same : (([], [⟨EvmEff.array base len,
          setIndex (s (.array base len)) (wordOf x) (wordOf y)⟩,
        ⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart) ≡ (outs, found.1) :=
      Identity.someInject branch.2
    have hbounds := Layout.array_le_wordMod hok hp
    have hd : 2 + 2 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.astore base len) + rest.length ≤ 1024)
        arg2.2.2.1 hdepth
    have hd4 : rest.length + 4 ≤ 1024 := add_le_of_le (Nat.le_refl 4) hd
    have hdRest : (wordOf y :: rest).length + 3 ≤ 1024 := hd4
    have hP' : PointsAt b.listing before
        (boundTest len (key 0, .word :: .word :: ψ) ++
          plainPoints [pushWord base, .add, .sstore]) := hP
    let step₁ := boundTest_goes_lt (F := F) (mh := mh) (rest := wordOf y :: rest) hbounds.2
      closed hn hP' hrel hdRest hi
    let arrElem : Elem (base, len) L.arrays := elemOfMem L.arrays hp
    let idxElem : Elem (wordOf x) (Layout.indices len) := elemIndices len hi
    have hP₂ : PointsAt b.listing (before ++ boundTest len (key 0, .word :: .word :: ψ))
        (plainPoints [pushWord base, .add, .sstore] ++ []) := hP'.right
    let step₂ := VerifiedOp.goes (F := F) (c := [pushWord base, .add, .sstore]) (mh := step₁.1)
      (VerifiedOp.storeIndex L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
        base len (wordOf x) (wordOf y) arrElem idxElem hbounds.1 hi (rest := rest) (s := s)
        (ψ := []) (Nat.le_of_succ_le hd4) (by decide))
      rfl hP₂ step₁.2.2.2.1
    let g₂ : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before.length + 8)
          (wordOf x :: wordOf y :: rest, (step₁.1, step₁.2.1)))
        (Chain.start b (before.length + 11) (rest, (step₂.1, step₂.2.1))) :=
      Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b n (wordOf x :: wordOf y :: rest, (step₁.1, step₁.2.1)))
          (Chain.start b (n + 3) (rest, (step₂.1, step₂.2.1))))
        (lengthAppend before (boundTest len (key 0, .word :: .word :: ψ)))
        step₂.2.2.2.2
    let through : (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' ×
        L.Framed F ((s.set (.array base len)
          (setIndex (s (.array base len)) (wordOf x) (wordOf y))).set .exit ()) sh' ×
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length ([x, y].map wordOf ++ rest, (mh, sh)))
          (Chain.start b (before.length + 11) ([].map wordOf ++ rest, (mh', sh'))) :=
      ⟨step₂.1, step₂.2.1, PRSA.eqvTrans step₁.2.2.1 step₂.2.2.1, step₂.2.2.2.1.set_exit,
        step₁.2.2.2.2.trans g₂⟩
    resultAt (args₀ := [x, y]) (outs₀ := [])
      (s₀ := (s.set (.array base len)
        (setIndex (s (.array base len)) (wordOf x) (wordOf y))).set .exit ())
      arg2.2.2.1.symm (Identity.cong Prod.fst same)
      (found.2.2.trans (Identity.cong (applyFootprint s) (Identity.cong Prod.snd same).symm)).symm
      through
  stop := @fun _ _ _ b addr before ψ key args s mh sh rest _ _ hP hout hrel hdepth =>
    let hs := OpSem.stepOutcome_stop hout
    let arg2 := twoArguments
      (M := fun a =>
        (evmOpSem cd.callvalue).stopsOn (.astore base len) a
          (readFootprint s (evmSig.effects (.astore base len))) ≡ true)
      args hs (fun e => falseNotTrue e) (fun _ e => falseNotTrue e)
      (fun _ _ _ _ e => falseNotTrue e)
    let x := arg2.1
    let y := arg2.2.1
    have hi : len ≤ wordOf x := of_decide_eq_true arg2.2.2.2.toEq
    have hbounds := Layout.array_le_wordMod hok hp
    have hd : 2 + 2 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra (EvmOp.astore base len) + rest.length ≤ 1024)
        arg2.2.2.1 hdepth
    have hd4 : rest.length + 4 ≤ 1024 := add_le_of_le (Nat.le_refl 4) hd
    have hdRest : (wordOf y :: rest).length + 3 ≤ 1024 := hd4
    have hP' : PointsAt b.listing before
        (boundTest len (key 0, .word :: .word :: ψ) ++
          plainPoints [pushWord base, .add, .sstore]) := hP
    Identity.transport
      (fun a : List (Tagged EvmVal) =>
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (a.map wordOf ++ rest, (mh, sh)))
          (.inl (.inl (.inl Halt.stop))))
      arg2.2.2.1.symm
      (boundTest_goes_ge (F := F) (mh := mh) (rest := wordOf y :: rest) hbounds.2 hP' hrel hdRest hi)

/-- The code of `assertNonZero` is sound: a jump over a revert. -/
def sound_assertNonZero :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd .assertNonZero where
  ok := @fun _ _ _ b addr before ψ key args outs s _ mh sh rest closed hn hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let arg1 := oneArgument
      (M := fun a =>
        ((args1 a).bind fun c =>
          if c = 0 then none
          else some (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) ≡
          some (outs, found.1))
      args found.2.1 (fun e => Identity.noneNotSome e) (fun _ _ _ e => Identity.noneNotSome e)
    let x := arg1.1
    let branch := elseOfSome _ arg1.2.2
    let hnz : wordOf x ≠ 0 := branch.1
    let same : (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart) ≡
        (outs, found.1) :=
      Identity.someInject branch.2
    let cFail : List Opcode := [.push0, .push0, .revert]
    have hd : 1 + 1 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra EvmOp.assertNonZero + rest.length ≤ 1024)
        arg1.2.1 hdepth
    have hd2 : rest.length + 2 ≤ 1024 := add_le_of_le (Nat.le_refl 2) hd
    have hP' : PointsAt b.listing before
        (.jump .iftrue (key 0, ψ) :: (plainPoints cFail ++ [.label (key 0, ψ)])) := hP
    let hgo := hP'.goes_iftrue_taken (addr := addr) (cd := cd) (st := rest) (r := (mh, sh))
      closed hn hP'.tail.right.head hnz hd2
    let hlen₅ :
        ((before ++ [Point.jump EvmJump.iftrue (key 0, ψ)]) ++ plainPoints cFail).length + 1 ≡
          before.length + 5 :=
      Identity.cong (· + 1)
        ((lengthAppend (before ++ [Point.jump EvmJump.iftrue (key 0, ψ)]) (plainPoints cFail)).trans
          (Identity.cong (· + 3)
            (lengthAppendSingle (Point.jump EvmJump.iftrue (key 0, ψ)) before)))
    let through : (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' ×
        L.Framed F (s.set .exit ()) sh' ×
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length ([x].map wordOf ++ rest, (mh, sh)))
          (Chain.start b (before.length + 5) ([].map wordOf ++ rest, (mh', sh'))) :=
      ⟨mh, sh, PRSA.eqvRefl mh, hrel.set_exit,
        Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (wordOf x :: rest, (mh, sh)))
            (Chain.start b n (rest, (mh, sh))))
          hlen₅ hgo⟩
    resultAt (args₀ := [x]) (outs₀ := []) (s₀ := s.set .exit ())
      arg1.2.1.symm (Identity.cong Prod.fst same)
      (found.2.2.trans (Identity.cong (applyFootprint s) (Identity.cong Prod.snd same).symm)).symm
      through
  stop := @fun _ _ _ b addr before ψ key args s mh sh rest _ _ hP hout hrel hdepth =>
    let hs := OpSem.stepOutcome_stop hout
    let arg1 := oneArgument
      (M := fun a =>
        (match args1 a with
          | some c => decide (c = 0)
          | none => false) ≡ true)
      args hs (fun e => falseNotTrue e) (fun _ _ _ e => falseNotTrue e)
    let x := arg1.1
    have hx : wordOf x = 0 := of_decide_eq_true arg1.2.2.toEq
    let cFail : List Opcode := [.push0, .push0, .revert]
    have hd : 1 + 1 + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          a.length + evmOpCode.extra EvmOp.assertNonZero + rest.length ≤ 1024)
        arg1.2.1 hdepth
    have hd2 : rest.length + 2 ≤ 1024 := add_le_of_le (Nat.le_refl 2) hd
    have hP' : PointsAt b.listing before
        (.jump .iftrue (key 0, ψ) :: (plainPoints cFail ++ [.label (key 0, ψ)])) := hP
    let g₁ : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (wordOf x :: rest, (mh, sh)))
        (Chain.start b (before ++ [Point.jump EvmJump.iftrue (key 0, ψ)]).length
          (rest, (mh, sh))) :=
      Identity.transport
        (fun w => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (w :: rest, (mh, sh)))
          (Chain.start b (before ++ [Point.jump EvmJump.iftrue (key 0, ψ)]).length
            (rest, (mh, sh))))
        (identityOfNatEq (wordOf x) 0 hx).symm
        (Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (0 :: rest, (mh, sh)))
            (Chain.start b n (rest, (mh, sh))))
          (lengthAppendSingle (Point.jump EvmJump.iftrue (key 0, ψ)) before).symm
          (hP'.goes_iftrue_skipped hd2))
    let g₂ : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before ++ [Point.jump EvmJump.iftrue (key 0, ψ)]).length
          (rest, (mh, sh)))
        (.inl (.inl (.inl Halt.stop))) :=
      VerifiedOp.stops (F := F) (c := cFail) (mh := mh)
        (VerifiedOp.fail L cd VerifiedOp.Reverts (fun _ => VerifiedOp.Assn.never) addr
          Identity.refl (rest := rest) (s := s) (ψ := []) [] hd2 (by decide))
        rfl hP'.tail hrel
    Identity.transport
      (fun a : List (Tagged EvmVal) =>
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (a.map wordOf ++ rest, (mh, sh)))
          (.inl (.inl (.inl Halt.stop))))
      arg1.2.1.symm
      (g₁.trans g₂)

/-- The code of each operation of `evmSig` that a checked layout covers is sound, for the
layout with any frame `F`. -/
def evmOpCode_sound (hok : L.ok = true) (cd : CallData) :
    {o : EvmOp} → L.covers o = true →
      evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd o
  | .const n, _ => sound_const n
  | .add, _ => sound_binary (o := .add) (op := .add) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .sub, _ => sound_binary (o := .sub) (op := .sub) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .mul, _ => sound_binary (o := .mul) (op := .mul) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .div, _ => sound_binary (o := .div) (op := .div) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .mod, _ => sound_binary (o := .mod) (op := .mod) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .eq, _ => sound_binary (o := .eq) (op := .eq) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .lt, _ => sound_binary (o := .lt) (op := .lt) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .gt, _ => sound_binary (o := .gt) (op := .gt) rfl rfl .refl rfl .refl (fun _ _ _ => .refl) rfl
  | .isZero, _ => sound_isZero
  | .callvalue, _ => sound_callvalue
  | .sload _, hcov => sound_sload hok (mem_of_contains_by eq_of_beq_nat hcov)
  | .sstore _, hcov => sound_sstore hok (mem_of_contains_by eq_of_beq_nat hcov)
  | .aload _ _, hcov => sound_aload hok (mem_of_contains_by eq_of_beq_nat_prod hcov)
  | .astore _ _, hcov => sound_astore hok (mem_of_contains_by eq_of_beq_nat_prod hcov)
  | .assertNonZero, _ => sound_assertNonZero

/-- The code of the operation of each box of a diagram that a checked layout covers is sound,
for the layout with any frame `F`. -/
def evmOpCode_sound_boxes (hok : L.ok = true) {w : WiringDiagram evmSig}
    (hcov : L.coversDiagram w = true) (cd : CallData) (bspec : BoxSpec evmSig)
    (hmem : bspec ∈ w.boxes) (o : evmSig.Op) (hkind : bspec.kind = .op o) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd o :=
  evmOpCode_sound hok cd (by
    have h := all_of_mem hcov hmem
    unfold Layout.coversKind at h
    rw [hkind] at h
    exact h)

end EvmOperations

/-! ### The EVM lowering contract instance -/

/-- A word is true when it is not `0`. -/
theorem evmAsBool_wordOf :
    ∀ (v : Tagged EvmVal) (b : Bool), evmAsBool v = some b → (wordOf v ≠ 0 ↔ b = true)
  | ⟨.word, 0⟩, false, _ => ⟨fun h => absurd rfl h, fun h => nomatch h⟩
  | ⟨.word, 0⟩, true, h => nomatch h
  | ⟨.word, _ + 1⟩, false, h => nomatch h
  | ⟨.word, _ + 1⟩, true, _ => ⟨fun _ => rfl, fun _ h => nomatch h⟩

namespace EvmLower

/-- Axiom-free proof that `evmOpSem cv` preserves signature output arity. -/
theorem evmOpSem_outArity (cv : Nat) : (evmOpSem cv).OutArity := by
  intro o args fp outs fp' he
  cases o with
  | const _ =>
    cases args with
    | nil => cases he; rfl
    | cons _ _ => cases he
  | add | sub | mul | div | mod | eq | lt | gt =>
    cases args with
    | nil => cases he
    | cons _ r₁ =>
      cases r₁ with
      | nil => cases he
      | cons _ r₂ =>
        cases r₂ with
        | nil => cases he; rfl
        | cons _ _ => cases he
  | isZero =>
    cases args with
    | nil => cases he
    | cons _ r =>
      cases r with
      | nil => cases he; rfl
      | cons _ _ => cases he
  | callvalue =>
    cases args with
    | nil => cases he; rfl
    | cons _ _ => cases he
  | sload _ =>
    cases args with
    | nil =>
      cases fp with
      | nil => cases he
      | cons p _ =>
        cases p with
        | mk e _ =>
          cases e with
          | slot _ => cases he; rfl
          | array _ _ => cases he
          | exit => cases he
    | cons _ _ => cases he
  | sstore _ =>
    cases args with
    | nil => cases he
    | cons _ r =>
      cases r with
      | nil =>
        cases fp with
        | nil => cases he
        | cons p _ =>
          cases p with
          | mk e _ =>
            cases e with
            | slot _ => cases he; rfl
            | array _ _ => cases he
            | exit => cases he
      | cons _ _ => cases he
  | aload base len =>
    cases args with
    | nil => cases he
    | cons x r =>
      cases r with
      | nil =>
        cases fp with
        | nil => cases he
        | cons p _ =>
          cases p with
          | mk e m =>
            cases e with
            | slot _ => cases he
            | array _ _ =>
              have h' : (if wordOf x < len then
                  some ([word (m (wordOf x))], [⟨.array base len, m⟩, ⟨.exit, ()⟩])
                else none) = some (outs, fp') := he
              cases hd : decide (wordOf x < len) with
              | true => rw [if_pos (of_decide_eq_true hd)] at h'; cases h'; rfl
              | false => rw [if_neg (of_decide_eq_false hd)] at h'; cases h'
            | exit => cases he
      | cons _ _ => cases he
  | astore base len =>
    cases args with
    | nil => cases he
    | cons x r =>
      cases r with
      | nil => cases he
      | cons y r' =>
        cases r' with
        | nil =>
          cases fp with
          | nil => cases he
          | cons p _ =>
            cases p with
            | mk e m =>
              cases e with
              | slot _ => cases he
              | array _ _ =>
                have h' : (if wordOf x < len then
                    some ([], [⟨.array base len, fun j => if j = wordOf x then wordOf y else m j⟩,
                      ⟨.exit, ()⟩])
                  else none) = some (outs, fp') := he
                cases hd : decide (wordOf x < len) with
                | true => rw [if_pos (of_decide_eq_true hd)] at h'; cases h'; rfl
                | false => rw [if_neg (of_decide_eq_false hd)] at h'; cases h'
              | exit => cases he
        | cons _ _ => cases he
  | assertNonZero =>
    cases args with
    | nil => cases he
    | cons x r =>
      cases r with
      | nil =>
        have h' : (if wordOf x = 0 then none else some ([], [⟨.exit, ()⟩])) = some (outs, fp') := he
        cases hd : decide (wordOf x = 0) with
        | true => rw [if_pos (of_decide_eq_true hd)] at h'; cases h'
        | false => rw [if_neg (of_decide_eq_false hd)] at h'; cases h'; rfl
      | cons _ _ => cases he

/-- The EVM lowering as a verified implementation for a layout `L`, storage frame `F`, and memory
frame `MemF`. -/
def evmLowerVerified (L : Layout) (F MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat)
    (addr : EvmLabel → Nat) (cd : CallData) :
    VerifiedImpl
      (WiringDiagram.runSpec (evmOpSem cd.callvalue) evmAsBool wordOf (L.Framed F)
        (LowerCond evmOpCode (evmOpSem cd.callvalue) wordOf (L.Framed F) MemF mh₀ addr cd))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  lowerDiagramVerified evmOpCode MemF mh₀ addr cd evmAsBool_wordOf
    (EvmLower.evmOpSem_outArity cd.callvalue)

/-- Tail sharing followed by EVM lowering, composed via `VerifiedImpl.trans`. -/
def evmShareThenLower (fuel : Nat) (L : Layout) (F MemF : Heap Nat Nat → Type)
    (mh₀ : Heap Nat Nat) (addr : EvmLabel → Nat) (cd : CallData) :
    VerifiedImpl
      (WiringDiagram.runSpec (evmOpSem cd.callvalue) evmAsBool wordOf (L.Framed F)
        (fun a =>
          LowerCond evmOpCode (evmOpSem cd.callvalue) wordOf (L.Framed F) MemF mh₀ addr cd
            (a.mapDiagram (WiringDiagram.share fuel))))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  (WiringDiagram.shareVerified
      (Q := LowerCond evmOpCode (evmOpSem cd.callvalue) wordOf (L.Framed F) MemF mh₀ addr cd)
      fuel).trans
    (evmLowerVerified L F MemF mh₀ addr cd)

end EvmLower

/-! ### The theorems for the EVM signature -/

section EvmTheorems

variable {L : Layout} {w : WiringDiagram evmSig} {l pre post : List (Point evmTarget EvmLabel)}
  {addr : EvmLabel → Nat} {code : List Opcode} {cd : CallData}

/-- Semantic preservation of the lowering of a diagram of `evmSig` at a placed listing, for a
run to the exit. -/
theorem evmLower_runs_placed (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hP : Placed addr code pre l)
    {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} {aw : Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : L.Rel s σ) :
    ∃ mem' aw' σ', L.Rel s' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      outVals.length = w.outerOut.portCount 0 ∧
      (∀ j < outVals.length - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
        memRead mem' j = nthD (outVals.map wordOf)
          (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0) ∧
      Machine.Goes cd code
        ⟨pcAfter addr pre,
          (inVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          mem, aw, σ⟩
        ⟨pcAfter addr (pre ++ l),
          (outVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
          mem', aw', σ'⟩ := by
  obtain ⟨f₀, ⟨hfr⟩⟩ := Layout.holds_of_rel hok hrel
  obtain ⟨h', mem', aw', σ', hT', hfr', houtLen, hspOut, hgo⟩ :=
    lowerDiagram_runs_placed (Rel := L.Framed (fun r => r ≡ f₀))
      (aw := aw) hl hP evmAsBool_wordOf
      (EvmLower.evmOpSem_outArity cd.callvalue)
      (evmOpCode_sound_boxes (F := fun r => r ≡ f₀) hok hcov cd) hin hInit hruns
      (Heap.total_total σ) hfr
  exact ⟨mem', aw', σ', Layout.rel_of_holds hfr' hT',
    Layout.frame_of_holds ⟨hfr⟩ (Heap.total_total σ) hfr' hT', houtLen, hspOut, hgo⟩

/-- Semantic preservation of the lowering of a diagram of `evmSig` at a placed listing, for a
run that stops. -/
theorem evmLower_stops_placed (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hP : Placed addr code pre l)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    {aw : Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd code
      ⟨pcAfter addr pre,
        (inVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
        mem, aw, σ⟩ g none := by
  obtain ⟨f₀, ⟨hfr⟩⟩ := Layout.holds_of_rel hok hrel
  exact lowerDiagram_stops_placed (Rel := L.Framed (fun r => r ≡ f₀))
    (aw := aw) hl hP
    evmAsBool_wordOf (EvmLower.evmOpSem_outArity cd.callvalue)
    (evmOpCode_sound_boxes (F := fun r => r ≡ f₀) hok hcov cd) hin hInit hstops
    (Heap.total_total σ) hfr

/-- Semantic preservation of the lowering of a diagram of `evmSig`, for a run to the exit. -/
theorem evmLower_runs (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} {aw : Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : L.Rel s σ) :
    ∃ mem' aw' σ', L.Rel s' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      outVals.length = w.outerOut.portCount 0 ∧
      (∀ j < outVals.length - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
        memRead mem' j = nthD (outVals.map wordOf)
          (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0) ∧
      Machine.Goes cd (assembleAt addr (pre ++ l ++ post))
        ⟨(assembleAt addr pre).length,
          (inVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          mem, aw, σ⟩
        ⟨(assembleAt addr (pre ++ l)).length,
          (outVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
          mem', aw', σ'⟩ :=
  evmLower_runs_placed hok hcov hl (placed_of_labelsAt post hlabels hsize) hin hInit hruns hrel

/-- Semantic preservation of the lowering of a diagram of `evmSig`, for a run that stops. -/
theorem evmLower_stops (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    {aw : Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd (assembleAt addr (pre ++ l ++ post))
      ⟨(assembleAt addr pre).length,
        (inVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
        mem, aw, σ⟩ g none :=
  evmLower_stops_placed hok hcov hl (placed_of_labelsAt post hlabels hsize) hin hInit hstops hrel

/-- Semantic preservation of the lowering of a diagram of `evmSig` for the program
`assemble l`, for a run to the exit. -/
theorem evmLower_runs_assemble (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} {aw : Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : L.Rel s σ) :
    ∃ mem' aw' σ', L.Rel s' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      outVals.length = w.outerOut.portCount 0 ∧
      (∀ j < outVals.length - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
        memRead mem' j = nthD (outVals.map wordOf)
          (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0) ∧
      Machine.Goes cd (assemble l)
        ⟨0, (inVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          mem, aw, σ⟩
        ⟨(assemble l).length,
          (outVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
          mem', aw', σ'⟩ :=
  evmLower_runs_placed hok hcov hl (placed_assemble hl) hin hInit hruns hrel

/-- Semantic preservation of the lowering of a diagram of `evmSig` for the program
`assemble l`, for a run that stops. -/
theorem evmLower_stops_assemble (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    {aw : Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map wordOf)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd (assemble l)
      ⟨0, (inVals.map wordOf).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
        mem, aw, σ⟩ g none :=
  evmLower_stops_placed hok hcov hl (placed_assemble hl) hin hInit hstops hrel

end EvmTheorems

end Sonatina
