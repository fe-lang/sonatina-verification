import Sonatina.BytecodePositions
import Sonatina.EvmStackRun
import Sonatina.EvmVerifiedOperations
import Sonatina.EvmLayoutHeap
import Sonatina.BytecodeFrame
import Sonatina.EvmLower
import Sonatina.ListNat

/-!
# The steps of the structural semantics of the EVM in a bytecode

A path of steps of a bytecode `b` between two of its outcomes is a value of the type
`Bytecode.Goes`. The paths of this module are at a part of the listing of `b`
(`PointsAt b.listing before frag`), from the position `before.length`:

- `PointsAt.goes_opcode`, `PointsAt.goes_swap`, `PointsAt.goes_label`,
  `PointsAt.goes_iftrue_skipped`, `PointsAt.goes_pushLabel`: to the position
  `before.length + 1` after the code point;
- `PointsAt.goes_goto`, `PointsAt.goes_iftrue_taken`, `PointsAt.goes_return`: to the position
  `a.length + 1` after the binder of the label, the code point after the code points `a`, in a
  bytecode with no import that binds no label two times;
- `PointsAt.goes_stackRun`, `PointsAt.goes_shuffle`: through a run of the opcodes `c` on the
  stack (`StackRun`), to the position `before.length + c.length` after the opcodes.

`Layout.Framed L F s h` is the type of the compositions of the heap `h` from a part with the
storage of the layout at the state `s` (`Layout.Holds`) and a part with the condition `F`. A
write of the part that a state has at a token gives the same part at each token
(`State.set_eq_self`), and the storage of the layout depends on the part of each token
(`Layout.Holds.ofSame`), so such a write keeps the layout with a frame
(`Layout.Framed.set_self`, `Layout.Framed.set_exit`).

The code of an operation is verified bytecode over `Layout.Holds` (`Sonatina.VerifiedOp`). The
frame rule with the condition `F` (`VerifiedBytecode.star`) and the steps of verified bytecode
in a bytecode (`VerifiedBytecode.goes_straight`) give the paths of the code as a part of a
bytecode: `VerifiedOp.goes` for verified code with no stop, with the heap after the code and
its layout with the frame, and `VerifiedOp.stops` for verified code that reverts.

`OpCode.Sound` is the condition on the code of an operation of a signature, as a part of a
bytecode: where the operation has a result (`OpSem.stepOutcome_ok`), a heap in the relation
`Rel` to the new state and a path from the first code point of the code to the position
`before.length + (ops.code o ψ key).length` after it; where the operation stops the run
(`OpSem.stepOutcome_stop`), a path to a revert. `sound_binary` is this condition for an
operation of `evmSig` on two words with one opcode, with the relation `Layout.Framed L F`.

References: Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over interfaces of labels and for the
proof-relevant separating conjunction. O'Hearn, Reynolds, Yang, "Local Reasoning about Programs
that Alter Data Structures", CSL 2001, for the frame rule. Aberlé, "Compositional Program
Verification with Polynomial Functors in Dependent Type Theory", arXiv:2604.01303, 2026, for
verified code as a pair of a plain part and its verification. Wood, "Ethereum: A Secure
Decentralised Generalised Transaction Ledger" (the Ethereum Yellow Paper), Section 9 (the
execution model) and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude ListNat
open scoped Prelude

/-! ### The steps of the EVM at the code points of a bytecode -/

namespace PointsAt

variable {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}
  {addr : EvmLabel → Nat} {cd : CallData} {r : EvmRes}
  {before f : List (Point evmTarget EvmLabel)}

section Point

variable {st : List Nat}

/-- An opcode with no use of memory or storage and no address goes to the next code point, with
the next stack of the machine. -/
def goes_opcode {o : Opcode} (hP : PointsAt b.listing before (.plain o :: f))
    (hk : o.kind ≡ .other) {m : Machine}
    (he : (⟨0, st, [], 0, fun _ => 0⟩ : Machine).exec cd [] o ≡ some (.next m))
    (hb : m.stack.length ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, r))
      (Chain.start b (before.length + 1) (m.stack, r)) :=
  Bytecode.goes_plain hP.head (evmSemantics_plain_next hk he hb)

/-- A `SWAP` goes to the next code point with the exchange of the two words. -/
def goes_swap (n : Fin 16) (hP : PointsAt b.listing before (.plain (.swap n) :: f))
    {st' : List Nat} (hx : exchange st n.val = some st') (hb : st'.length ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, r))
      (Chain.start b (before.length + 1) (st', r)) :=
  hP.goes_opcode (m := ⟨0 + 1, st', [], 0, fun _ => 0⟩) .refl
    (Identity.cong
      (fun o : Option (List Nat) => o.map (Machine.advance ⟨0, st, [], 0, fun _ => 0⟩))
      (Identity.ofEq hx))
    hb

/-- The binder of a label goes to the next code point. -/
def goes_label {ℓ : EvmLabel} {s : EvmState}
    (hP : PointsAt b.listing before (.label ℓ :: f)) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length s)
      (Chain.start b (before.length + 1) s) :=
  Bytecode.goes_label hP.head

/-- A jump to a label goes to the code point after the binder of the label. -/
def goes_goto {ℓ : EvmLabel} {a : List (Point evmTarget EvmLabel)} (closed : K.imp = [])
    (hn : (binders b.listing).Nodup) (hP : PointsAt b.listing before (.jump .goto ℓ :: f))
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hb : st.length + 1 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, r))
      (Chain.start b (a.length + 1) (st, r)) :=
  Bytecode.goes_jump_taken closed hn hP.head hℓ (evmSemantics_goto (addr ℓ) hb)

/-- A jump on a flag that is not zero goes to the code point after the binder of the label. -/
def goes_iftrue_taken {ℓ : EvmLabel} {a : List (Point evmTarget EvmLabel)} {flag : Nat}
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    (hP : PointsAt b.listing before (.jump .iftrue ℓ :: f))
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hflag : flag ≠ 0) (hb : st.length + 2 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (flag :: st, r))
      (Chain.start b (a.length + 1) (st, r)) :=
  Bytecode.goes_jump_taken closed hn hP.head hℓ (evmSemantics_iftrue_taken (addr ℓ) hflag hb)

/-- A jump on the flag zero goes to the next code point. -/
def goes_iftrue_skipped {ℓ : EvmLabel}
    (hP : PointsAt b.listing before (.jump .iftrue ℓ :: f)) (hb : st.length + 2 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (0 :: st, r))
      (Chain.start b (before.length + 1) (st, r)) :=
  Bytecode.goes_jump_skipped hP.head (evmSemantics_iftrue_skipped (addr ℓ) hb)

/-- The push of a label puts the address of the label on the stack. -/
def goes_pushLabel {ℓ : EvmLabel} (hP : PointsAt b.listing before (.jump .pushLabel ℓ :: f))
    (ha : addr ℓ < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, r))
      (Chain.start b (before.length + 1) (addr ℓ :: st, r)) :=
  Bytecode.goes_jump_skipped hP.head (evmSemantics_pushLabel ha hb)

/-- A return point with the address of its reference `ℓ` on the stack goes to the code point
after the binder of `ℓ`, when no other reference of the point has this address. -/
def goes_return {ℓs : List EvmLabel} {ℓ : EvmLabel} {a : List (Point evmTarget EvmLabel)}
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    (hP : PointsAt b.listing before (.ret .jump ℓs :: f))
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hmem : ℓ ∈ ℓs)
    (hinj : ∀ ℓ' ∈ ℓs, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (addr ℓ :: st, r))
      (Chain.start b (a.length + 1) (st, r)) :=
  let found := firstAtOfMem addr hmem hinj
  Bytecode.goes_ret closed hn hP.head
    (Identity.transport
      (fun ℓ' : EvmLabel => ∃ c, b.listing = a ++ Point.label ℓ' :: c) found.2.2.symm hℓ)
    (evmSemantics_leave (addr ℓ)) found.2.1

end Point

/-- A run of the stack through opcodes of a bytecode. -/
def goes_stackRun : {c : List Opcode} → {st st' : List Nat} → StackRun cd c st st' →
    {before : List (Point evmTarget EvmLabel)} →
    PointsAt b.listing before (plainPoints c ++ f) →
      Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, r))
        (Chain.start b (before.length + c.length) (st', r))
  | _, _, _, .nil _, _, _ => Bytecode.Goes.refl _
  | _, _, st', .cons (o := o) (c := c) (st' := st₁) hk hs r', before, hP =>
    have hP' : PointsAt b.listing before (Point.plain o :: (plainPoints c ++ f)) := hP
    Bytecode.Goes.trans (Bytecode.goes_plain hP'.head (evmSemantics_plain_pure hk hs))
      (Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b (before.length + 1) (st₁, r)) (Chain.start b n (st', r)))
        (succAdd before.length c.length)
        (Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b (Chain.start b n (st₁, r))
            (Chain.start b (n + c.length) (st', r)))
          (lengthAppendSingle (Point.plain o) before) (goes_stackRun r' hP'.tail)))

/-- The code of a shuffle replaces the top `n` words by the words at the sources. -/
def goes_shuffle {st : List Nat} {n : Nat} {srcs : List Nat} {sc : List Opcode}
    {rest : List Nat} (hs : shuffle n srcs = some sc)
    (hP : PointsAt b.listing before (plainPoints sc ++ f)) (hst : st.length = n)
    (hb : n + srcs.length + rest.length ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (st ++ rest, r))
      (Chain.start b (before.length + sc.length) (gather st srcs ++ rest, r)) :=
  hP.goes_stackRun (shuffle_stackRun hs hst hb)

end PointsAt

/-! ### The layout of a state with a frame -/

/-- The heap `h` has the layout of the state `s` at one part and the condition `F` at the other
part. -/
def Layout.Framed (L : Layout) (F : Heap Nat Nat → Type) (s : State EvmPart) (h : Heap Nat Nat) :
    Type :=
  PRSA.Star (Layout.Holds L s) F h

/-- The part of a token after a write of the part that the state has at a token, from the
decision of the identity of the two tokens. -/
private def State.setSelfAt {Eff : Type} {Part : Eff → Type} (s : State Part) (e e' : Eff) :
    (d : Decidable (e' = e)) → @dite _ (e' = e) d (fun h => h ▸ s e) (fun _ => s e') ≡ s e'
  | isTrue h => by
    cases h
    exact .refl
  | isFalse _ => .refl

/-- A write of the part that a state has at a token gives a state with the same part at each
token. -/
def State.set_eq_self {Eff : Type} [DecidableEq Eff] {Part : Eff → Type} (s : State Part)
    (e e' : Eff) : s.set e (s e) e' ≡ s e' :=
  State.setSelfAt s e e' _

/-- The storage of a layout at a state is the storage of the layout at each state with the same
part at each token. -/
def Layout.Holds.ofSame {L : Layout} {s s' : State EvmPart} (same : (e : EvmEff) → s e ≡ s' e)
    {q : Heap Nat Nat} (held : Layout.Holds L s q) : Layout.Holds L s' q :=
  PRSA.Star.map
    (fun {r} (slots : Stars (Layout.SlotAt s) L.slots r) =>
      Stars.mapWith (Q := Layout.SlotAt s') (l := PRSA.unit)
        (fun k {r₁ _} _ (cell : Heap.PointsTo k (s (.slot k)) r₁) =>
          Identity.transport (fun w => Heap.PointsTo k w r₁) (same (.slot k)) cell)
        L.slots (PRSA.idLeft r) slots)
    (fun {r} (arrays : Stars (Layout.ArrayAt s) L.arrays r) =>
      Stars.mapWith (Q := Layout.ArrayAt s') (l := PRSA.unit)
        (fun bl {r₁ _} _
            (cells : Stars (Layout.CellAt bl.1 (s (.array bl.1 bl.2))) (Layout.indices bl.2) r₁) =>
          Identity.transport
            (fun m => Stars (Layout.CellAt bl.1 m) (Layout.indices bl.2) r₁)
            (same (.array bl.1 bl.2)) cells)
        L.arrays (PRSA.idLeft r) arrays)
    held

namespace Layout.Framed

variable {L : Layout} {F : Heap Nat Nat → Type} {h : Heap Nat Nat} {s : State EvmPart}

/-- A write of the part of a token keeps the layout with a frame. -/
def set_self (hr : L.Framed F s h) (e : EvmEff) : L.Framed F (s.set e (s e)) h :=
  PRSA.Star.map
    (fun held => Layout.Holds.ofSame (fun e' => (State.set_eq_self s e e').symm) held)
    (fun framed => framed) hr

/-- A write of the exit token keeps the layout with a frame. -/
def set_exit (hr : L.Framed F s h) : L.Framed F (s.set .exit ()) h :=
  hr.set_self EvmEff.exit

end Layout.Framed

/-! ### The steps of the verified code of an operation in a bytecode -/

namespace VerifiedOp

/-- The condition of a stop of the verified code of an operation: a revert. -/
abbrev Reverts : EvmStop → Type := fun r => r ≡ .inl Halt.stop

variable {L : Layout} {cd : CallData} {addr : EvmLabel → Nat}
  {F : Heap Nat Nat → Type} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {specOf : EvmLabel → Assn}
  {ψa ψb : List Entry} {st : List Nat} {s : State EvmPart} {c : List Opcode}
  {before f : List (Point evmTarget EvmLabel)} {mh sh : Heap Nat Nat}

/-- No stop has the empty condition with a frame. -/
private def noStop {F' : EvmRes → Type} :
    (stop : EvmStop) → starStop (fun _ : EvmStop => Empty) F' stop → Empty
  | .inl _, e => e
  | .inr _, e => e.px

/-- A stop with the condition of a revert with a frame is a revert. -/
private def revertOfStop {F' : EvmRes → Type} :
    (stop : EvmStop) → starStop Reverts F' stop → stop ≡ .inl Halt.stop
  | .inl _, p => p
  | .inr z, p =>
    (Identity.transport
      (fun r : EvmStop =>
        match r with
        | .inl _ => Empty
        | .inr _ => Unit)
      (PRSA.Star.px (P := fun r₁ : EvmRes => (Sum.inr (z.1, r₁) : EvmStop) ≡ .inl Halt.stop) p)
      ()).elim

/-- A revert is no fault. -/
private def revertNotFault : (e : Halt) → Reverts (.inl e) → Halt.IsFault e → Empty
  | .stop, _, q =>
    Identity.transport
      (fun r : Halt =>
        match r with
        | .stop => Unit
        | .fault => Empty)
      q ()
  | .fault, p, _ =>
    Identity.transport
      (fun r : Halt =>
        match r with
        | .stop => Empty
        | .fault => Unit)
      (Identity.inlInject p) ()

/-- The steps of verified code with no stop, as a part of a bytecode: from a memory heap `mh`
and a storage heap `sh` with the layout of the state and a frame, the bytecode goes through the
code to the stack of its end condition, an equivalent memory heap `mh'`, and a storage heap with
the layout of its state and the same frame. -/
def goes {st' : List Nat} {s' : State EvmPart}
    (v : Code L cd (fun _ => Empty) specOf addr ψa (.at st s) ψb (.at st' s'))
    (hc : Bytecode.listing (VerifiedBytecode.plain v) = plainPoints c)
    (hP : PointsAt b.listing before (plainPoints c ++ f)) (hrel : L.Framed F s sh) :
    (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' × L.Framed F s' sh' ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (st, (mh, sh)))
        (Chain.start b (before.length + c.length) (st', (mh', sh'))) :=
  let F' : EvmRes → Type := fun r₂ => (r₂.1 ≡ mh) × F r₂.2
  have pre : PRSA.Star (fun r₁ : EvmRes => holds L (.at st s) (st, r₁)) F' (mh, sh) :=
    { left := (PRSA.unit, hrel.left)
      right := (mh, hrel.right)
      px := (Identity.refl, Identity.refl, hrel.px)
      sep := (PRSA.idLeft mh, hrel.sep)
      qx := (Identity.refl, hrel.qx) }
  match VerifiedBytecode.goes_straight (b := b)
      (VerifiedBytecode.star F' (evmSemanticsLocal cd) (fun _ (x : Empty) _ => x) v)
      c ((VerifiedBytecode.listing_star _ _ _ v).trans hc) before hP.left
      (st, (mh, sh)) pre with
  | .inl ⟨x', hx', hgo⟩ =>
    have post : PRSA.Star
        (fun r₁ : EvmRes => (x'.1 ≡ st') × (r₁.1 ≡ PRSA.unit) × Layout.Holds L s' r₁.2)
        F' x'.2 := hx'
    let mhEqv : PRSA.Eqv mh x'.2.1 :=
      PRSA.idLeftInv
        (Identity.transport (fun m₁ => PRSA.Sep m₁ mh x'.2.1) post.px.2.1
          (Identity.transport (fun m₂ => PRSA.Sep post.left.1 m₂ x'.2.1) post.qx.1 post.sep.1))
    ⟨x'.2.1, x'.2.2, mhEqv,
      { left := post.left.2, right := post.right.2, px := post.px.2.2, sep := post.sep.2,
        qx := post.qx.2 },
      Identity.transport
        (fun y : List Nat =>
          Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, (mh, sh)))
            (Chain.start b (before.length + c.length) (y, x'.2)))
        post.px.1 hgo⟩
  | .inr ⟨stop, hstop, _⟩ => (noStop stop hstop).elim

/-- The steps of verified code with no end, as a part of a bytecode: from a memory heap `mh`
and a storage heap `sh` with the layout of the state and a frame, the bytecode goes to a
revert. -/
def stops
    (v : Code L cd Reverts specOf addr ψa (.at st s) ψb .never)
    (hc : Bytecode.listing (VerifiedBytecode.plain v) = plainPoints c)
    (hP : PointsAt b.listing before (plainPoints c ++ f)) (hrel : L.Framed F s sh) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, (mh, sh)))
      (.inl (.inl (.inl Halt.stop))) :=
  let F' : EvmRes → Type := fun r₂ => (r₂.1 ≡ mh) × F r₂.2
  have pre : PRSA.Star (fun r₁ : EvmRes => holds L (.at st s) (st, r₁)) F' (mh, sh) :=
    { left := (PRSA.unit, hrel.left)
      right := (mh, hrel.right)
      px := (Identity.refl, Identity.refl, hrel.px)
      sep := (PRSA.idLeft mh, hrel.sep)
      qx := (Identity.refl, hrel.qx) }
  match VerifiedBytecode.goes_straight (b := b)
      (VerifiedBytecode.star F' (evmSemanticsLocal cd) revertNotFault v)
      c ((VerifiedBytecode.listing_star _ _ _ v).trans hc) before hP.left
      (st, (mh, sh)) pre with
  | .inl ⟨x', hx', _⟩ =>
    (PRSA.Star.px (P := fun _ : EvmRes => Empty) (Q := F') (a := x'.2) hx').elim
  | .inr ⟨stop, hstop, hgo⟩ =>
    Identity.transport
      (fun r : EvmStop =>
        Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length (st, (mh, sh)))
          (.inl (.inl r)))
      (revertOfStop stop hstop) hgo

end VerifiedOp

/-! ### The soundness of the code of an operation -/

section Simulation

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

/-- The code of the operation `o` is sound for the semantics `sem`, the encoding `enc` of a
value as a word, and the relation `Rel` between a state and a storage heap. The code is a part
of a bytecode with no import that binds no label two times, with the operands on top of the
words `rest`, and preserves the memory heap up to equivalence. -/
structure OpCode.Sound (ops : OpCode S) (sem : OpSem S Val Part) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (cd : CallData) (o : S.Op) : Type where
  /-- Where the operation has a result: an equivalent memory heap, a storage heap related to the
  new state, and a path of the bytecode from the first code point of the code to the code point
  after it, with the results on top of `rest`. -/
  ok : {ψ₁ ψ₂ : List Entry} → {K : Intf EvmLabel} → {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} →
      {addr : EvmLabel → Nat} → {before : List (Point evmTarget EvmLabel)} → {ψ : List Entry} →
      {key : Nat → BlockKey} → {args outs : List (Tagged Val)} → {s s' : State Part} →
      {mh sh : Heap Nat Nat} → {rest : List Nat} →
      K.imp = [] → (binders b.listing).Nodup →
      PointsAt b.listing before (ops.code o ψ key) →
      sem.stepOutcome o args s ≡ .ok (outs, s') → Rel s sh →
      args.length + ops.extra o + rest.length ≤ 1024 →
      (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × PRSA.Eqv mh mh' × Rel s' sh' ×
        Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (args.map enc ++ rest, (mh, sh)))
          (Chain.start b (before.length + (ops.code o ψ key).length)
            (outs.map enc ++ rest, (mh', sh')))
  /-- Where the operation stops the run: a path of the bytecode from the first code point of
  the code to a revert. -/
  stop : {ψ₁ ψ₂ : List Entry} → {K : Intf EvmLabel} →
      {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} → {addr : EvmLabel → Nat} →
      {before : List (Point evmTarget EvmLabel)} → {ψ : List Entry} → {key : Nat → BlockKey} →
      {args : List (Tagged Val)} → {s : State Part} → {mh sh : Heap Nat Nat} →
      {rest : List Nat} →
      K.imp = [] → (binders b.listing).Nodup →
      PointsAt b.listing before (ops.code o ψ key) →
      sem.stepOutcome o args s ≡ .stop → Rel s sh →
      args.length + ops.extra o + rest.length ≤ 1024 →
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (args.map enc ++ rest, (mh, sh)))
        (.inl (.inl (.inl Halt.stop)))

end Simulation

/-! ### The outcome of an operation on a state -/

section Outcomes

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

/-- The result of an outcome with a result, and the value `d` at a stop and at a fault. -/
private def Outcome.resultOr {α : Type} (d : α) : Outcome α → α
  | .ok a => a
  | .stop => d
  | .fault => d

/-- The type with one element at an outcome with a result, and the empty type at a stop and at
a fault. -/
private def Outcome.OkCode {α : Type} : Outcome α → Type
  | .ok _ => Unit
  | .stop => Empty
  | .fault => Empty

/-- The type with one element at a stop, and the empty type at an outcome with a result and at
a fault. -/
private def Outcome.StopCode {α : Type} : Outcome α → Type
  | .ok _ => Empty
  | .stop => Unit
  | .fault => Empty

/-- The outcome from an evaluation and a stop flag is a result: the evaluation has this
result. -/
private def evalOfOk {a : List (Tagged Val) × Footprint Part} :
    (r : Option (List (Tagged Val) × Footprint Part)) → (t : Bool) →
      (match r with
        | some x => Outcome.ok x
        | none =>
          match t with
          | true => Outcome.stop
          | false => Outcome.fault) ≡ Outcome.ok a →
        r ≡ some a
  | some _, _, e => Identity.cong (fun x => some (Outcome.resultOr a x)) e
  | none, true, e => (Identity.transport Outcome.OkCode e.symm ()).elim
  | none, false, e => (Identity.transport Outcome.OkCode e.symm ()).elim

/-- The outcome from an evaluation and a stop flag is a stop: the flag is `true`. -/
private def flagOfStop :
    (r : Option (List (Tagged Val) × Footprint Part)) → (t : Bool) →
      (match r with
        | some x => Outcome.ok x
        | none =>
          match t with
          | true => Outcome.stop
          | false => Outcome.fault) ≡ Outcome.stop →
        t ≡ true
  | some _, _, e => (Identity.transport Outcome.StopCode e.symm ()).elim
  | none, true, _ => .refl
  | none, false, e => (Identity.transport Outcome.StopCode e.symm ()).elim

/-- The outcome on a state from an outcome on a footprint is a result: the outcome on the
footprint is the result with a footprint, and the state has the write of this footprint. -/
private def writeOfOk (s : State Part) {outs : List (Tagged Val)} {s' : State Part} :
    (x : Outcome (List (Tagged Val) × Footprint Part)) →
      (match x with
        | .ok (vals, fp) => Outcome.ok (vals, applyFootprint s fp)
        | .stop => Outcome.stop
        | .fault => Outcome.fault) ≡ Outcome.ok (outs, s') →
      (fp' : Footprint Part) × (x ≡ .ok (outs, fp')) × (s' ≡ applyFootprint s fp')
  | .ok (vals, fp), e =>
    let same : (vals, applyFootprint s fp) ≡ (outs, s') :=
      Identity.cong (Outcome.resultOr (vals, applyFootprint s fp)) e
    ⟨fp, Identity.cong (fun r : List (Tagged Val) × State Part => Outcome.ok (r.1, fp)) same,
      (Identity.cong Prod.snd same).symm⟩
  | .stop, e => (Identity.transport Outcome.OkCode e.symm ()).elim
  | .fault, e => (Identity.transport Outcome.OkCode e.symm ()).elim

/-- The outcome on a state from an outcome on a footprint is a stop: the outcome on the
footprint is a stop. -/
private def stopOfWrite (s : State Part) :
    (x : Outcome (List (Tagged Val) × Footprint Part)) →
      (match x with
        | .ok (vals, fp) => Outcome.ok (vals, applyFootprint s fp)
        | .stop => Outcome.stop
        | .fault => Outcome.fault) ≡ Outcome.stop →
      x ≡ .stop
  | .ok (_, _), e => (Identity.transport Outcome.StopCode e.symm ()).elim
  | .stop, _ => .refl
  | .fault, e => (Identity.transport Outcome.StopCode e.symm ()).elim

/-- An operation with a result has a result of its evaluation on the parts of its tokens: the
footprint of the result, the identity of the evaluation and the result with this footprint, and
the identity of the new state and the state with the write of the footprint. -/
def OpSem.stepOutcome_ok {sem : OpSem S Val Part} {o : S.Op} {args : List (Tagged Val)}
    {s : State Part} {outs : List (Tagged Val)} {s' : State Part}
    (h : sem.stepOutcome o args s ≡ .ok (outs, s')) :
    (fp' : Footprint Part) ×
      (sem.eval o args (readFootprint s (S.effects o)) ≡ some (outs, fp')) ×
      (s' ≡ applyFootprint s fp') :=
  let found := writeOfOk s (sem.outcome o args (readFootprint s (S.effects o))) h
  ⟨found.1,
    evalOfOk (sem.eval o args (readFootprint s (S.effects o)))
      (sem.stopsOn o args (readFootprint s (S.effects o))) found.2.1,
    found.2.2⟩

/-- An operation that stops the run has the stop flag on the parts of its tokens. -/
def OpSem.stepOutcome_stop {sem : OpSem S Val Part} {o : S.Op} {args : List (Tagged Val)}
    {s : State Part} (h : sem.stepOutcome o args s ≡ .stop) :
    sem.stopsOn o args (readFootprint s (S.effects o)) ≡ true :=
  flagOfStop (sem.eval o args (readFootprint s (S.effects o)))
    (sem.stopsOn o args (readFootprint s (S.effects o)))
    (stopOfWrite s (sem.outcome o args (readFootprint s (S.effects o))) h)

end Outcomes

/-! ### The soundness of the code of the operations on two words -/

section EvmOperations

variable {cd : CallData} {L : Layout} {F : Heap Nat Nat → Type}

/-- An operation on two words with a result: the arguments are two values, the result is the
word of the function at their numbers, and the footprint has no part. -/
private def binaryResult {f : Nat → Nat → Nat} {outs : List (Tagged EvmVal)}
    {fp' : Footprint EvmPart} : (args : List (Tagged EvmVal)) →
      binary f args ≡ some (outs, fp') →
        (x : Tagged EvmVal) × (y : Tagged EvmVal) × (args ≡ [x, y]) ×
          (outs ≡ [word (f (wordOf x) (wordOf y))]) × (fp' ≡ [])
  | [], e => (Identity.noneNotSome e).elim
  | [_], e => (Identity.noneNotSome e).elim
  | [x, y], e =>
    have same : pureResult (f (wordOf x) (wordOf y)) ≡ (outs, fp') := Identity.someInject e
    ⟨x, y, .refl, (Identity.cong Prod.fst same).symm, (Identity.cong Prod.snd same).symm⟩
  | _ :: _ :: _ :: _, e => (Identity.noneNotSome e).elim

/-- The soundness of the code of an operation on two words with one opcode: the operation and
the opcode have the same function of two words. -/
def sound_binary {o : EvmOp} {op : Opcode} {f : Nat → Nat → Nat}
    (hcode : evmOpCode.code o = fun _ _ => [.plain op])
    (hextra : evmOpCode.extra o = 0)
    (heval : (evmOpSem cd.callvalue).eval o ≡ fun args _ => binary f args)
    (hstops : (evmOpSem cd.callvalue).stopsOn o = fun _ _ => false)
    (kind : op.kind ≡ .other)
    (run : (x y : Nat) → (rest : List Nat) →
      Machine.exec cd [] ⟨0, x :: y :: rest, [], 0, fun _ => 0⟩ op ≡
        some (.next ⟨1, f x y :: rest, [], 0, fun _ => 0⟩))
    (typed : evmTarget.PlainTyped op [.word, .word] [.word]) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed F) cd o where
  ok := @fun _ _ _ b addr before ψ key args outs s _ mh sh rest _ _ hP hout hrel hdepth =>
    let found := OpSem.stepOutcome_ok hout
    let result := binaryResult args
      ((Identity.cong
        (fun ev : List (Tagged EvmVal) → Footprint EvmPart →
            Option (List (Tagged EvmVal) × Footprint EvmPart) =>
          ev args (readFootprint s (evmSig.effects o)))
        heval).symm.trans found.2.1)
    let x := result.1
    let y := result.2.1
    have hc : evmOpCode.code o ψ key = [Point.plain op] := congrFun (congrFun hcode ψ) key
    have hP₁ : PointsAt b.listing before [Point.plain op] := hc ▸ hP
    have hP' : PointsAt b.listing before (plainPoints [op] ++ []) := hP₁
    have hdepth' : [x, y].length + evmOpCode.extra o + rest.length ≤ 1024 :=
      Identity.transport
        (fun a : List (Tagged EvmVal) => a.length + evmOpCode.extra o + rest.length ≤ 1024)
        result.2.2.1 hdepth
    have hdepth₀ : [x, y].length + 0 + rest.length ≤ 1024 := hextra ▸ hdepth'
    have hdepth'' : 2 + rest.length ≤ 1024 := hdepth₀
    let through := VerifiedOp.goes (F := F) (c := [op]) (mh := mh)
      (VerifiedOp.binary L cd (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr op f
        (s := s) (ψ := []) kind (run (wordOf x) (wordOf y) rest) typed
        (Nat.le_trans (succ_le_two_add rest.length) hdepth''))
      rfl hP' hrel
    ⟨through.1, through.2.1, through.2.2.1,
      Identity.transport (fun t : State EvmPart => L.Framed F t through.2.1)
        (found.2.2.trans (Identity.cong (applyFootprint s) result.2.2.2.2)).symm through.2.2.2.1,
      Identity.transport
        (fun a : List (Tagged EvmVal) =>
          Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (a.map wordOf ++ rest, (mh, sh)))
            (Chain.start b (before.length + (evmOpCode.code o ψ key).length)
              (outs.map wordOf ++ rest, (through.1, through.2.1))))
        result.2.2.1.symm
        (Identity.transport
          (fun r : List (Tagged EvmVal) =>
            Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b before.length ([x, y].map wordOf ++ rest, (mh, sh)))
              (Chain.start b (before.length + (evmOpCode.code o ψ key).length)
                (r.map wordOf ++ rest, (through.1, through.2.1))))
          result.2.2.2.1.symm
          (Identity.transport
            (fun n : Nat =>
              Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b before.length ([x, y].map wordOf ++ rest, (mh, sh)))
                (Chain.start b (before.length + n)
                  ([word (f (wordOf x) (wordOf y))].map wordOf ++ rest, (through.1, through.2.1))))
            (Dec.path (DecEq.nat _ _) (Identity.ofEq (congrArg List.length hc).symm))
            through.2.2.2.2))⟩
  stop := @fun _ _ _ _ _ _ _ _ args s _ _ _ _ _ _ hout _ _ =>
    nomatch (congrFun (congrFun hstops args) (readFootprint s (evmSig.effects o))).symm.trans
      (OpSem.stepOutcome_stop hout).toEq

end EvmOperations

end Sonatina
