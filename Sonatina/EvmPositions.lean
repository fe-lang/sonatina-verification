import Sonatina.BytecodePositions
import Sonatina.EvmStructural
import Sonatina.EvmLower
import Sonatina.EvmStackRun

/-!
# The steps of the structural semantics of the EVM in a bytecode

`PointsAt l before frag` says that the code points `frag` are the code points of the listing
`l` after the code points `before`.

The steps of `evmSemantics` on a state with a stack, a memory, and a heap:

- `evmSemantics_plain_next`: an opcode with no use of the storage and no address has the step
  of the machine on the stack and the memory, with the same heap;
- `evmSemantics_goto`, `evmSemantics_iftrue_taken`, `evmSemantics_iftrue_skipped`,
  `evmSemantics_pushLabel`: the instructions with a reference to a label;
- `evmSemantics_leave`: a `JUMP` leaves to the address on the stack;
- `evmSemantics_revert`: a `REVERT` of no bytes stops the run.

`firstAt_of_mem` gives the reference of a return point at the address of a label, when no other
reference of the point has this address.

The steps of a bytecode `b` between two of its positions (`Bytecode.Goes`), at a part of its
listing (`PointsAt b.listing before frag`), from the position `before.length`:

- `PointsAt.goes_opcode`, `PointsAt.goes_swap`, `PointsAt.goes_label`,
  `PointsAt.goes_iftrue_skipped`, `PointsAt.goes_pushLabel`: to the position after the code
  point;
- `PointsAt.goes_goto`, `PointsAt.goes_iftrue_taken`, `PointsAt.goes_return`: to the position
  after the binder of the label, in a bytecode with no import that binds no label two times;
- `PointsAt.goes_stackRun`, `PointsAt.goes_shuffle`: through a run of opcodes on the stack, to
  the position after the opcodes.

References: Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over interfaces of labels. Wood,
"Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the Ethereum Yellow Paper),
Section 9 (the execution model) and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude
open scoped Prelude

/-! ### Parts of a listing -/

/-- The code points `frag` are the code points of the listing `l` after the code points
`before`. -/
def PointsAt {T : Target} {L : Type} (l before frag : List (Point T L)) : Prop :=
  ∃ after, l = before ++ frag ++ after

namespace PointsAt

variable {T : Target} {L : Type} {l before f g : List (Point T L)} {p : Point T L}

/-- The first code point of the part is the code point of the listing after `before`. -/
theorem head (h : PointsAt l before (p :: f)) : ∃ after, l = before ++ p :: after := by
  obtain ⟨after, rfl⟩ := h
  exact ⟨f ++ after, by simp only [List.cons_append, List.append_assoc]⟩

/-- The first of two parts in sequence is after `before`. -/
theorem left (h : PointsAt l before (f ++ g)) : PointsAt l before f := by
  obtain ⟨after, rfl⟩ := h
  exact ⟨g ++ after, by simp only [List.append_assoc]⟩

/-- The second of two parts in sequence is after the first one. -/
theorem right (h : PointsAt l before (f ++ g)) : PointsAt l (before ++ f) g := by
  obtain ⟨after, rfl⟩ := h
  exact ⟨after, by simp only [List.append_assoc]⟩

/-- The code points after the first code point of the part are after it. -/
theorem tail (h : PointsAt l before (p :: f)) : PointsAt l (before ++ [p]) f :=
  right (f := [p]) h

/-- A part between two lists of code points is after the first list. -/
theorem middle {x y : List (Point T L)} (h : PointsAt l before (x ++ f ++ y)) :
    PointsAt l (before ++ x) f := by
  obtain ⟨after, rfl⟩ := h
  exact ⟨y ++ after, by simp only [List.append_assoc]⟩

/-- A part that is all the code points after `before` up to the code points `after`. -/
theorem split (h : PointsAt l before f) : ∃ after, l = before ++ f ++ after := h

end PointsAt

/-- A label with a binder in a listing is a binder of the listing. -/
theorem mem_binders_of_split {T : Target} {L : Type} {l a c : List (Point T L)} {ℓ : L}
    (h : l = a ++ .label ℓ :: c) : ℓ ∈ binders l :=
  h ▸ mem_binders_label a ℓ c

/-- The references of a return point of a listing are references of the listing. -/
theorem mem_references_ret {T : Target} {L : Type} {o : T.Plain} {ℓs : List L} {ℓ : L}
    (hℓ : ℓ ∈ ℓs) : ∀ {l a c : List (Point T L)}, l = a ++ .ret o ℓs :: c → ℓ ∈ references l
  | _, [], c, h => by
    subst h
    exact List.mem_append_left _ hℓ
  | _, p :: a, c, h => by
    subst h
    have ih := mem_references_ret hℓ (l := a ++ .ret o ℓs :: c) rfl
    cases p with
    | plain _ => exact ih
    | label _ => exact ih
    | jump _ _ => exact List.mem_cons_of_mem _ ih
    | ret _ _ => exact List.mem_append_right _ ih

/-! ### The first reference at an address -/

/-- A return point has a reference at the address of each of its references. -/
theorem firstAt_isSome_of_mem {L : Type} (addr : L → Nat) {ℓ : L} :
    ∀ {ℓs : List L}, ℓ ∈ ℓs → ∃ x : LabelIn ℓs, firstAt addr (addr ℓ) ℓs = some x
  | [], h => by cases h
  | ℓ' :: ℓs, h => by
    unfold firstAt
    cases hdec : Nat.decEq (addr ℓ') (addr ℓ) with
    | isTrue _ => exact ⟨_, rfl⟩
    | isFalse hne =>
      have hmem : ℓ ∈ ℓs := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ h' => exact h'
      obtain ⟨x, hx⟩ := firstAt_isSome_of_mem addr hmem
      simp only [hx]
      exact ⟨_, rfl⟩

/-- The first reference of a return point at the address of its reference `ℓ` is `ℓ`, when no
other reference of the point has this address. -/
theorem firstAt_of_mem {L : Type} (addr : L → Nat) {ℓ : L} {ℓs : List L} (hℓ : ℓ ∈ ℓs)
    (hinj : ∀ ℓ' ∈ ℓs, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    ∃ x : LabelIn ℓs, firstAt addr (addr ℓ) ℓs = some x ∧ x.1 = ℓ := by
  obtain ⟨x, hx⟩ := firstAt_isSome_of_mem addr hℓ
  obtain ⟨ha, hm⟩ := firstAt_spec ℓs x hx
  exact ⟨x, hx, hinj x.1 hm ha⟩

/-! ### The steps of the structural semantics -/

section Steps

variable {cd : CallData} {st mem : List Nat} {h : Heap Nat Nat}

/-- The step of an opcode with no use of the storage and no address keeps the heap. -/
theorem evmSemantics_plain_other {o : Opcode} (hk : o.kind = .other)
    (x : List Nat × List Nat) :
    (evmSemantics cd).plain o (x, h) = keepResource h (EvmState.pureStep cd o x) := by
  show EvmState.stepOf cd o o.kind (x, h) = _
  rw [hk]
  rfl

/-- An opcode with no use of the storage and no address goes to the next stack and memory of
the machine, with the same heap. -/
theorem evmSemantics_plain_next {o : Opcode} (hk : o.kind = .other) {m : Machine}
    (he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o = some (.next m))
    (hb : m.stack.length ≤ 1024) :
    (evmSemantics cd).plain o ((st, mem), h) = .inr (none, ((m.stack, m.memory), h)) := by
  rw [evmSemantics_plain_other hk, EvmState.pureStep_next he hb]
  rfl

/-- A step of the stack keeps the heap. -/
theorem evmSemantics_plain_pure {o : Opcode} (hk : o.kind = .other) {st' : List Nat}
    (hs : EvmState.pureStep cd o (st, mem) = .inr (.inr (none, (st', mem)))) :
    (evmSemantics cd).plain o ((st, mem), h) = .inr (none, ((st', mem), h)) := by
  rw [evmSemantics_plain_other hk, hs]
  rfl

/-- A jump to a label. -/
theorem evmSemantics_goto (a : Nat) (hb : st.length + 1 ≤ 1024) :
    (evmSemantics cd).jump .goto a ((st, mem), h) = .inr (true, ((st, mem), h)) := by
  show keepResource h (if st.length + 1 ≤ 1024 then .inr (.inr (true, (st, mem)))
    else .inl Halt.fault : EvmState.Pure Bool) = _
  rw [if_pos hb]
  rfl

/-- A jump on a flag that is not zero. -/
theorem evmSemantics_iftrue_taken (a : Nat) {flag : Nat} (hflag : flag ≠ 0)
    (hb : st.length + 2 ≤ 1024) :
    (evmSemantics cd).jump .iftrue a ((flag :: st, mem), h) = .inr (true, ((st, mem), h)) := by
  show keepResource h (if st.length + 2 ≤ 1024 then
    (if flag = 0 then .inr (.inr (false, (st, mem))) else .inr (.inr (true, (st, mem))))
    else .inl Halt.fault : EvmState.Pure Bool) = _
  rw [if_pos hb, if_neg hflag]
  rfl

/-- A jump on the flag zero goes on. -/
theorem evmSemantics_iftrue_skipped (a : Nat) (hb : st.length + 2 ≤ 1024) :
    (evmSemantics cd).jump .iftrue a ((0 :: st, mem), h) = .inr (false, ((st, mem), h)) := by
  show keepResource h (if st.length + 2 ≤ 1024 then
    (if (0 : Nat) = 0 then .inr (.inr (false, (st, mem))) else .inr (.inr (true, (st, mem))))
    else .inl Halt.fault : EvmState.Pure Bool) = _
  rw [if_pos hb, if_pos rfl]
  rfl

/-- The push of the address of a label below `2 ^ 16`. -/
theorem evmSemantics_pushLabel {a : Nat} (ha : a < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    (evmSemantics cd).jump .pushLabel a ((st, mem), h) =
      .inr (false, ((a :: st, mem), h)) := by
  have hmod : a % 256 ^ (1 + 1) = a := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq ha (by decide))
  show keepResource h (if st.length + 1 ≤ 1024 then
    .inr (.inr (false, (a % 256 ^ (1 + 1) :: st, mem))) else .inl Halt.fault :
      EvmState.Pure Bool) = _
  rw [if_pos hb, hmod]
  rfl

/-- A `JUMP` leaves to the address on the stack. -/
theorem evmSemantics_leave (a : Nat) :
    (evmSemantics cd).plain .jump ((a :: st, mem), h) = .inr (some a, ((st, mem), h)) :=
  rfl

/-- A `REVERT` of no bytes stops the run. -/
theorem evmSemantics_revert (a : Nat) :
    (evmSemantics cd).plain .revert ((a :: 0 :: st, mem), h) = .inl (.inl .stop) :=
  rfl

end Steps

/-! ### The steps of the EVM at the code points of a bytecode -/

namespace PointsAt

variable {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}
  {addr : EvmLabel → Nat} {cd : CallData} {st mem : List Nat} {h : Heap Nat Nat}
  {before f : List (Point evmTarget EvmLabel)}

/-- An opcode with no use of the storage and no address goes to the next code point, with the
next stack and memory of the machine. -/
theorem goes_opcode {o : Opcode} (hP : PointsAt b.listing before (.plain o :: f))
    (hk : o.kind = .other) {m : Machine}
    (he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o = some (.next m))
    (hb : m.stack.length ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((st, mem), h))
      (Chain.start b (before ++ [Point.plain o]).length ((m.stack, m.memory), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_plain hl (evmSemantics_plain_next hk he hb)

/-- A `SWAP` goes to the next code point with the exchange of the two words. -/
theorem goes_swap (n : Fin 16) (hP : PointsAt b.listing before (.plain (.swap n) :: f))
    {st' : List Nat} (hx : exchange st n.val = some st') (hb : st'.length ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((st, mem), h))
      (Chain.start b (before ++ [Point.plain (Opcode.swap n)]).length ((st', mem), h)) :=
  hP.goes_opcode (m := ⟨1, st', mem, fun _ => 0⟩) rfl
    (by
      show (exchange st n.val).map _ = _
      rw [hx]
      rfl)
    hb

/-- The binder of a label goes to the next code point. -/
theorem goes_label {ℓ : EvmLabel} {s : EvmState}
    (hP : PointsAt b.listing before (.label ℓ :: f)) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length s)
      (Chain.start b (before ++ [Point.label ℓ]).length s) := by
  obtain ⟨after, hl⟩ := hP.head
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_label hl

/-- A jump to a label goes to the code point after the binder of the label. -/
theorem goes_goto {ℓ : EvmLabel} {a c : List (Point evmTarget EvmLabel)} (closed : K.imp = [])
    (hn : (binders b.listing).Nodup) (hP : PointsAt b.listing before (.jump .goto ℓ :: f))
    (hℓ : b.listing = a ++ .label ℓ :: c) (hb : st.length + 1 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((st, mem), h))
      (Chain.start b (a ++ [Point.label ℓ]).length ((st, mem), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_jump_taken closed hn hl hℓ (evmSemantics_goto (addr ℓ) hb)

/-- A jump on a flag that is not zero goes to the code point after the binder of the label. -/
theorem goes_iftrue_taken {ℓ : EvmLabel} {a c : List (Point evmTarget EvmLabel)} {flag : Nat}
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    (hP : PointsAt b.listing before (.jump .iftrue ℓ :: f))
    (hℓ : b.listing = a ++ .label ℓ :: c) (hflag : flag ≠ 0) (hb : st.length + 2 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((flag :: st, mem), h))
      (Chain.start b (a ++ [Point.label ℓ]).length ((st, mem), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_jump_taken closed hn hl hℓ (evmSemantics_iftrue_taken (addr ℓ) hflag hb)

/-- A jump on the flag zero goes to the next code point. -/
theorem goes_iftrue_skipped {ℓ : EvmLabel}
    (hP : PointsAt b.listing before (.jump .iftrue ℓ :: f)) (hb : st.length + 2 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((0 :: st, mem), h))
      (Chain.start b (before ++ [Point.jump EvmJump.iftrue ℓ]).length ((st, mem), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_jump_skipped hl (evmSemantics_iftrue_skipped (addr ℓ) hb)

/-- The push of a label puts the address of the label on the stack. -/
theorem goes_pushLabel {ℓ : EvmLabel} (hP : PointsAt b.listing before (.jump .pushLabel ℓ :: f))
    (ha : addr ℓ < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((st, mem), h))
      (Chain.start b (before ++ [Point.jump EvmJump.pushLabel ℓ]).length ((addr ℓ :: st, mem), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_jump_skipped hl (evmSemantics_pushLabel ha hb)

/-- A return point with the address of its reference `ℓ` on the stack goes to the code point
after the binder of `ℓ`, when no other reference of the point has this address. -/
theorem goes_return {ℓs : List EvmLabel} {ℓ : EvmLabel} {a c : List (Point evmTarget EvmLabel)}
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    (hP : PointsAt b.listing before (.ret .jump ℓs :: f)) (hℓ : b.listing = a ++ .label ℓ :: c)
    (hmem : ℓ ∈ ℓs) (hinj : ∀ ℓ' ∈ ℓs, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((addr ℓ :: st, mem), h))
      (Chain.start b (a ++ [Point.label ℓ]).length ((st, mem), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  obtain ⟨x, hx, hxℓ⟩ := firstAt_of_mem addr hmem hinj
  rw [List.length_append, List.length_singleton]
  exact Bytecode.goes_ret closed hn hl (hxℓ ▸ hℓ) (evmSemantics_leave (addr ℓ)) hx

/-- A run of the stack through opcodes of a bytecode. -/
theorem goes_stackRun {c : List Opcode} {st' : List Nat} (hr : StackRun cd mem c st st') :
    ∀ {before : List (Point evmTarget EvmLabel)}, PointsAt b.listing before (plainPoints c ++ f) →
      Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((st, mem), h))
        (Chain.start b (before ++ plainPoints c).length ((st', mem), h)) := by
  induction hr with
  | nil st =>
    intro before _
    rw [show before ++ plainPoints [] = before from List.append_nil before]
    exact Bytecode.Goes.refl _
  | @cons o c st st₁ st₂ hk hs _ ih =>
    intro before hP
    have hP' : PointsAt b.listing before (.plain o :: (plainPoints c ++ f)) := hP
    obtain ⟨after, hl⟩ := hP'.head
    have g := Bytecode.goes_plain (addr := addr) hl (evmSemantics_plain_pure (h := h) hk hs)
    have g' := ih hP'.tail
    rw [List.append_assoc] at g'
    have e : (before ++ [(Point.plain o : Point evmTarget EvmLabel)]).length =
        before.length + 1 := by
      rw [List.length_append, List.length_singleton]
    rw [← e] at g
    exact g.trans g'

/-- The code of a shuffle replaces the top `n` words by the words at the sources. -/
theorem goes_shuffle {n : Nat} {srcs : List Nat} {sc : List Opcode} {rest : List Nat}
    (hs : shuffle n srcs = some sc) (hP : PointsAt b.listing before (plainPoints sc ++ f))
    (hst : st.length = n) (hb : n + srcs.length + rest.length ≤ 1024) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((st ++ rest, mem), h))
      (Chain.start b (before ++ plainPoints sc).length ((gather st srcs ++ rest, mem), h)) :=
  hP.goes_stackRun (shuffle_stackRun hs hst hb)

end PointsAt

end Sonatina
