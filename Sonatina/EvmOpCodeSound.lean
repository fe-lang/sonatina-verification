import Sonatina.EvmLowerSound
import Sonatina.EvmVerifiedOperations
import Sonatina.EvmLayoutHeap

/-!
# The code of the operations of the EVM signature is sound

For the signature of the EVM, a `Layout` is the list of the storage slots and of the storage
arrays of a program. `Layout.Framed L f₀ s h` says that the heap `h` is a composition of the
storage of the layout at the state `s` (`Layout.Holds`) and the frame `f₀`.

The code of each operation of `evmSig` is verified bytecode over `Layout.Holds`
(`Sonatina.VerifiedOp`). The frame rule (`VerifiedBytecode.star`) and the steps of verified
bytecode in a bytecode (`VerifiedBytecode.goes_straight`) give the condition `OpCode.Sound` of
the lowering for the relation `Layout.Framed L f₀`, with each frame `f₀`: `VerifiedOp.goes` for
verified code with no stop, and `VerifiedOp.stops` for verified code that reverts.
`evmOpCode_sound` is the soundness of the code of each operation of `evmSig` that a checked
layout covers.

`evmLower_runs` and `evmLower_stops` are the theorems of the lowering for `evmOpCode`, with the
relation `Layout.Rel` of a state to a storage: the storage after a run is in the relation of
the layout to the final state, and it has the word of the storage before the run at each key
that the layout does not own (`Layout.Owns`). The heap with each key of a storage in the
relation of the layout is a composition of the storage of the layout and a frame
(`Layout.holds_of_rel`), and the frame is the same after the run (`Layout.frame_of_holds`).
`evmLower_runs_placed` and `evmLower_stops_placed` are the theorems for a placed listing, and
`evmLower_runs_assemble` and `evmLower_stops_assemble` are the theorems for the program
`assemble l`.

The machine computes on natural numbers with the functions of `evmOpSem`, so the theorems have
no condition on the range of the words.

## References

O'Hearn, Reynolds, Yang, "Local Reasoning about Programs that Alter Data Structures", CSL 2001,
for the frame rule. Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless
Labels", Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over interfaces of labels.
Aberlé, "Compositional Program Verification with Polynomial Functors in Dependent Type Theory",
arXiv:2604.01303, 2026, for the pair of a plain part and its verification. Wood, "Ethereum: A
Secure Decentralised Generalised Transaction Ledger" (the Ethereum Yellow Paper), Section 9.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude
open scoped Prelude

/-! ### The layout of a state with a frame -/

/-- The heap `h` has the layout of the state `s` at one part and the frame `f₀` at the other
part. -/
def Layout.Framed (L : Layout) (f₀ : Heap Nat Nat) (s : State EvmPart) (h : Heap Nat Nat) :
    Prop :=
  Nonempty (PRSA.Star (Layout.Holds L s) (fun r : Heap Nat Nat => r ≡ f₀) h)

/-- A write of the part that a state has at a token gives the same state. -/
theorem State.set_eq_self {Eff : Type} [DecidableEq Eff] {Part : Eff → Type} (s : State Part)
    (e : Eff) : s.set e (s e) = s := by
  funext e'
  by_cases h : e' = e
  · subst h
    exact State.set_same s e' (s e')
  · exact State.set_other s h (s e)

namespace Layout.Framed

variable {L : Layout} {f₀ h : Heap Nat Nat} {s : State EvmPart}

/-- A write of the part of a token keeps the layout with a frame. -/
theorem set_self (hr : L.Framed f₀ s h) (e : EvmEff) : L.Framed f₀ (s.set e (s e)) h := by
  rw [State.set_eq_self]
  exact hr

/-- A write of the exit token keeps the layout with a frame. -/
theorem set_exit (hr : L.Framed f₀ s h) : L.Framed f₀ (s.set .exit ()) h :=
  hr.set_self EvmEff.exit

end Layout.Framed

/-! ### The steps of the verified code of an operation in a bytecode -/

namespace VerifiedOp

/-- The condition of a stop of the verified code of an operation: a revert. -/
abbrev Reverts : EvmStop → Type := fun r => r ≡ .inl Halt.stop

variable {L : Layout} {cd : CallData} {mem : List Nat} {addr : EvmLabel → Nat}
  {f₀ : Heap Nat Nat} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {specOf : EvmLabel → Assn}
  {ψa ψb : List Entry} {st : List Nat} {s : State EvmPart} {c : List Opcode}
  {before f : List (Point evmTarget EvmLabel)} {h : Heap Nat Nat}

/-- The steps of verified code with no stop, as a part of a bytecode: from a heap with the
layout of the state and a frame, the bytecode goes through the code to the stack of its end
condition and a heap with the layout of its state and the same frame. -/
theorem goes {st' : List Nat} {s' : State EvmPart}
    (v : Code L cd mem (fun _ => Empty) specOf addr ψa (.at st s) ψb (.at st' s'))
    (hc : Bytecode.listing (VerifiedBytecode.plain v) = plainPoints c)
    (hP : PointsAt b.listing before (plainPoints c ++ f)) (hrel : L.Framed f₀ s h) :
    ∃ h', L.Framed f₀ s' h' ∧ Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((st, mem), h))
      (Chain.start b (before ++ plainPoints c).length ((st', mem), h')) := by
  obtain ⟨star⟩ := hrel
  obtain ⟨after, hl⟩ := hP
  have hl' : b.listing = before ++ c.map Point.plain ++ (f ++ after) := by
    rw [hl]
    simp only [plainPoints, List.append_assoc]
  have pre : PRSA.Star (fun r₁ : Heap Nat Nat => holds L mem (.at st s) ((st, mem), r₁))
      (fun r : Heap Nat Nat => r ≡ f₀) h := ⟨(Identity.refl, star.px), star.sep, star.qx⟩
  rcases VerifiedBytecode.goes_straight (b := b)
      (VerifiedBytecode.star (fun r : Heap Nat Nat => r ≡ f₀) (evmSemanticsLocal cd)
        (fun _ (x : Empty) _ => x) v)
      c ((VerifiedBytecode.listing_star _ _ _ v).trans hc) before (f ++ after) hl'
      ((st, mem), h) pre with ⟨x', ⟨hx'⟩, hgo⟩ | ⟨stop, ⟨hstop⟩, _⟩
  · obtain ⟨⟨stk, m'⟩, h'⟩ := x'
    have hx'' : PRSA.Star
        (fun r₁ : Heap Nat Nat => (((stk, m') : List Nat × List Nat) ≡ (st', mem)) ×
          Layout.Holds L s' r₁)
        (fun r : Heap Nat Nat => r ≡ f₀) h' := hx'
    have e : (stk, m') = (st', mem) := hx''.px.1.toEq
    cases e
    refine ⟨h', ⟨⟨hx''.px.2, hx''.sep, hx''.qx⟩⟩, ?_⟩
    have hlen : (plainPoints c).length = c.length := List.length_map _
    rw [List.length_append, hlen]
    exact hgo
  · exfalso
    cases stop with
    | inl e => exact (hstop : Empty).elim
    | inr z =>
      exact (PRSA.Star.px (P := fun _ : Heap Nat Nat => Empty) hstop).elim

/-- The steps of verified code with no end, as a part of a bytecode: from a heap with the
layout of the state and a frame, the bytecode goes to a revert. -/
theorem stops
    (v : Code L cd mem Reverts specOf addr ψa (.at st s) ψb .never)
    (hc : Bytecode.listing (VerifiedBytecode.plain v) = plainPoints c)
    (hP : PointsAt b.listing before (plainPoints c ++ f)) (hrel : L.Framed f₀ s h) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b before.length ((st, mem), h))
      (.inl (.inl (.inl Halt.stop))) := by
  obtain ⟨star⟩ := hrel
  obtain ⟨after, hl⟩ := hP
  have hl' : b.listing = before ++ c.map Point.plain ++ (f ++ after) := by
    rw [hl]
    simp only [plainPoints, List.append_assoc]
  have pre : PRSA.Star (fun r₁ : Heap Nat Nat => holds L mem (.at st s) ((st, mem), r₁))
      (fun r : Heap Nat Nat => r ≡ f₀) h := ⟨(Identity.refl, star.px), star.sep, star.qx⟩
  have safe : (e : Halt) → Reverts (.inl e) → Halt.IsFault e → Empty := fun e p q =>
    False.elim (by
      have h₂ : e = Halt.fault := q.toEq
      subst h₂
      exact nomatch p.toEq)
  rcases VerifiedBytecode.goes_straight (b := b)
      (VerifiedBytecode.star (fun r : Heap Nat Nat => r ≡ f₀) (evmSemanticsLocal cd) safe v)
      c ((VerifiedBytecode.listing_star _ _ _ v).trans hc) before (f ++ after) hl'
      ((st, mem), h) pre with ⟨x', ⟨hx'⟩, _⟩ | ⟨stop, ⟨hstop⟩, hgo⟩
  · exact (PRSA.Star.px (P := fun _ : Heap Nat Nat => Empty) hx').elim
  · cases stop with
    | inl e =>
      have p : (Sum.inl e : EvmStop) ≡ .inl Halt.stop := hstop
      have e' : e = Halt.stop := Sum.inl.inj p.toEq
      subst e'
      exact hgo
    | inr z =>
      have p := PRSA.Star.px
        (P := fun r₁ : Heap Nat Nat => (Sum.inr (z.1, r₁) : EvmStop) ≡ .inl Halt.stop) hstop
      exact nomatch p.toEq

end VerifiedOp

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

section EvmOperations

variable {cd : CallData} {L : Layout} {f₀ : Heap Nat Nat}

/-- The test of an index in a bytecode: with an index below `len` the bytecode goes through the
test, and with another index it goes to a revert. -/
theorem boundTest_goes {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
    {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {addr : EvmLabel → Nat} {mem : List Nat}
    {len : Nat} (hlen : len < wordMod) {ℓ : EvmLabel}
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {before f : List (Point evmTarget EvmLabel)}
    (hP : PointsAt b.listing before (boundTest len ℓ ++ f)) {i : Nat} {rest : List Nat}
    {s : State EvmPart} {h : Heap Nat Nat} (hrel : L.Framed f₀ s h)
    (hd : rest.length + 3 ≤ 1024) :
    (i < len → ∃ h', L.Framed f₀ s h' ∧ Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((i :: rest, mem), h))
        (Chain.start b (before ++ boundTest len ℓ).length ((i :: rest, mem), h'))) ∧
      (len ≤ i → Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((i :: rest, mem), h))
        (.inl (.inl (.inl Halt.stop)))) := by
  have hP₁ : PointsAt b.listing before
      (plainPoints [.dup ⟨0, by decide⟩, pushWord len, .gt] ++
        (.jump .iftrue ℓ :: (plainPoints [.push0, .push0, .revert] ++ (.label ℓ :: f)))) := hP
  obtain ⟨h₁, hrel₁, g₁⟩ := VerifiedOp.goes (f₀ := f₀)
    (VerifiedOp.boundTest L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr len i
      hlen (rest := rest) (s := s) (ψ := []) hd (by decide))
    rfl hP₁ hrel
  have hP₂ := hP₁.right
  have hP₃ := hP₂.tail
  obtain ⟨afterℓ, hsplit⟩ := hP₃.right.head
  constructor
  · intro hi
    rw [if_pos hi] at g₁
    have g₂ := hP₂.goes_iftrue_taken (addr := addr) (cd := cd) (st := i :: rest) (mem := mem)
      (h := h₁) closed hn hsplit (flag := 1) (by decide)
      (by simp only [List.length_cons]; omega)
    have hlist : (((before ++ plainPoints [.dup ⟨0, by decide⟩, pushWord len, .gt]) ++
        [Point.jump EvmJump.iftrue ℓ]) ++ plainPoints [.push0, .push0, .revert]) ++
          [Point.label ℓ] = before ++ boundTest len ℓ := by
      simp only [boundTest, plainPoints, List.map, List.append_assoc, List.cons_append,
        List.nil_append]
    rw [hlist] at g₂
    exact ⟨h₁, hrel₁, g₁.trans g₂⟩
  · intro hi
    rw [if_neg (Nat.not_lt.mpr hi)] at g₁
    have g₂ := hP₂.goes_iftrue_skipped (addr := addr) (cd := cd) (st := i :: rest) (mem := mem)
      (h := h₁) (by simp only [List.length_cons]; omega)
    have g₃ := VerifiedOp.stops (f₀ := f₀)
      (VerifiedOp.fail L cd mem VerifiedOp.Reverts (fun _ => VerifiedOp.Assn.never) addr
        Identity.refl (rest := i :: rest) (s := s) (ψ := []) []
        (by simp only [List.length_cons]; omega) (by decide))
      rfl hP₃ hrel₁
    exact (g₁.trans g₂).trans g₃

/-- The soundness of the code of an operation on two words with one opcode: the operation and
the opcode have the same function of two words. -/
theorem sound_binary {o : EvmOp} {op : Opcode} {f : Nat → Nat → Nat}
    (hcode : evmOpCode.code o = fun _ _ => [.plain op])
    (hextra : evmOpCode.extra o = 0)
    (heval : (evmOpSem cd.callvalue).eval o = fun args _ => binary f args)
    (hstops : (evmOpSem cd.callvalue).stopsOn o = fun _ _ => false)
    (kind : op.kind ≡ .other)
    (run : ∀ (mem : List Nat) (x y : Nat) (rest : List Nat),
      Machine.exec cd [] ⟨0, x :: y :: rest, mem, fun _ => 0⟩ op ≡
        some (.next ⟨1, f x y :: rest, mem, fun _ => 0⟩))
    (typed : evmTarget.PlainTyped op [.word, .word] [.word]) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd o where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
    obtain ⟨fp', heval', rfl⟩ := OpSem.stepOutcome_ok hout
    have h' : binary f args = some (outs, fp') :=
      (congrFun (congrFun heval args) _).symm.trans heval'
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
          rw [hextra] at hdepth
          have hd : rest.length + 1 ≤ 1024 := by
            have hd' : 2 + 0 + rest.length ≤ 1024 := hdepth
            omega
          have hc := congrFun (congrFun hcode ψ) key
          rw [hc] at hP ⊢
          have hP' : PointsAt b.listing before (plainPoints [op] ++ []) := by
            rw [List.append_nil]
            exact hP
          exact VerifiedOp.goes (f₀ := f₀)
            (VerifiedOp.binary L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
              op f (s := s) (ψ := []) kind (run mem (wordOf x) (wordOf y) rest) typed hd)
            rfl hP' hrel
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    rw [congrFun (congrFun hstops args) _] at hs
    cases hs

/-- The code of a constant is sound: a `PUSH` of its word. -/
theorem sound_const (n : Nat) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd (.const n) where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | cons _ _ => cases heval
    | nil =>
      cases heval
      have hd : rest.length + 1 ≤ 1024 := by
        have hd' : 0 + 1 + rest.length ≤ 1024 := hdepth
        omega
      have hP' : PointsAt b.listing before (plainPoints [pushWord (wrap256 n)] ++ []) := by
        rw [List.append_nil]
        exact hP
      exact VerifiedOp.goes (f₀ := f₀)
        (VerifiedOp.const L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
          (wrap256 n) (Nat.mod_lt n (Nat.two_pow_pos 256)) (s := s) (ψ := []) hd (by decide))
        rfl hP' hrel
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of `callvalue` is sound: `CALLVALUE` in a call with the same value. -/
theorem sound_callvalue :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd .callvalue where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | cons _ _ => cases heval
    | nil =>
      cases heval
      have hd : rest.length + 1 ≤ 1024 := by
        have hd' : 0 + 1 + rest.length ≤ 1024 := hdepth
        omega
      have hP' : PointsAt b.listing before (plainPoints [Opcode.callvalue] ++ []) := by
        rw [List.append_nil]
        exact hP
      exact VerifiedOp.goes (f₀ := f₀)
        (VerifiedOp.callvalue L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
          (s := s) (ψ := []) hd (by decide))
        rfl hP' hrel
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of `isZero` is sound: `ISZERO`. -/
theorem sound_isZero :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd .isZero where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | nil => cases heval
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases heval
      | nil =>
        cases heval
        have hd : rest.length + 1 ≤ 1024 := by
          have hd' : 1 + 0 + rest.length ≤ 1024 := hdepth
          omega
        have hP' : PointsAt b.listing before (plainPoints [Opcode.iszero] ++ []) := by
          rw [List.append_nil]
          exact hP
        exact VerifiedOp.goes (f₀ := f₀)
          (VerifiedOp.isZero L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
            (a := wordOf x) (s := s) (ψ := []) hd)
          rfl hP' hrel
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of the read of a slot of a checked layout is sound. -/
theorem sound_sload (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd (.sload k) where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | cons _ _ => cases heval
    | nil =>
      cases heval
      have hd : rest.length + 1 ≤ 1024 := by
        have hd' : 0 + 1 + rest.length ≤ 1024 := hdepth
        omega
      obtain ⟨i⟩ := elem_of_mem hk
      have hP' : PointsAt b.listing before (plainPoints [pushWord k, .sload] ++ []) := by
        rw [List.append_nil]
        exact hP
      obtain ⟨h', hrel', g⟩ := VerifiedOp.goes (f₀ := f₀)
        (VerifiedOp.load L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
          (Layout.Access.slot k i) (Layout.ok_slot hok hk) (s := s) (ψ := []) hd (by decide))
        rfl hP' hrel
      exact ⟨h', hrel'.set_self (EvmEff.slot k), g⟩
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of the write of a slot of a checked layout is sound. -/
theorem sound_sstore (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd (.sstore k) where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
    obtain ⟨fp', heval, rfl⟩ := OpSem.stepOutcome_ok hout
    cases args with
    | nil => cases heval
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases heval
      | nil =>
        cases heval
        have hd : rest.length + 2 ≤ 1024 := by
          have hd' : 1 + 1 + rest.length ≤ 1024 := hdepth
          omega
        obtain ⟨i⟩ := elem_of_mem hk
        have hP' : PointsAt b.listing before (plainPoints [pushWord k, .sstore] ++ []) := by
          rw [List.append_nil]
          exact hP
        exact VerifiedOp.goes (f₀ := f₀)
          (VerifiedOp.store L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never) addr
            (Layout.Access.slot k i) (wordOf x) (Layout.ok_slot hok hk) (s := s) (ψ := []) hd
            (by decide))
          rfl hP' hrel
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    cases OpSem.stepOutcome_stop hout

/-- The code of the read of an array of a checked layout is sound: the bytecode goes to a
revert at an index that is not below the length. -/
theorem sound_aload (hok : L.ok = true) {base len : Nat} (hp : (base, len) ∈ L.arrays) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd (.aload base len) where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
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
          have hP' : PointsAt b.listing before
              (boundTest len (key 0, .word :: ψ) ++
                plainPoints [pushWord base, .add, .sload]) := hP
          have hd : rest.length + 3 ≤ 1024 := by
            have hd' : 1 + 2 + rest.length ≤ 1024 := hdepth
            omega
          obtain ⟨h₁, hrel₁, g₁⟩ := (boundTest_goes (cd := cd) (mem := mem) (addr := addr) hlen
            closed hn hP' hrel hd).1 hi
          obtain ⟨a⟩ := elem_of_mem hp
          obtain ⟨e⟩ := elem_of_mem (Layout.mem_indices.mpr hi)
          have hP₂ : PointsAt b.listing (before ++ boundTest len (key 0, .word :: ψ))
              (plainPoints [pushWord base, .add, .sload] ++ []) := by
            rw [List.append_nil]
            exact hP'.right
          obtain ⟨h₂, hrel₂, g₂⟩ := VerifiedOp.goes (f₀ := f₀)
            (VerifiedOp.loadIndex L cd mem (fun _ => Empty) (fun _ => VerifiedOp.Assn.never)
              addr base len (wordOf x) a e hend hi (rest := rest) (s := s) (ψ := [])
              (by omega) (by decide))
            rfl hP₂ hrel₁
          refine ⟨h₂, (hrel₂.set_self (EvmEff.array base len)).set_exit, ?_⟩
          show Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length ((wordOf x :: rest, mem), h))
            (Chain.start b (before ++ (boundTest len (key 0, .word :: ψ) ++
              plainPoints [pushWord base, .add, .sload])).length
              ((s (EvmEff.array base len) (wordOf x) :: rest, mem), h₂))
          rw [← List.append_assoc]
          exact g₁.trans g₂
        · rw [if_neg hi] at heval'
          cases heval'
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    obtain ⟨hend, hlen⟩ := Layout.ok_array hok hp
    cases args with
    | nil => cases hs
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases hs
      | nil =>
        have hi : len ≤ wordOf x := of_decide_eq_true hs
        have hP' : PointsAt b.listing before
            (boundTest len (key 0, .word :: ψ) ++
              plainPoints [pushWord base, .add, .sload]) := hP
        have hd : rest.length + 3 ≤ 1024 := by
          have hd' : 1 + 2 + rest.length ≤ 1024 := hdepth
          omega
        exact (boundTest_goes (cd := cd) (mem := mem) (addr := addr) hlen closed hn hP' hrel
          hd).2 hi

/-- The code of the write of an array of a checked layout is sound: the bytecode goes to a
revert at an index that is not below the length. -/
theorem sound_astore (hok : L.ok = true) {base len : Nat} (hp : (base, len) ∈ L.arrays) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd (.astore base len) where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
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
            have hP' : PointsAt b.listing before
                (boundTest len (key 0, .word :: .word :: ψ) ++
                  plainPoints [pushWord base, .add, .sstore]) := hP
            have hd : rest.length + 4 ≤ 1024 := by
              have hd' : 2 + 2 + rest.length ≤ 1024 := hdepth
              omega
            obtain ⟨h₁, hrel₁, g₁⟩ := (boundTest_goes (cd := cd) (mem := mem) (addr := addr)
              (rest := wordOf y :: rest) hlen closed hn hP' hrel
              (by simp only [List.length_cons]; omega)).1 hi
            obtain ⟨a⟩ := elem_of_mem hp
            obtain ⟨e⟩ := elem_of_mem (Layout.mem_indices.mpr hi)
            have hP₂ : PointsAt b.listing
                (before ++ boundTest len (key 0, .word :: .word :: ψ))
                (plainPoints [pushWord base, .add, .sstore] ++ []) := by
              rw [List.append_nil]
              exact hP'.right
            obtain ⟨h₂, hrel₂, g₂⟩ := VerifiedOp.goes (f₀ := f₀)
              (VerifiedOp.storeIndex L cd mem (fun _ => Empty)
                (fun _ => VerifiedOp.Assn.never) addr base len (wordOf x) (wordOf y) a e hend hi
                (rest := rest) (s := s) (ψ := []) (by omega) (by decide))
              rfl hP₂ hrel₁
            refine ⟨h₂, hrel₂.set_exit, ?_⟩
            show Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b before.length ((wordOf x :: wordOf y :: rest, mem), h))
              (Chain.start b (before ++ (boundTest len (key 0, .word :: .word :: ψ) ++
                plainPoints [pushWord base, .add, .sstore])).length ((rest, mem), h₂))
            rw [← List.append_assoc]
            exact g₁.trans g₂
          · rw [if_neg hi] at heval'
            cases heval'
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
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
          have hP' : PointsAt b.listing before
              (boundTest len (key 0, .word :: .word :: ψ) ++
                plainPoints [pushWord base, .add, .sstore]) := hP
          have hd' : 2 + 2 + rest.length ≤ 1024 := hdepth
          exact (boundTest_goes (cd := cd) (mem := mem) (addr := addr)
            (rest := wordOf y :: rest) hlen closed hn hP' hrel
            (by simp only [List.length_cons]; omega)).2 hi

/-- The code of `assertNonZero` is sound: a jump over a revert. -/
theorem sound_assertNonZero :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd .assertNonZero where
  ok := by
    intro ψ₁ ψ₂ K b addr before ψ key args outs s s' h rest mem closed hn hP hout hrel hdepth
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
          have hP' : PointsAt b.listing before
              (.jump .iftrue (key 0, ψ) ::
                (plainPoints [.push0, .push0, .revert] ++ [.label (key 0, ψ)])) := hP
          obtain ⟨afterℓ, hsplit⟩ := hP'.tail.right.head
          have hd' : 1 + 1 + rest.length ≤ 1024 := hdepth
          have hgo := hP'.goes_iftrue_taken (addr := addr) (cd := cd) (st := rest) (mem := mem)
            (h := h) closed hn hsplit hx (by omega)
          have hlist : before ++ [Point.jump EvmJump.iftrue (key 0, ψ)] ++
              plainPoints [.push0, .push0, .revert] ++ [Point.label (key 0, ψ)] =
                before ++ evmOpCode.code EvmOp.assertNonZero ψ key := by
            simp only [evmOpCode, plainPoints, List.map, List.append_assoc, List.cons_append,
              List.nil_append]
          rw [hlist] at hgo
          exact ⟨h, hrel.set_exit, hgo⟩
  stop := by
    intro ψ₁ ψ₂ K b addr before ψ key args s h rest mem closed hn hP hout hrel hdepth
    have hs := OpSem.stepOutcome_stop hout
    cases args with
    | nil => cases hs
    | cons x rest₁ =>
      cases rest₁ with
      | cons _ _ => cases hs
      | nil =>
        have hx : wordOf x = 0 := of_decide_eq_true hs
        have hP' : PointsAt b.listing before
            (.jump .iftrue (key 0, ψ) ::
              (plainPoints [.push0, .push0, .revert] ++ [.label (key 0, ψ)])) := hP
        have hd' : 1 + 1 + rest.length ≤ 1024 := hdepth
        show Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length ((wordOf x :: rest, mem), h))
          (.inl (.inl (.inl Halt.stop)))
        rw [hx]
        have g₁ := hP'.goes_iftrue_skipped (addr := addr) (cd := cd) (st := rest) (mem := mem)
          (h := h) (by omega)
        have g₂ := VerifiedOp.stops (f₀ := f₀)
          (VerifiedOp.fail L cd mem VerifiedOp.Reverts (fun _ => VerifiedOp.Assn.never) addr
            Identity.refl (rest := rest) (s := s) (ψ := []) [] (by omega) (by decide))
          rfl hP'.tail hrel
        exact g₁.trans g₂

/-- The code of each operation of `evmSig` that a checked layout covers is sound, for the
layout with a frame. -/
theorem evmOpCode_sound (hok : L.ok = true) (cd : CallData) {o : EvmOp}
    (hcov : L.covers o = true) :
    evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd o := by
  cases o with
  | const n => exact sound_const n
  | add =>
    exact sound_binary (o := .add) (op := .add) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | sub =>
    exact sound_binary (o := .sub) (op := .sub) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | mul =>
    exact sound_binary (o := .mul) (op := .mul) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | div =>
    exact sound_binary (o := .div) (op := .div) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | mod =>
    exact sound_binary (o := .mod) (op := .mod) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | eq =>
    exact sound_binary (o := .eq) (op := .eq) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | lt =>
    exact sound_binary (o := .lt) (op := .lt) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
  | gt =>
    exact sound_binary (o := .gt) (op := .gt) rfl rfl rfl rfl .refl (fun _ _ _ _ => .refl) rfl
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
  {addr : EvmLabel → Nat} {code : List Opcode} {cd : CallData} {f₀ : Heap Nat Nat}

/-- The code of the operation of each box of a diagram that a checked layout covers is
sound, for the layout with each frame. -/
theorem evmOpCode_sound_boxes (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (cd : CallData) : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o →
      evmOpCode.Sound (evmOpSem cd.callvalue) wordOf (L.Framed f₀) cd o := by
  intro bspec hmem o hkind
  have h := List.all_eq_true.mp hcov bspec hmem
  rw [hkind] at h
  exact evmOpCode_sound hok cd h

/-- Semantic preservation of the lowering of a diagram of `evmSig` at a placed listing, for a
run to the exit. -/
theorem evmLower_runs_placed (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hP : Placed addr code pre l)
    {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : L.Rel s σ) :
    ∃ σ', L.Rel s' σ' ∧ (∀ k, ¬ L.Owns k → σ' k = σ k) ∧
      Machine.Goes cd code ⟨pcAfter addr pre, inVals.map wordOf, mem, σ⟩
        ⟨pcAfter addr (pre ++ l), outVals.map wordOf, mem, σ'⟩ := by
  obtain ⟨f₀, hfr⟩ := Layout.holds_of_rel hok hrel
  obtain ⟨h', σ', hT', hfr', hgo⟩ := lowerDiagram_runs_placed (mem := mem) hl hP
    evmAsBool_wordOf (evmOpSem_outArity cd.callvalue)
    (evmOpCode_sound_boxes (f₀ := f₀) hok hcov cd) hin hruns (Heap.total_total σ) hfr
  exact ⟨σ', Layout.rel_of_holds hfr' hT',
    Layout.frame_of_holds hfr (Heap.total_total σ) hfr' hT', hgo⟩

/-- Semantic preservation of the lowering of a diagram of `evmSig` at a placed listing, for a
run that stops. -/
theorem evmLower_stops_placed (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l) (hP : Placed addr code pre l)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd code ⟨pcAfter addr pre, inVals.map wordOf, mem, σ⟩ g none := by
  obtain ⟨f₀, hfr⟩ := Layout.holds_of_rel hok hrel
  exact lowerDiagram_stops_placed (mem := mem) hl hP evmAsBool_wordOf
    (evmOpSem_outArity cd.callvalue) (evmOpCode_sound_boxes (f₀ := f₀) hok hcov cd) hin hstops
    (Heap.total_total σ) hfr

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
        ⟨(assembleAt addr (pre ++ l)).length, outVals.map wordOf, mem, σ'⟩ :=
  evmLower_runs_placed hok hcov hl (placed_of_labelsAt post hlabels hsize) hin hruns hrel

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
  evmLower_stops_placed hok hcov hl (placed_of_labelsAt post hlabels hsize) hin hstops hrel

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
        ⟨(assemble l).length, outVals.map wordOf, mem, σ'⟩ :=
  evmLower_runs_placed hok hcov hl (placed_assemble hl) hin hruns hrel

/-- Semantic preservation of the lowering of a diagram of `evmSig` for the program
`assemble l`, for a run that stops. -/
theorem evmLower_stops_assemble (hok : L.ok = true) (hcov : L.coversDiagram w = true)
    (hl : lowerDiagram evmOpCode w = some l)
    {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s) (hrel : L.Rel s σ) :
    ∃ g, Machine.Ends cd (assemble l) ⟨0, inVals.map wordOf, mem, σ⟩ g none :=
  evmLower_stops_placed hok hcov hl (placed_assemble hl) hin hstops hrel

end EvmTheorems

end Sonatina
