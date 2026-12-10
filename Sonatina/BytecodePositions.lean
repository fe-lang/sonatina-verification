import Sonatina.ChainPositions
import Sonatina.VerifiedBytecode
import Sonatina.EvmTarget
import Prelude.Eq

/-!
# The steps of a bytecode by the code points of its listing

The loop over the positions of a bytecode (`Sonatina.ChainPositions`) has one step for each
entry of a typed code point. This module states these steps on the listing of the bytecode:
the response of a typed code point is a function of its code point with no type
(`Code.response_plain`, `Code.response_jump`, `Code.response_ret`, `Code.response_label`), so
the step at the start of the point `n` is a function of the point `n` of the listing.

`Bytecode.Goes addr sem b o o'` says that the outcome `o'` is the outcome `o` after some steps
of `b`. For a listing `before ++ p :: after` of `b`, from the start of the point `p`:

- `Bytecode.goes_next`: a point that goes to its end is followed by the start of the next
  point (`goes_plain`, `goes_label`, `goes_jump_skipped`);
- `Bytecode.goes_stop`: a point that stops gives the stop (`goes_plain_stop`,
  `goes_jump_stop`);
- `Bytecode.goes_jump`: a point that leaves to a label is followed by the start of the point
  after the binder of the label, in a bytecode with no import that binds no label two times
  (`goes_jump_taken`, `goes_ret`).

A response after some steps from the start of a bytecode is the response of a run of the
bytecode (`Bytecode.Goes.runs`, from `Chain.toChain`). The start of the code point after the
last one is the end of the bytecode (`Bytecode.start_length`).

`VerifiedBytecode.goes_straight` is the statement for verified bytecode of instructions with no
label, as a part of the listing of `b`: from a state with its first condition, `b` goes through
the instructions to a state with its last condition, or `b` stops with a stop that has the
condition of a stop.

References: Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over interfaces of labels. Aberlé,
"Compositional Program Verification with Polynomial Functors in Dependent Type Theory",
arXiv:2604.01303, 2026, for verified code as a pair of a plain part and its verification.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

variable {L St E : Type} {T : Target} {stackOf : L → List T.Entry}

/-! ### The response of a typed code point from its code point -/

section Response

variable (addr : L → Nat) (sem : T.Semantics St E) {ψ₁ ψ₂ : List T.Entry} {K : Intf L}

/-- The binder of a label goes to its end with the state of the entry. -/
theorem Code.response_label {c : Code T stackOf ψ₁ ψ₂ K} {ℓ : L} (h : c.point = .label ℓ)
    (a : K.Entry × St) : c.response addr sem a = .inr (none, a.2) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px <;> cases h
  | label _ _ _ _ => rfl

/-- The response of an instruction with no label follows its step: the next state at its end,
or its stop. -/
theorem Code.response_plain {c : Code T stackOf ψ₁ ψ₂ K} {p : T.Plain}
    (h : c.point = .plain p) (a : K.Entry × St) :
    (∀ s', sem.plain p a.2 = .inr (none, s') → c.response addr sem a = .inr (none, s')) ∧
      (∀ stop, sem.plain p a.2 = .inl stop → c.response addr sem a = .inl stop) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain p' _ own =>
      cases h
      constructor
      · intro s' hs
        show plainResponse addr sem [] own (sem.plain p a.2) = _
        rw [hs]
        rfl
      · intro stop hs
        show plainResponse addr sem [] own (sem.plain p a.2) = _
        rw [hs]
        rfl
    | jump _ _ _ _ => cases h
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- An instruction with no label and no reference whose step leaves to an address has no label
at the address: its response is the stop `sem.stuck`. -/
theorem Code.response_plain_leave {c : Code T stackOf ψ₁ ψ₂ K} {p : T.Plain}
    (h : c.point = .plain p) (a : K.Entry × St) {t : Nat} {s' : St}
    (hs : sem.plain p a.2 = .inr (some t, s')) : c.response addr sem a = .inl sem.stuck := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain p' _ own =>
      cases h
      show plainResponse addr sem [] own (sem.plain p a.2) = _
      rw [hs]
      rfl
    | jump _ _ _ _ => cases h
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- The response of an instruction with a reference follows its step: the reference at a jump,
the next state at its end, or its stop. -/
theorem Code.response_jump {c : Code T stackOf ψ₁ ψ₂ K} {j : T.Jump} {ℓ : L}
    (h : c.point = .jump j ℓ) (a : K.Entry × St) :
    (∀ s', sem.jump j (addr ℓ) a.2 = .inr (true, s') →
        ∃ q : Elem ℓ K.imp, c.response addr sem a = .inr (some ⟨ℓ, q⟩, s')) ∧
      (∀ s', sem.jump j (addr ℓ) a.2 = .inr (false, s') →
        c.response addr sem a = .inr (none, s')) ∧
      (∀ stop, sem.jump j (addr ℓ) a.2 = .inl stop → c.response addr sem a = .inl stop) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain _ _ _ => cases h
    | jump j' ℓ' _ own =>
      cases h
      refine ⟨?_, ?_, ?_⟩
      · intro s' hs
        refine ⟨Identity.transport (Elem ℓ) own.symm .here, ?_⟩
        show jumpResponse (Identity.transport (Elem ℓ) own.symm .here)
          (sem.jump j (addr ℓ) a.2) = _
        rw [hs]
        rfl
      · intro s' hs
        show jumpResponse (Identity.transport (Elem ℓ) own.symm .here)
          (sem.jump j (addr ℓ) a.2) = _
        rw [hs]
        rfl
      · intro stop hs
        show jumpResponse (Identity.transport (Elem ℓ) own.symm .here)
          (sem.jump j (addr ℓ) a.2) = _
        rw [hs]
        rfl
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- The response of a return point follows its step: the first reference at the address that
the step leaves to, or its stop. -/
theorem Code.response_ret {c : Code T stackOf ψ₁ ψ₂ K} {p : T.Plain} {ℓs : List L}
    (h : c.point = .ret p ℓs) (a : K.Entry × St) :
    (∀ t s' x, sem.plain p a.2 = .inr (some t, s') → firstAt addr t ℓs = some x →
        ∃ q : Elem x.1 K.imp, c.response addr sem a = .inr (some ⟨x.1, q⟩, s')) ∧
      (∀ stop, sem.plain p a.2 = .inl stop → c.response addr sem a = .inl stop) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain _ _ _ => cases h
    | jump _ _ _ _ => cases h
    | ret p' ℓs' _ own =>
      cases h
      constructor
      · intro t s' x hs hx
        refine ⟨Identity.transport (Elem x.1) own.symm x.2, ?_⟩
        show plainResponse addr sem ℓs own (sem.plain p a.2) = _
        rw [hs]
        show leaveTo sem ℓs own s' (firstAt addr t ℓs) = _
        rw [hx]
        rfl
      · intro stop hs
        show plainResponse addr sem ℓs own (sem.plain p a.2) = _
        rw [hs]
        rfl
  | label _ _ _ _ => cases h

/-- A typed code point with an entry at a binder of `ℓ` is the binder of `ℓ`. -/
theorem Code.point_of_isBinder {c : Code T stackOf ψ₁ ψ₂ K} {ℓ : L} :
    (e : K.Entry) → e.IsBinder ℓ → c.point = .label ℓ
  | none, h => h.elim
  | some ⟨ℓ', k⟩, h => by
    cases c with
    | instr i => exact ((Identity.transport (Elem ℓ') i.noExp k).ofNil : Empty).elim
    | label ℓ'' _ _ ex =>
      have h₁ : ℓ' = ℓ'' := (singleElem (Identity.transport (Elem ℓ') ex.px k)).toEq
      have h₂ : ℓ' = ℓ := h.toEq
      show Point.label ℓ'' = Point.label ℓ
      rw [← h₁, h₂]

end Response

/-! ### The binder of a label in a listing -/

/-- A listing that binds no label two times has one code point that binds a label. -/
theorem label_split_unique {ℓ : L} : ∀ {a a' c c' : List (Point T L)},
    (binders (a ++ .label ℓ :: c)).Nodup → a ++ .label ℓ :: c = a' ++ .label ℓ :: c' → a = a'
  | [], [], _, _, _, _ => rfl
  | [], q :: a', c, c', hn, h => by
    injection h with hq hc
    subst hq hc
    have hmem : ℓ ∈ binders (a' ++ Point.label ℓ :: c') := mem_binders_label a' ℓ c'
    exact absurd hmem (List.nodup_cons.mp hn).1
  | q :: a, [], c, c', hn, h => by
    injection h with hq hc
    subst hq
    have hmem : ℓ ∈ binders (a ++ Point.label ℓ :: c) := mem_binders_label a ℓ c
    exact absurd hmem (List.nodup_cons.mp hn).1
  | q :: a, q' :: a', c, c', hn, h => by
    injection h with hq ht
    subst hq
    have hn' : (binders (a ++ Point.label ℓ :: c)).Nodup := by
      cases q with
      | plain _ => exact hn
      | jump _ _ => exact hn
      | ret _ _ => exact hn
      | label _ => exact (List.nodup_cons.mp hn).2
    rw [label_split_unique hn' ht]

namespace Bytecode

variable (addr : L → Nat) (sem : T.Semantics St E) {ψ₁ ψ₂ : List T.Entry} {K : Intf L}

/-! ### Outcomes after some steps -/

/-- The outcome `o'` is the outcome `o` after some steps of the bytecode. -/
def Goes (b : Bytecode T stackOf ψ₁ ψ₂ K) (o o' : Fragment.Out St E K (Chain.Pos b)) : Prop :=
  ∃ n, Chain.iter (fun c => Code.response addr sem c) b n o = o'

variable {addr sem}

/-- A response has no step. -/
theorem iter_response (b : Bytecode T stackOf ψ₁ ψ₂ K) (r : Response St E K) : ∀ n : Nat,
    Chain.iter (fun c => Code.response addr sem c) b n (.inl r) = .inl r
  | 0 => rfl
  | _ + 1 => rfl

/-- The outcome after `n + m` steps is the outcome after `m` steps from the outcome after `n`
steps. -/
theorem iter_add (b : Bytecode T stackOf ψ₁ ψ₂ K) : ∀ (n m : Nat)
    (o : Fragment.Out St E K (Chain.Pos b)),
    Chain.iter (fun c => Code.response addr sem c) b (n + m) o =
      Chain.iter (fun c => Code.response addr sem c) b m
        (Chain.iter (fun c => Code.response addr sem c) b n o)
  | 0, m, o => by
    rw [Nat.zero_add]
    rfl
  | n + 1, m, .inl r => by
    rw [iter_response, iter_response, iter_response]
  | n + 1, m, .inr x => by
    rw [Nat.add_right_comm]
    exact iter_add b n m _

theorem Goes.refl {b : Bytecode T stackOf ψ₁ ψ₂ K} (o : Fragment.Out St E K (Chain.Pos b)) :
    Goes addr sem b o o :=
  ⟨0, rfl⟩

theorem Goes.trans {b : Bytecode T stackOf ψ₁ ψ₂ K} {o₁ o₂ o₃ : Fragment.Out St E K (Chain.Pos b)}
    (h₁ : Goes addr sem b o₁ o₂) (h₂ : Goes addr sem b o₂ o₃) : Goes addr sem b o₁ o₃ := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, by rw [iter_add, hn, hm]⟩

/-- A response after some steps from the start of a bytecode is the response of a run of the
bytecode from its start. -/
theorem Goes.runs {b : Bytecode T stackOf ψ₁ ψ₂ K} {s : St} {r : Response St E K}
    (h : Goes addr sem b (Chain.start b 0 s) (.inl r)) :
    Nonempty (Bytecode.runs addr sem b (none, s) r) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨Chain.runOfIter (fun c => Code.response addr sem c) b n s r (Identity.ofEq hn)⟩

/-! ### The position of a code point of the listing -/

/-- The start of a code point of the listing is a position, with the number of the point, and
it has each condition that each typed form of the point has at its start. -/
theorem at_of_listing
    (A : {ψ ψ' : List T.Entry} → {K : Intf L} → Code T stackOf ψ ψ' K → K.Entry → Type)
    {p : Point T L}
    (hA : ∀ {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K), c.point = p →
      Nonempty (A c none)) :
    ∀ {ψ₁ ψ₂ : List T.Entry} {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ₂ K)
      (before after : List (Point T L)), b.listing = before ++ p :: after →
      ∃ pos, Chain.posAt b before.length = some pos ∧ Chain.index b pos = before.length ∧
        Nonempty (Chain.At A b pos)
  | _, _, _, .nil _, before, after, h => by
    cases before <;> cases h
  | _, _, _, .cons c _ b, [], after, h => by
    have hp : c.point = p := by
      injection h
    obtain ⟨a⟩ := hA c hp
    exact ⟨Sum.inl none, rfl, rfl, ⟨a⟩⟩
  | _, _, _, .cons c _ b, q :: before, after, h => by
    have ht : Bytecode.listing b = before ++ p :: after := by
      injection h
    obtain ⟨pos, hpos, hidx, ⟨a⟩⟩ := at_of_listing A hA b before after ht
    refine ⟨Sum.inr pos, ?_, ?_, ⟨a⟩⟩
    · show (Chain.posAt b before.length).map Sum.inr = some (Sum.inr pos)
      rw [hpos]
      rfl
    · show Chain.index b pos + 1 = before.length + 1
      rw [hidx]

/-- A position of the first point or of the rest at a binder of `ℓ` is at a binder of `ℓ` in
the listing. -/
private theorem listing_of_atLabel_cons {ℓ : L} {ψ : List T.Entry} {K₁ K₂ : Intf L}
    (c : Code T stackOf ψ₁ ψ K₁) (σ : Comp K₁ K₂ K) (b : Bytecode T stackOf ψ ψ₂ K₂)
    (ih : ∀ p : Chain.Pos b, Chain.AtLabel ℓ b p →
      ∃ before after, b.listing = before ++ .label ℓ :: after ∧
        Chain.index b p = before.length) :
    ∀ pos : Joined.Pos K₁ (Chain.Pos b),
      Joined.At (Intf.Entry.IsBinder ℓ) (Chain.AtLabel ℓ b) pos →
      ∃ before after, Bytecode.listing (IStar.cons c σ b) = before ++ .label ℓ :: after ∧
        Joined.index (Chain.index b) pos = before.length
  | .inl e, h =>
    ⟨[], b.listing, congrArg (· :: b.listing) (Code.point_of_isBinder e h), rfl⟩
  | .inr p, h => by
    obtain ⟨before, after, hl, hi⟩ := ih p h
    exact ⟨c.point :: before, after, congrArg (c.point :: ·) hl, congrArg (· + 1) hi⟩

/-- A position at a binder of `ℓ` is at the code point of the listing that binds `ℓ`. -/
theorem listing_of_atLabel {ℓ : L} : ∀ {ψ₁ ψ₂ : List T.Entry} {K : Intf L}
    (b : Bytecode T stackOf ψ₁ ψ₂ K) (pos : Chain.Pos b), Chain.AtLabel ℓ b pos →
    ∃ before after, b.listing = before ++ .label ℓ :: after ∧
      Chain.index b pos = before.length
  | _, _, _, .nil _, pos, _ => nomatch pos
  | _, _, _, .cons c σ b, pos, h =>
    listing_of_atLabel_cons c σ b (fun p hp => listing_of_atLabel b p hp) pos h

/-! ### The steps at a code point of the listing -/

variable {b : Bytecode T stackOf ψ₁ ψ₂ K} {before after : List (Point T L)} {p : Point T L}
  {s s' : St}

/-- From the start of a code point that goes to its end, the bytecode goes to the start of the
next code point. -/
theorem goes_next (hl : b.listing = before ++ p :: after)
    (hp : ∀ {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K), c.point = p →
      c.response addr sem (none, s) = .inr (none, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s') := by
  obtain ⟨pos, hpos, hidx, ⟨a⟩⟩ := at_of_listing
    (A := fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry) =>
      c.response addr sem (e, s) ≡ .inr (none, s'))
    (fun c hc => ⟨Identity.ofEq (hp c hc)⟩) b before after hl
  have hstep := (Chain.fallStep (fun c => Code.response addr sem c) b pos a).toEq
  refine ⟨1, ?_⟩
  show Chain.iter _ b 1 (Fragment.Out.ofPos (Chain.posAt b before.length) s) = _
  rw [hpos]
  show Chain.step _ b (pos, s) = _
  rw [hstep, hidx]

/-- From the start of a code point that stops, the bytecode stops. -/
theorem goes_stop {stop : E} (hl : b.listing = before ++ p :: after)
    (hp : ∀ {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K), c.point = p →
      c.response addr sem (none, s) = .inl stop) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)) := by
  obtain ⟨pos, hpos, _, ⟨a⟩⟩ := at_of_listing
    (A := fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry) =>
      c.response addr sem (e, s) ≡ .inl stop)
    (fun c hc => ⟨Identity.ofEq (hp c hc)⟩) b before after hl
  have hstep := (Chain.stopStep (fun c => Code.response addr sem c) b pos a).toEq
  refine ⟨1, ?_⟩
  show Chain.iter _ b 1 (Fragment.Out.ofPos (Chain.posAt b before.length) s) = _
  rw [hpos]
  show Chain.step _ b (pos, s) = _
  rw [hstep]

/-- From a position at a binder of `ℓ`, the bytecode goes to the start of the code point after
the binder. -/
theorem goes_binder {ℓ : L} (hn : (binders b.listing).Nodup) {a c : List (Point T L)}
    (hℓ : b.listing = a ++ .label ℓ :: c) (pos : Chain.Pos b) (hat : Chain.AtLabel ℓ b pos) :
    Goes addr sem b (.inr (pos, s)) (Chain.start b (a.length + 1) s) := by
  obtain ⟨a', c', hl', hidx⟩ := listing_of_atLabel b pos hat
  have ha : a' = a := by
    rw [hl'] at hn
    exact label_split_unique hn (hl'.symm.trans hℓ)
  subst ha
  have hfall : Chain.Falls (fun c => Code.response addr sem c) s s b pos :=
    Chain.At.map
      (fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry)
          (h : e.IsBinder ℓ) =>
        Identity.ofEq (Code.response_label addr sem (Code.point_of_isBinder e h) (e, s)))
      b pos hat
  have hstep := (Chain.fallStep (fun c => Code.response addr sem c) b pos hfall).toEq
  refine ⟨1, ?_⟩
  show Chain.step _ b (pos, s) = _
  rw [hstep, hidx]

/-- From the start of a code point that leaves to the label `ℓ`, a bytecode with no import
that binds no label two times goes to the start of the code point after the binder of `ℓ`. -/
theorem goes_jump {ℓ : L} (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {a c : List (Point T L)} (hl : b.listing = before ++ p :: after)
    (hℓ : b.listing = a ++ .label ℓ :: c)
    (hp : ∀ {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K), c.point = p →
      ∃ q : Elem ℓ K.imp, c.response addr sem (none, s) = .inr (some ⟨ℓ, q⟩, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (a.length + 1) s') := by
  obtain ⟨pos, hpos, _, ⟨j⟩⟩ := at_of_listing
    (A := fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry) =>
      (q : Elem ℓ K.imp) × (c.response addr sem (e, s) ≡ .inr (some ⟨ℓ, q⟩, s')))
    (fun c hc => by
      obtain ⟨q, hq⟩ := hp c hc
      exact ⟨⟨q, Identity.ofEq hq⟩⟩) b before after hl
  have landed := Chain.jumpLanded (fun c => Code.response addr sem c) b pos j
  have hfirst : Goes addr sem b (Chain.start b before.length s)
      (Chain.step (fun c => Code.response addr sem c) b (pos, s)) := by
    refine ⟨1, ?_⟩
    show Chain.iter _ b 1 (Fragment.Out.ofPos (Chain.posAt b before.length) s) = _
    rw [hpos]
    rfl
  refine hfirst.trans ?_
  generalize Chain.step (fun c => Code.response addr sem c) b (pos, s) = o at landed
  match o, landed with
  | .inr (pos', s''), (hat, hs) =>
    cases hs.toEq
    exact goes_binder hn hℓ pos' hat
  | .inl (.inr (some ⟨ℓ', q⟩, _)), _ =>
    exact ((closed ▸ q : Elem ℓ' []).ofNil : Empty).elim
  | .inl (.inr (none, _)), h => exact h.elim
  | .inl (.inl _), h => exact h.elim

/-- An instruction with no label whose step has a next state at its end. -/
theorem goes_plain {o : T.Plain} (hl : b.listing = before ++ .plain o :: after)
    (hs : sem.plain o s = .inr (none, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s') :=
  goes_next hl fun _ hc => (Code.response_plain addr sem hc (none, s)).1 s' hs

/-- An instruction with no label whose step stops. -/
theorem goes_plain_stop {o : T.Plain} {stop : E} (hl : b.listing = before ++ .plain o :: after)
    (hs : sem.plain o s = .inl stop) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)) :=
  goes_stop hl fun _ hc => (Code.response_plain addr sem hc (none, s)).2 stop hs

/-- The binder of a label goes to the next code point with the same state. -/
theorem goes_label {ℓ : L} (hl : b.listing = before ++ .label ℓ :: after) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s) :=
  goes_next hl fun _ hc => Code.response_label addr sem hc (none, s)

/-- An instruction with a reference whose step jumps. -/
theorem goes_jump_taken {j : T.Jump} {ℓ : L} (closed : K.imp = [])
    (hn : (binders b.listing).Nodup) {a c : List (Point T L)}
    (hl : b.listing = before ++ .jump j ℓ :: after) (hℓ : b.listing = a ++ .label ℓ :: c)
    (hs : sem.jump j (addr ℓ) s = .inr (true, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (a.length + 1) s') :=
  goes_jump closed hn hl hℓ fun _ hc => (Code.response_jump addr sem hc (none, s)).1 s' hs

/-- An instruction with a reference whose step does not jump. -/
theorem goes_jump_skipped {j : T.Jump} {ℓ : L} (hl : b.listing = before ++ .jump j ℓ :: after)
    (hs : sem.jump j (addr ℓ) s = .inr (false, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s') :=
  goes_next hl fun _ hc => (Code.response_jump addr sem hc (none, s)).2.1 s' hs

/-- An instruction with a reference whose step stops. -/
theorem goes_jump_stop {j : T.Jump} {ℓ : L} {stop : E}
    (hl : b.listing = before ++ .jump j ℓ :: after) (hs : sem.jump j (addr ℓ) s = .inl stop) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)) :=
  goes_stop hl fun _ hc => (Code.response_jump addr sem hc (none, s)).2.2 stop hs

/-- A return point whose step leaves to the address of its reference `ℓ`, the first reference
at this address. -/
theorem goes_ret {o : T.Plain} {ℓs : List L} {t : Nat} {x : LabelIn ℓs} (closed : K.imp = [])
    (hn : (binders b.listing).Nodup) {a c : List (Point T L)}
    (hl : b.listing = before ++ .ret o ℓs :: after) (hℓ : b.listing = a ++ .label x.1 :: c)
    (hs : sem.plain o s = .inr (some t, s')) (hx : firstAt addr t ℓs = some x) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (a.length + 1) s') :=
  goes_jump closed hn hl hℓ fun _ hc => (Code.response_ret addr sem hc (none, s)).1 t s' x hs hx

/-- An instruction with no label whose step leaves to an address: the bytecode stops with
`sem.stuck`. -/
theorem goes_plain_stuck {o : T.Plain} {t : Nat} (hl : b.listing = before ++ .plain o :: after)
    (hs : sem.plain o s = .inr (some t, s')) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl sem.stuck)) :=
  goes_stop hl fun _ hc => Code.response_plain_leave addr sem hc (none, s) hs

/-- A bytecode has no code point at the number of its code points. -/
theorem posAt_length : ∀ {ψ₁ ψ₂ : List T.Entry} {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ₂ K),
    Chain.posAt b (Bytecode.listing b).length = none
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ _ b => by
    show (Chain.posAt b (Bytecode.listing b).length).map Sum.inr = none
    rw [posAt_length b]
    rfl

/-- The start of the code point after the last one is the end of the bytecode. -/
theorem start_length (b : Bytecode T stackOf ψ₁ ψ₂ K) (s : St) :
    Chain.start (E := E) b (Bytecode.listing b).length s = .inl (.inr (none, s)) := by
  show Fragment.Out.ofPos (Chain.posAt b (Bytecode.listing b).length) s = _
  rw [posAt_length b]
  rfl

/-! ### The steps of verified bytecode -/

section Verified

variable {A : Type} {holds : A → St → Type} {specOf : L → A} {Stop : E → Type}

/-- The condition at the step of the instruction of a verified code point with no label, from a
state with the condition of the point. -/
theorem _root_.Sonatina.VerifiedPoint.plainPost {i j : List T.Entry × A} {K₀ : Intf L}
    (x : VerifiedPoint stackOf addr sem holds specOf Stop i j K₀) {o : T.Plain}
    (hx : x.code.point = .plain o) {s : St} (pre : holds i.2 s) :
    Nonempty (VerifiedPoint.PlainPost holds Stop sem.stuck j.2 (sem.plain o s)) := by
  have h := x.ok (none, s) pre
  cases hs : sem.plain o s with
  | inl stop =>
    rw [(Code.response_plain addr sem hx (none, s)).2 stop hs] at h
    exact ⟨h⟩
  | inr y =>
    obtain ⟨t, s₁⟩ := y
    cases t with
    | none =>
      rw [(Code.response_plain addr sem hx (none, s)).1 s₁ hs] at h
      exact ⟨h⟩
    | some t =>
      rw [Code.response_plain_leave addr sem hx (none, s) hs] at h
      exact ⟨h⟩

/-- Verified bytecode of the instructions `c` with no label, in the bytecode `b` after the code
points `before`. From a state with the first condition, `b` goes through the instructions to a
state with the last condition, or `b` stops with a stop that has the condition `Stop`. -/
theorem _root_.Sonatina.VerifiedBytecode.goes_straight :
    ∀ {i k : List T.Entry × A} {K₀ : Intf L}
      (v : VerifiedBytecode stackOf addr sem holds specOf Stop i k K₀) (c : List T.Plain),
      (VerifiedBytecode.plain v).listing = c.map Point.plain →
      ∀ (before after : List (Point T L)), b.listing = before ++ c.map Point.plain ++ after →
      ∀ (s : St), holds i.2 s →
        (∃ s', Nonempty (holds k.2 s') ∧ Goes addr sem b (Chain.start b before.length s)
          (Chain.start b (before.length + c.length) s')) ∨
        (∃ stop, Nonempty (Stop stop) ∧
          Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)))
  | _, _, _, .nil _, c, hv, before, after, _, s, pre => by
    cases c with
    | nil => exact .inl ⟨s, ⟨pre⟩, Goes.refl _⟩
    | cons _ _ =>
      have hv' : ([] : List (Point T L)) = _ := hv
      cases hv'
  | _, _, _, .cons x _ v, c, hv, before, after, hl, s, pre => by
    cases c with
    | nil =>
      have hv' : x.code.point :: (VerifiedBytecode.plain v).listing = [] := hv
      cases hv'
    | cons o c =>
      have hv' : x.code.point :: (VerifiedBytecode.plain v).listing =
          .plain o :: c.map Point.plain := hv
      have hx : x.code.point = .plain o := (List.cons.inj hv').1
      have hl₀ : b.listing = before ++ .plain o :: (c.map Point.plain ++ after) := by
        simpa only [List.map_cons, List.cons_append, List.append_assoc] using hl
      have hl₁ : b.listing = (before ++ [.plain o]) ++ c.map Point.plain ++ after := by
        simpa only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append]
          using hl
      obtain ⟨post⟩ := VerifiedPoint.plainPost x hx pre
      cases hs : sem.plain o s with
      | inl stop =>
        rw [hs] at post
        exact .inr ⟨stop, ⟨post⟩, goes_plain_stop hl₀ hs⟩
      | inr y =>
        obtain ⟨t, s₁⟩ := y
        cases t with
        | none =>
          rw [hs] at post
          have g := goes_plain (addr := addr) hl₀ hs
          rcases VerifiedBytecode.goes_straight v c (List.cons.inj hv').2
            (before ++ [.plain o]) after hl₁ s₁ post with ⟨s', hq, g'⟩ | ⟨stop, hq, g'⟩
          · refine .inl ⟨s', hq, ?_⟩
            rw [List.length_append, List.length_singleton] at g'
            rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
            exact g.trans g'
          · rw [List.length_append, List.length_singleton] at g'
            exact .inr ⟨stop, hq, g.trans g'⟩
        | some t =>
          rw [hs] at post
          exact .inr ⟨sem.stuck, ⟨post⟩, goes_plain_stuck hl₀ hs⟩

end Verified

end Bytecode

end Sonatina
