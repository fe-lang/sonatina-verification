import Sonatina.ChainPositions
import Sonatina.VerifiedBytecode
import Sonatina.ListNat

/-!
# The steps of a bytecode by the code points of its listing

The loop over the positions of a bytecode (`Sonatina.ChainPositions`) has one step for each
entry of a typed code point. This module states these steps on the listing of the bytecode:
the response of a typed code point is a function of its code point with no type
(`Code.response_plain`, `Code.response_jump`, `Code.response_ret`, `Code.response_label`), so
the step at the start of the point `n` is a function of the point `n` of the listing.

`Chain.advance` is one step from an outcome, as the body of a loop: a response is the result,
and a position with a state continues with the outcome of its step. A run of its loop from the
start of a chain is a run of the chain (`Chain.runOfLoop`, from `Chain.toChain`).

`Bytecode.Goes addr sem b o o'` is the type of the paths of steps of `b` from the outcome `o`
to the outcome `o'`: the paths of continue steps of `Chain.advance` (`Prelude.Steps`). A path
is data: `Goes.refl`, `Goes.trans`, and `Goes.single` build it, a path to a response is a run
of the loop (`Goes.loop`), a run of the loop to a response gives a path (`Goes.ofLoop`), and a
path from the start of a bytecode to a response is a run of the bytecode (`Goes.runs`).

`PointsAt l before frag` says that the code points `frag` are the code points of the listing
`l` after the code points `before`. A statement about a part of a listing has the code points
after the part under an existential quantifier. The position of a code point is the value of a
recursion on the bytecode and on the code points before the point, with the number
`before.length` (`Bytecode.at_of_listing`). For a code point `p` of the listing of `b` after
the code points `before`, from the start of `p`:

- `Bytecode.goes_next`: a point that goes to its end is followed by the start of the next
  point (`goes_plain`, `goes_label`, `goes_jump_skipped`);
- `Bytecode.goes_stop`: a point that stops gives the stop (`goes_plain_stop`,
  `goes_jump_stop`, `goes_plain_stuck`);
- `Bytecode.goes_jump`: a point that leaves to a label is followed by the start of the point
  after the binder of the label, in a bytecode with no import that binds no label two times
  (`goes_jump_taken`, `goes_ret`).

The start of the code point after the last one is the end of the bytecode
(`Bytecode.start_length`).

`VerifiedBytecode.goes_straight` is the statement for verified bytecode of instructions with no
label, as a part of the listing of `b`: from a state with its first condition, `b` goes through
the instructions to a state with its last condition, or `b` stops with a stop that has the
condition of a stop. The state or the stop, the evidence of its condition, and the path are
data.

References: Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over interfaces of labels. Aberlé,
"Compositional Program Verification with Polynomial Functors in Dependent Type Theory",
arXiv:2604.01303, 2026, for verified code as a pair of a plain part and its verification.
Bloom, Ésik, "Iteration Theories: The Equational Logic of Iterative Processes", Springer, 1993,
for the loop of a body with an exit case and a continue case.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude ListNat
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
  exact ⟨f ++ after, list_append_assoc before (p :: f) after⟩

/-- The first of two parts in sequence is after `before`. -/
theorem left (h : PointsAt l before (f ++ g)) : PointsAt l before f := by
  obtain ⟨after, rfl⟩ := h
  exact ⟨g ++ after, (list_append_assoc before (f ++ g) after).trans
    ((congrArg (before ++ ·) (list_append_assoc f g after)).trans
      (list_append_assoc before f (g ++ after)).symm)⟩

/-- The second of two parts in sequence is after the first one. -/
theorem right (h : PointsAt l before (f ++ g)) : PointsAt l (before ++ f) g := by
  obtain ⟨after, rfl⟩ := h
  exact ⟨after, congrArg (· ++ after) (list_append_assoc before f g).symm⟩

/-- The code points after the first code point of the part are after it. -/
theorem tail (h : PointsAt l before (p :: f)) : PointsAt l (before ++ [p]) f :=
  right (f := [p]) h

/-- A part between two lists of code points is after the first list. -/
theorem middle {x y : List (Point T L)} (h : PointsAt l before (x ++ f ++ y)) :
    PointsAt l (before ++ x) f :=
  right (left h)

/-- A part that is all the code points after `before` up to the code points `after`. -/
theorem split (h : PointsAt l before f) : ∃ after, l = before ++ f ++ after := h

end PointsAt

variable {L St E : Type}

/-! ### The loop of the steps of a chain -/

namespace Chain

variable {I : Type} {R : I → I → Intf L → Type}
variable (res : {i j : I} → {K : Intf L} → R i j K → K.Entry × St → Response St E K)

/-- One step from an outcome, as the body of a loop: a response is the result, and a position
with a state continues with the outcome of its step. -/
def advance {i k : I} {K : Intf L} (b : IStar R i k K) :
    Fragment.Out St E K (Pos b) → Response St E K ⊕ Fragment.Out St E K (Pos b)
  | .inl r => .inl r
  | .inr m => .inr (step res b m)

/-- The runs from an outcome whose step is the result `r`. -/
def ofAdvanceExit {i k : I} {K : Intf L} (b : IStar R i k K) {r : Response St E K} :
    (o : Fragment.Out St E K (Pos b)) → advance res b o ≡ .inl r →
      Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) o r
  | .inl _, e => Identity.inlInject e
  | .inr _, e => (Identity.inrNotInl e).elim

/-- The runs from an outcome whose step continues with the outcome `o'`, from the runs from
`o'`. -/
def ofAdvanceNext {i k : I} {K : Intf L} (b : IStar R i k K) {r : Response St E K}
    {o' : Fragment.Out St E K (Pos b)} :
    (o : Fragment.Out St E K (Pos b)) → advance res b o ≡ .inr o' →
      Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) o' r →
        Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) o r
  | .inl _, e, _ => (Identity.inlNotInr e).elim
  | .inr m, e, h =>
    prepend res (step res b m) (stepOk res b m)
      (Identity.transport (fun y => Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) y r)
        (Identity.inrInject e).symm h)

/-- A run of the loop of `advance` from an outcome gives the runs from the outcome. -/
def ofLoop {i k : I} {K : Intf L} (b : IStar R i k K) {o : Fragment.Out St E K (Pos b)}
    {r : Response St E K} (l : Loop (Rel.graph (advance res b)) o r) :
    Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) o r :=
  Loop.elim (R := fun o r => Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) o r)
    (fun o _ e => ofAdvanceExit res b o e) (fun o _ _ e ih => ofAdvanceNext res b o e ih) l

/-- A run of the chain from its start, from a run of the loop of `advance` from the start. -/
def runOfLoop {i k : I} {K : Intf L} (b : IStar R i k K) (s : St) (r : Response St E K)
    (l : Loop (Rel.graph (advance res b)) (start b 0 s) r) :
    Fragment.chain (fun x => Rel.graph (res x)) b (none, s) r :=
  toChain (fun x => Rel.graph (res x)) b (none, s) r
    (Identity.transport (fun o => Fragment.RunsFrom (steps (fun x => Rel.graph (res x)) b) o r)
      (enterStart s b).symm (ofLoop res b l))

end Chain

variable {T : Target} {stackOf : L → List T.Entry}

/-! ### The response of a typed code point from its code point -/

section Response

variable (addr : L → Nat) (sem : T.Semantics St E) {ψ₁ ψ₂ : List T.Entry} {K : Intf L}

/-- The binder of a label goes to its end with the state of the entry. -/
def Code.response_label {c : Code T stackOf ψ₁ ψ₂ K} {ℓ : L} (h : c.point = .label ℓ)
    (a : K.Entry × St) : c.response addr sem a ≡ .inr (none, a.2) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px <;> cases h
  | label _ _ _ _ => exact .refl

/-- The response of an instruction with no label follows its step: the next state at its end,
or its stop. -/
def Code.response_plain {c : Code T stackOf ψ₁ ψ₂ K} {p : T.Plain}
    (h : c.point = .plain p) (a : K.Entry × St) :
    ((s' : St) → sem.plain p a.2 ≡ .inr (none, s') → c.response addr sem a ≡ .inr (none, s')) ×
      ((stop : E) → sem.plain p a.2 ≡ .inl stop → c.response addr sem a ≡ .inl stop) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain p' _ own =>
      cases h
      exact ⟨fun _ hs => Identity.cong (plainResponse addr sem [] own) hs,
        fun _ hs => Identity.cong (plainResponse addr sem [] own) hs⟩
    | jump _ _ _ _ => cases h
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- An instruction with no label and no reference whose step leaves to an address has no label
at the address: its response is the stop `sem.stuck`. -/
def Code.response_plain_leave {c : Code T stackOf ψ₁ ψ₂ K} {p : T.Plain}
    (h : c.point = .plain p) (a : K.Entry × St) {t : Nat} {s' : St}
    (hs : sem.plain p a.2 ≡ .inr (some t, s')) : c.response addr sem a ≡ .inl sem.stuck := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain p' _ own =>
      cases h
      exact Identity.cong (plainResponse addr sem [] own) hs
    | jump _ _ _ _ => cases h
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- The response of an instruction with a reference follows its step: the reference at a jump,
the next state at its end, or its stop. -/
def Code.response_jump {c : Code T stackOf ψ₁ ψ₂ K} {j : T.Jump} {ℓ : L}
    (h : c.point = .jump j ℓ) (a : K.Entry × St) :
    ((s' : St) → sem.jump j (addr ℓ) a.2 ≡ .inr (true, s') →
        (q : Elem ℓ K.imp) × (c.response addr sem a ≡ .inr (some ⟨ℓ, q⟩, s'))) ×
      ((s' : St) → sem.jump j (addr ℓ) a.2 ≡ .inr (false, s') →
        c.response addr sem a ≡ .inr (none, s')) ×
      ((stop : E) → sem.jump j (addr ℓ) a.2 ≡ .inl stop → c.response addr sem a ≡ .inl stop) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain _ _ _ => cases h
    | jump j' ℓ' _ own =>
      cases h
      exact ⟨fun _ hs => ⟨Identity.transport (Elem ℓ) own.symm .here,
          Identity.cong (jumpResponse (Identity.transport (Elem ℓ) own.symm .here)) hs⟩,
        fun _ hs => Identity.cong (jumpResponse (Identity.transport (Elem ℓ) own.symm .here)) hs,
        fun _ hs => Identity.cong (jumpResponse (Identity.transport (Elem ℓ) own.symm .here)) hs⟩
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- The response of a return point follows its step: the first reference at the address that
the step leaves to, or its stop. -/
def Code.response_ret {c : Code T stackOf ψ₁ ψ₂ K} {p : T.Plain} {ℓs : List L}
    (h : c.point = .ret p ℓs) (a : K.Entry × St) :
    ((t : Nat) → (s' : St) → (x : LabelIn ℓs) → sem.plain p a.2 ≡ .inr (some t, s') →
        firstAt addr t ℓs ≡ some x →
          (q : Elem x.1 K.imp) × (c.response addr sem a ≡ .inr (some ⟨x.1, q⟩, s'))) ×
      ((stop : E) → sem.plain p a.2 ≡ .inl stop → c.response addr sem a ≡ .inl stop) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain _ _ _ => cases h
    | jump _ _ _ _ => cases h
    | ret p' ℓs' _ own =>
      cases h
      exact ⟨fun t s' x hs hx => ⟨Identity.transport (Elem x.1) own.symm x.2,
          (Identity.cong (plainResponse addr sem ℓs own) hs).trans
            (Identity.cong (leaveTo sem ℓs own s') hx)⟩,
        fun _ hs => Identity.cong (plainResponse addr sem ℓs own) hs⟩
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

/-- A listing binds the label of each of its binders. -/
private theorem mem_binders_split (ℓ : L) : ∀ (a c : List (Point T L)),
    ℓ ∈ binders (a ++ .label ℓ :: c)
  | [], _ => List.Mem.head _
  | .plain _ :: a, c => mem_binders_split ℓ a c
  | .jump _ _ :: a, c => mem_binders_split ℓ a c
  | .ret _ _ :: a, c => mem_binders_split ℓ a c
  | .label _ :: a, c => List.Mem.tail _ (mem_binders_split ℓ a c)

/-- A listing that binds no label two times has one code point that binds a label. -/
theorem label_split_unique {ℓ : L} : ∀ {a a' c c' : List (Point T L)},
    (binders (a ++ .label ℓ :: c)).Nodup → a ++ .label ℓ :: c = a' ++ .label ℓ :: c' → a = a'
  | [], [], _, _, _, _ => rfl
  | [], q :: a', c, c', hn, h => by
    injection h with hq hc
    subst hq hc
    exact absurd (mem_binders_split ℓ a' c') (not_mem_of_nodup_cons hn)
  | q :: a, [], c, c', hn, h => by
    injection h with hq hc
    subst hq
    exact absurd (mem_binders_split ℓ a c) (not_mem_of_nodup_cons hn)
  | q :: a, q' :: a', c, c', hn, h => by
    injection h with hq ht
    subst hq
    have hn' : (binders (a ++ Point.label ℓ :: c)).Nodup := by
      cases q with
      | plain _ => exact hn
      | jump _ _ => exact hn
      | ret _ _ => exact hn
      | label _ => exact nodup_of_nodup_cons hn
    rw [label_split_unique hn' ht]

namespace Bytecode

variable (addr : L → Nat) (sem : T.Semantics St E) {ψ₁ ψ₂ : List T.Entry} {K : Intf L}

/-! ### Paths of steps -/

/-- The paths of steps of the bytecode from the outcome `o` to the outcome `o'`: the paths of
continue steps of the loop body `Chain.advance`. -/
def Goes (b : Bytecode T stackOf ψ₁ ψ₂ K) (o o' : Fragment.Out St E K (Chain.Pos b)) : Type :=
  Steps (Rel.continues (Rel.graph (Chain.advance (fun c => Code.response addr sem c) b))) o o'

variable {addr sem}

/-- The path with no step. -/
def Goes.refl {b : Bytecode T stackOf ψ₁ ψ₂ K} (o : Fragment.Out St E K (Chain.Pos b)) :
    Goes addr sem b o o :=
  Steps.refl

/-- The path of two paths in sequence. -/
def Goes.trans {b : Bytecode T stackOf ψ₁ ψ₂ K} {o₁ o₂ o₃ : Fragment.Out St E K (Chain.Pos b)}
    (h₁ : Goes addr sem b o₁ o₂) (h₂ : Goes addr sem b o₂ o₃) : Goes addr sem b o₁ o₃ :=
  Steps.append h₁ h₂

/-- The path of one step from a position with a state. -/
def Goes.single {b : Bytecode T stackOf ψ₁ ψ₂ K} {m : Chain.Pos b × St}
    {o' : Fragment.Out St E K (Chain.Pos b)}
    (e : Chain.step (fun c => Code.response addr sem c) b m ≡ o') :
    Goes addr sem b (.inr m) o' :=
  Steps.single (Identity.cong Sum.inr e)

/-- A path to a response is a run of the loop of `Chain.advance` with this response. -/
def Goes.loop {b : Bytecode T stackOf ψ₁ ψ₂ K} {o : Fragment.Out St E K (Chain.Pos b)}
    {r : Response St E K} (h : Goes addr sem b o (.inl r)) :
    Loop (Rel.graph (Chain.advance (fun c => Code.response addr sem c) b)) o r :=
  Loop.ofSteps h .refl

/-- A run of the loop of `Chain.advance` to a response gives a path to that response. -/
def Goes.ofLoop {b : Bytecode T stackOf ψ₁ ψ₂ K} {o : Fragment.Out St E K (Chain.Pos b)}
    {r : Response St E K}
    (l : Loop (Rel.graph (Chain.advance (fun c => Code.response addr sem c) b)) o r) :
    Goes addr sem b o (.inl r) :=
  Loop.elim (R := fun o r => Goes addr sem b o (.inl r))
    (fun o _ e =>
      match o, e with
      | .inl _, e => Identity.transport (fun r' => Goes addr sem b (.inl _) (.inl r'))
          (Identity.inlInject e) Steps.refl
      | .inr _, e => (Identity.inrNotInl e).elim)
    (fun _ _ _ e ih => Steps.cons e ih)
    l

/-- A run of the loop of `Chain.advance` from the start of a bytecode is a run of the bytecode
from its start. -/
def runsOfLoop {b : Bytecode T stackOf ψ₁ ψ₂ K} {s : St} {r : Response St E K}
    (l : Loop (Rel.graph (Chain.advance (fun c => Code.response addr sem c) b))
      (Chain.start b 0 s) r) :
    Bytecode.runs addr sem b (none, s) r :=
  Chain.runOfLoop (fun c => Code.response addr sem c) b s r l

/-- A path from the start of a bytecode to a response is a run of the bytecode from its start
with this response. -/
def Goes.runs {b : Bytecode T stackOf ψ₁ ψ₂ K} {s : St} {r : Response St E K}
    (h : Goes addr sem b (Chain.start b 0 s) (.inl r)) : Bytecode.runs addr sem b (none, s) r :=
  runsOfLoop h.loop

/-! ### The position of a code point of the listing -/

/-- The start of a code point of the listing is a position, with the number of the point, and
it has each condition that each typed form of the point has at its start. The position is the
value of a recursion on the bytecode and on the code points before the point. -/
def at_of_listing
    (A : {ψ ψ' : List T.Entry} → {K : Intf L} → Code T stackOf ψ ψ' K → K.Entry → Type)
    {p : Point T L}
    (hA : {ψ ψ' : List T.Entry} → {K : Intf L} → (c : Code T stackOf ψ ψ' K) → c.point = p →
      A c none) :
    {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → (b : Bytecode T stackOf ψ₁ ψ₂ K) →
      (before : List (Point T L)) → (∃ after, b.listing = before ++ p :: after) →
      (pos : Chain.Pos b) × (Chain.posAt b before.length ≡ some pos) ×
        (Chain.index b pos ≡ before.length) × Chain.At A b pos
  | _, _, _, .nil _, _, h => False.elim (h.elim fun _ e => nil_ne_append_cons e)
  | _, _, _, .cons c _ b, [], h =>
    ⟨Sum.inl none, .refl, .refl,
      hA c (h.elim fun _ (e : c.point :: Bytecode.listing b = p :: _) => (List.cons.inj e).1)⟩
  | _, _, _, .cons c _ b, q :: before, h =>
    let r := at_of_listing A hA b before
      (h.elim fun after (e : c.point :: Bytecode.listing b = q :: (before ++ p :: after)) =>
        ⟨after, (List.cons.inj e).2⟩)
    ⟨Sum.inr r.1, Identity.cong (Option.map Sum.inr) r.2.1, Identity.cong (· + 1) r.2.2.1,
      r.2.2.2⟩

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

/-- A position at a binder of `ℓ` has the number of the code points before the binder of `ℓ`,
in a listing that binds no label two times. -/
theorem index_of_atLabel {ℓ : L} {b : Bytecode T stackOf ψ₁ ψ₂ K}
    (hn : (binders b.listing).Nodup) {a : List (Point T L)}
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (pos : Chain.Pos b)
    (hat : Chain.AtLabel ℓ b pos) : Chain.index b pos = a.length := by
  obtain ⟨c, hc⟩ := hℓ
  obtain ⟨a', c', hl', hidx⟩ := listing_of_atLabel b pos hat
  have ha : a' = a := by
    rw [hl'] at hn
    exact label_split_unique hn (hl'.symm.trans hc)
  rw [hidx, ha]

/-! ### The steps at a code point of the listing -/

variable {b : Bytecode T stackOf ψ₁ ψ₂ K} {before : List (Point T L)} {p : Point T L}
  {s s' : St}

/-- From the start of a code point that goes to its end, the bytecode goes to the start of the
next code point. -/
def goes_next (hl : ∃ after, b.listing = before ++ p :: after)
    (hp : {ψ ψ' : List T.Entry} → {K : Intf L} → (c : Code T stackOf ψ ψ' K) → c.point = p →
      c.response addr sem (none, s) ≡ .inr (none, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s') :=
  let r := at_of_listing
    (A := fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry) =>
      c.response addr sem (e, s) ≡ .inr (none, s'))
    hp b before hl
  Steps.single
    (Identity.transport
      (fun o =>
        Chain.advance (fun c => Code.response addr sem c) b (Fragment.Out.ofPos o s) ≡
          .inr (Chain.start b (before.length + 1) s'))
      r.2.1.symm
      (Identity.cong Sum.inr
        ((Chain.fallStep (fun c => Code.response addr sem c) b r.1 r.2.2.2).trans
          (Identity.cong (fun n => Chain.start b (n + 1) s') r.2.2.1))))

/-- From the start of a code point that stops, the bytecode stops. -/
def goes_stop {stop : E} (hl : ∃ after, b.listing = before ++ p :: after)
    (hp : {ψ ψ' : List T.Entry} → {K : Intf L} → (c : Code T stackOf ψ ψ' K) → c.point = p →
      c.response addr sem (none, s) ≡ .inl stop) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)) :=
  let r := at_of_listing
    (A := fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry) =>
      c.response addr sem (e, s) ≡ .inl stop)
    hp b before hl
  Steps.single
    (Identity.transport
      (fun o =>
        Chain.advance (fun c => Code.response addr sem c) b (Fragment.Out.ofPos o s) ≡
          .inr (.inl (.inl stop)))
      r.2.1.symm
      (Identity.cong Sum.inr (Chain.stopStep (fun c => Code.response addr sem c) b r.1 r.2.2.2)))

/-- One step from a position at a binder of `ℓ` goes to the start of the code point after
the binder. -/
private def binder_step {ℓ : L} (hn : (binders b.listing).Nodup) {a : List (Point T L)}
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (pos : Chain.Pos b)
    (hat : Chain.AtLabel ℓ b pos) :
    Chain.advance (fun c => Code.response addr sem c) b (.inr (pos, s)) ≡
      .inr (Chain.start b (a.length + 1) s) :=
  Identity.cong Sum.inr
    ((Chain.fallStep (s := s) (s' := s) (fun c => Code.response addr sem c) b pos
        (Chain.At.map
          (fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry)
              (h : e.IsBinder ℓ) =>
            (Code.response_label addr sem (Code.point_of_isBinder e h) (e, s) :
              c.response addr sem (e, s) ≡ .inr (none, s)))
          b pos hat)).trans
      (Identity.cong (fun n => Chain.start b (n + 1) s)
        (identityOfNatEq _ _ (index_of_atLabel hn hℓ pos hat))))

/-- From a position at a binder of `ℓ`, the bytecode goes to the start of the code point after
the binder. -/
def goes_binder {ℓ : L} (hn : (binders b.listing).Nodup) {a : List (Point T L)}
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (pos : Chain.Pos b)
    (hat : Chain.AtLabel ℓ b pos) :
    Goes addr sem b (.inr (pos, s)) (Chain.start b (a.length + 1) s) :=
  Steps.single (binder_step hn hℓ pos hat)

/-- One step from an outcome after a step to the label `ℓ` goes to the start of the code point
after the binder of `ℓ`. -/
private def landed_step {ℓ : L} (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {a : List (Point T L)} (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) :
    (o : Fragment.Out St E K (Chain.Pos b)) →
      Fragment.Out.Landed ℓ s' (Chain.AtLabel ℓ b) o →
        Chain.advance (fun c => Code.response addr sem c) b o ≡
          .inr (Chain.start b (a.length + 1) s')
  | .inr (pos, s₁), h =>
    Identity.transport
      (fun t => Chain.advance (fun c => Code.response addr sem c) b (.inr (pos, s₁)) ≡
        .inr (Chain.start b (a.length + 1) t))
      h.2 (binder_step hn hℓ pos h.1)
  | .inl (.inr (some ⟨ℓ', q⟩, _)), _ => (closed ▸ q : Elem ℓ' []).ofNil
  | .inl (.inr (none, _)), h => h.elim
  | .inl (.inl _), h => h.elim

/-- From an outcome after a step to the label `ℓ`, a bytecode with no import that binds no
label two times goes to the start of the code point after the binder of `ℓ`. -/
def goes_landed {ℓ : L} (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {a : List (Point T L)} (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c)
    (o : Fragment.Out St E K (Chain.Pos b))
    (h : Fragment.Out.Landed ℓ s' (Chain.AtLabel ℓ b) o) :
    Goes addr sem b o (Chain.start b (a.length + 1) s') :=
  Steps.single (landed_step closed hn hℓ o h)

/-- From the start of a code point that leaves to the label `ℓ`, a bytecode with no import
that binds no label two times goes to the start of the code point after the binder of `ℓ`. -/
def goes_jump {ℓ : L} (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {a : List (Point T L)} (hl : ∃ after, b.listing = before ++ p :: after)
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c)
    (hp : {ψ ψ' : List T.Entry} → {K : Intf L} → (c : Code T stackOf ψ ψ' K) → c.point = p →
      (q : Elem ℓ K.imp) × (c.response addr sem (none, s) ≡ .inr (some ⟨ℓ, q⟩, s'))) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (a.length + 1) s') :=
  let r := at_of_listing
    (A := fun {ψ ψ' : List T.Entry} {K : Intf L} (c : Code T stackOf ψ ψ' K) (e : K.Entry) =>
      (q : Elem ℓ K.imp) × (c.response addr sem (e, s) ≡ .inr (some ⟨ℓ, q⟩, s')))
    hp b before hl
  Steps.cons
    (Identity.transport
      (fun o =>
        Chain.advance (fun c => Code.response addr sem c) b (Fragment.Out.ofPos o s) ≡
          .inr (Chain.step (fun c => Code.response addr sem c) b (r.1, s)))
      r.2.1.symm .refl)
    (goes_landed closed hn hℓ _
      (Chain.jumpLanded (fun c => Code.response addr sem c) b r.1 r.2.2.2))

/-- An instruction with no label whose step has a next state at its end. -/
def goes_plain {o : T.Plain} (hl : ∃ after, b.listing = before ++ .plain o :: after)
    (hs : sem.plain o s ≡ .inr (none, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s') :=
  goes_next hl fun _ hc => (Code.response_plain addr sem hc (none, s)).1 s' hs

/-- An instruction with no label whose step stops. -/
def goes_plain_stop {o : T.Plain} {stop : E}
    (hl : ∃ after, b.listing = before ++ .plain o :: after) (hs : sem.plain o s ≡ .inl stop) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)) :=
  goes_stop hl fun _ hc => (Code.response_plain addr sem hc (none, s)).2 stop hs

/-- The binder of a label goes to the next code point with the same state. -/
def goes_label {ℓ : L} (hl : ∃ after, b.listing = before ++ .label ℓ :: after) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s) :=
  goes_next hl fun _ hc => Code.response_label addr sem hc (none, s)

/-- An instruction with a reference whose step jumps. -/
def goes_jump_taken {j : T.Jump} {ℓ : L} (closed : K.imp = [])
    (hn : (binders b.listing).Nodup) {a : List (Point T L)}
    (hl : ∃ after, b.listing = before ++ .jump j ℓ :: after)
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hs : sem.jump j (addr ℓ) s ≡ .inr (true, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (a.length + 1) s') :=
  goes_jump closed hn hl hℓ fun _ hc => (Code.response_jump addr sem hc (none, s)).1 s' hs

/-- An instruction with a reference whose step does not jump. -/
def goes_jump_skipped {j : T.Jump} {ℓ : L}
    (hl : ∃ after, b.listing = before ++ .jump j ℓ :: after)
    (hs : sem.jump j (addr ℓ) s ≡ .inr (false, s')) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (before.length + 1) s') :=
  goes_next hl fun _ hc => (Code.response_jump addr sem hc (none, s)).2.1 s' hs

/-- An instruction with a reference whose step stops. -/
def goes_jump_stop {j : T.Jump} {ℓ : L} {stop : E}
    (hl : ∃ after, b.listing = before ++ .jump j ℓ :: after)
    (hs : sem.jump j (addr ℓ) s ≡ .inl stop) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)) :=
  goes_stop hl fun _ hc => (Code.response_jump addr sem hc (none, s)).2.2 stop hs

/-- A return point whose step leaves to the address of its reference `ℓ`, the first reference
at this address. -/
def goes_ret {o : T.Plain} {ℓs : List L} {t : Nat} {x : LabelIn ℓs} (closed : K.imp = [])
    (hn : (binders b.listing).Nodup) {a : List (Point T L)}
    (hl : ∃ after, b.listing = before ++ .ret o ℓs :: after)
    (hℓ : ∃ c, b.listing = a ++ .label x.1 :: c) (hs : sem.plain o s ≡ .inr (some t, s'))
    (hx : firstAt addr t ℓs ≡ some x) :
    Goes addr sem b (Chain.start b before.length s) (Chain.start b (a.length + 1) s') :=
  goes_jump closed hn hl hℓ fun _ hc => (Code.response_ret addr sem hc (none, s)).1 t s' x hs hx

/-- An instruction with no label whose step leaves to an address: the bytecode stops with
`sem.stuck`. -/
def goes_plain_stuck {o : T.Plain} {t : Nat}
    (hl : ∃ after, b.listing = before ++ .plain o :: after)
    (hs : sem.plain o s ≡ .inr (some t, s')) :
    Goes addr sem b (Chain.start b before.length s) (.inl (.inl sem.stuck)) :=
  goes_stop hl fun _ hc => Code.response_plain_leave addr sem hc (none, s) hs

/-- A bytecode has no code point at the number of its code points. -/
def posAt_length : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → (b : Bytecode T stackOf ψ₁ ψ₂ K) →
    Chain.posAt b (Bytecode.listing b).length ≡ none
  | _, _, _, .nil _ => .refl
  | _, _, _, .cons _ _ b => Identity.cong (Option.map Sum.inr) (posAt_length b)

/-- The start of the code point after the last one is the end of the bytecode. -/
def start_length (b : Bytecode T stackOf ψ₁ ψ₂ K) (s : St) :
    Chain.start (E := E) b (Bytecode.listing b).length s ≡ .inl (.inr (none, s)) :=
  Identity.cong (fun o => Fragment.Out.ofPos o s) (posAt_length b)

/-! ### The steps of verified bytecode -/

section Verified

variable {A : Type} {holds : A → St → Type} {specOf : L → A} {Stop : E → Type}

/-- The condition at the step of an instruction with no reference, from the condition of its
response. -/
def _root_.Sonatina.VerifiedPoint.plainPostOfResponse {K₀ : Intf L} (own : K₀.imp ≡ [])
    (Q : A) : (y : E ⊕ (Option Nat × St)) →
      Fragment.Post holds specOf Stop Q (plainResponse addr sem [] own y) →
        VerifiedPoint.PlainPost holds Stop sem.stuck Q y
  | .inl _, h => h
  | .inr (none, _), h => h
  | .inr (some _, _), h => h

/-- The condition at the step of the instruction of a typed code point with no label, from the
condition of its response. -/
def _root_.Sonatina.Code.plainPostOfResponse {ψ ψ' : List T.Entry} {K₀ : Intf L}
    {c : Code T stackOf ψ ψ' K₀} {o : T.Plain} (h : c.point = .plain o) (a : K₀.Entry × St)
    {Q : A} (post : Fragment.Post holds specOf Stop Q (c.response addr sem a)) :
    VerifiedPoint.PlainPost holds Stop sem.stuck Q (sem.plain o a.2) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain p' _ own =>
      cases h
      exact VerifiedPoint.plainPostOfResponse own Q _ post
    | jump _ _ _ _ => cases h
    | ret _ _ _ _ => cases h
  | label _ _ _ _ => cases h

/-- The condition at the step of the instruction of a verified code point with no label, from a
state with the condition of the point. -/
def _root_.Sonatina.VerifiedPoint.plainPost {i j : List T.Entry × A} {K₀ : Intf L}
    (x : VerifiedPoint stackOf addr sem holds specOf Stop i j K₀) {o : T.Plain}
    (hx : x.code.point = .plain o) {s : St} (pre : holds i.2 s) :
    VerifiedPoint.PlainPost holds Stop sem.stuck j.2 (sem.plain o s) :=
  Code.plainPostOfResponse hx (none, s) (x.ok (none, s) pre)

/-- An instruction with no label whose step has the condition `PlainPost` of `Q`: the bytecode
goes to the start of the next code point with a state that has the condition `Q`, or it stops
with a stop that has the condition `Stop`. -/
def goes_plain_post {o : T.Plain} {Q : A}
    (hl : ∃ after, b.listing = before ++ .plain o :: after) :
    (y : E ⊕ (Option Nat × St)) → sem.plain o s ≡ y →
      VerifiedPoint.PlainPost holds Stop sem.stuck Q y →
        ((s₁ : St) × holds Q s₁ × Goes addr sem b (Chain.start b before.length s)
          (Chain.start b (before.length + 1) s₁)) ⊕
        ((stop : E) × Stop stop ×
          Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)))
  | .inl stop, hs, post => .inr ⟨stop, post, goes_plain_stop hl hs⟩
  | .inr (none, s₁), hs, post => .inl ⟨s₁, post, goes_plain hl hs⟩
  | .inr (some _, _), hs, post => .inr ⟨sem.stuck, post, goes_plain_stuck hl hs⟩

/-- Verified bytecode of the instructions `c` with no label, in the bytecode `b` after the code
points `before`. From a state with the first condition, `b` goes through the instructions to a
state with the last condition, or `b` stops with a stop that has the condition `Stop`. -/
def _root_.Sonatina.VerifiedBytecode.goes_straight :
    {i k : List T.Entry × A} → {K₀ : Intf L} →
      (v : VerifiedBytecode stackOf addr sem holds specOf Stop i k K₀) → (c : List T.Plain) →
      (VerifiedBytecode.plain v).listing = c.map Point.plain →
      (before : List (Point T L)) → PointsAt b.listing before (c.map Point.plain) →
      (s : St) → holds i.2 s →
        ((s' : St) × holds k.2 s' × Goes addr sem b (Chain.start b before.length s)
          (Chain.start b (before.length + c.length) s')) ⊕
        ((stop : E) × Stop stop ×
          Goes addr sem b (Chain.start b before.length s) (.inl (.inl stop)))
  | _, _, _, .nil _, [], _, _, _, s, pre => .inl ⟨s, pre, Goes.refl _⟩
  | _, _, _, .nil _, o :: c, hv, _, _, _, _ =>
    nomatch (hv : ([] : List (Point T L)) = Point.plain o :: c.map Point.plain)
  | _, _, _, .cons x _ v, [], hv, _, _, _, _ =>
    nomatch (hv : x.code.point :: (VerifiedBytecode.plain v).listing = [])
  | _, _, _, .cons x _ v, o :: c, hv, before, hl, s, pre =>
    have hv' : x.code.point :: (VerifiedBytecode.plain v).listing =
        Point.plain o :: c.map Point.plain := hv
    have hl' : PointsAt b.listing before (Point.plain o :: c.map Point.plain) := hl
    match goes_plain_post hl'.head (sem.plain o s) .refl
        (VerifiedPoint.plainPost x (List.cons.inj hv').1 pre) with
    | .inr stopped => .inr stopped
    | .inl ⟨s₁, post, g⟩ =>
      match VerifiedBytecode.goes_straight v c (List.cons.inj hv').2 (before ++ [.plain o])
          hl'.tail s₁ post with
      | .inl ⟨s', q, g'⟩ =>
        .inl ⟨s', q, Goes.trans g
          (Identity.transport
            (fun m => Goes addr sem b (Chain.start b (before.length + 1) s₁) (Chain.start b m s'))
            (succAdd before.length c.length)
            (Identity.transport
              (fun n => Goes addr sem b (Chain.start b n s₁) (Chain.start b (n + c.length) s'))
              (lengthAppendSingle (Point.plain o) before) g'))⟩
      | .inr ⟨stop, q, g'⟩ =>
        .inr ⟨stop, q, Goes.trans g
          (Identity.transport
            (fun n => Goes addr sem b (Chain.start b n s₁) (.inl (.inl stop)))
            (lengthAppendSingle (Point.plain o) before) g')⟩

end Verified

end Bytecode

end Sonatina
