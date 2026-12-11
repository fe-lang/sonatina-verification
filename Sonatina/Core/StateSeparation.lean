import Sonatina.Core.OperationMachine

/-!
# The separation of partial states and the frame rule of operations

The partial maps `PMap A` are a proof-relevant separation algebra: the algebra of the dependent
functions (`Prelude.PRSA.pi`) to cells with at most one owner (`Prelude.PRSA.cell`). A
composition of two partial maps has a composition of their cells at each index, as data.

- The read of a list of indices on a part gives the read on each composition of that part with
  a frame (`PMap.readLocal`).
- A write at an index that a part owns keeps the composition with the frame (`PMap.setSep`,
  `PMap.writeListSep`).
- The machine of an operation semantics on partial states is local
  (`OpSem.partialLocal`), when each write of an operation is at one of its tokens
  (`OpSem.WritesWithin`). A fault on a part has no condition on the whole.
- The specification of a machine with no fault (`noFault`) has the evidence of the machine, and
  the frame rule gives its evidence with each frame (`OpSem.partialFramed`).

The conditions in `Prop` (an owned cell, a write at a token) refute the cases with no response,
and no data comes from them.

The frame rule is of O'Hearn, Reynolds, Yang, "Local Reasoning about Programs that Alter Data
Structures", CSL 2001, and the locality of a command is of Calcagno, O'Hearn, Yang, "Local Action
and Abstract Separation Logic", LICS 2007. The proof-relevant algebra is of Rouvoet, Krebbers,
Visser, "Intrinsically Typed Compilation with Nameless Labels", Proc. ACM Program. Lang. 5
(POPL), 2021.
-/

set_option autoImplicit false

universe s p r u v w x y z

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-! ### Reads and writes of partial maps -/

namespace PMap

variable {ι : Type u} {A : ι → Type v}

/-- The frame of an owned cell has no cell. -/
def frameFree {α : Type w} : {a b c : Option α} → PRSA.Join a b c → a ≠ none → b ≡ none
  | none, _, _, _, h => (h rfl).elim
  | some _, none, _, _, _ => .refl
  | some _, some _, _, j, _ => j.elim

/-- One step of the read of a list of indices, from the cell and the read of the rest. -/
def readStep (i : ι) (c : Option (A i)) (rest : Option (List ((i : ι) × A i))) :
    Option (List ((i : ι) × A i)) :=
  match c with
  | none => none
  | some v =>
    match rest with
    | none => none
    | some r => some (⟨i, v⟩ :: r)

/-- The relation of the read on a part to the read on the whole: a read with a result on the
part has the same result on the whole. -/
def ReadLocal : Option (List ((i : ι) × A i)) → Option (List ((i : ι) × A i)) → Type (max u v)
  | none, _ => PUnit.{max u v + 1}
  | some fp, big => big ≡ some fp

/-- One step of the read keeps the relation of the two reads. -/
def readStepLocal (i : ι) : {a b c : Option (A i)} → PRSA.Join a b c →
    (small big : Option (List ((i : ι) × A i))) → ReadLocal small big →
      ReadLocal (readStep i a small) (readStep i c big)
  | none, _, _, _, _, _, _ => ⟨⟩
  | some _, none, _, _, none, _, _ => ⟨⟩
  | some v, none, _, j, some r, big, rl =>
      Identity.transport (fun c => readStep i c big ≡ some (⟨i, v⟩ :: r)) j
        (Identity.transport (fun b => readStep i (some v) b ≡ some (⟨i, v⟩ :: r)) rl.symm .refl)
  | some _, some _, _, j, _, _, _ => j.elim

/-- The read of a list of indices is local. -/
def readLocal {p f pf : PMap A} (σ : PRSA.Sep p f pf) :
    (is : List ι) → ReadLocal (p.readList is) (pf.readList is)
  | [] => .refl
  | i :: is => readStepLocal i (σ i) (p.readList is) (pf.readList is) (readLocal σ is)

/-- A map owns each index of a list that it reads. -/
theorem owns_of_readList {p : PMap A} : ∀ {is : List ι} {fp : List ((i : ι) × A i)},
    p.readList is = some fp → ∀ i ∈ is, p i ≠ none
  | [], _, _, _, hi => nomatch hi
  | j :: is, fp, h, i, hi => by
    have step : readStep j (p j) (p.readList is) = some fp := h
    cases hj : p j with
    | none => rw [hj] at step; cases step
    | some v =>
      cases hr : p.readList is with
      | none => rw [hj, hr] at step; cases step
      | some rest =>
        cases hi with
        | head => rw [hj]; exact fun e => nomatch e
        | tail _ hmem => exact owns_of_readList hr i hmem

/-- A cell after a write at an index, from the decision of the equality of the two indices.
Uses `DecidableEq ι` with `▸` (zero axioms, erased at runtime) for $O(1)$ key equality on
256-bit EVM words rather than unary `Prelude.DecEq`. -/
abbrev setCell {i j : ι} (d : Decidable (j = i)) (v : A i) (c : Option (A j)) : Option (A j) :=
  @dite _ (j = i) d (fun h => some (h ▸ v)) (fun _ => c)

/-- An owned cell is owned after a write. -/
theorem setCell_ne_none {i j : ι} (v : A i) {c : Option (A j)} (h : c ≠ none) :
    (d : Decidable (j = i)) → setCell d v c ≠ none
  | isTrue _ => fun e => nomatch e
  | isFalse _ => h

/-- A write at a cell that the frame does not own keeps the composition of the cells. -/
def setJoin {i j : ι} (v : A i) {a b c : Option (A j)} (σj : PRSA.Join a b c)
    (free : j = i → b ≡ none) :
    (d : Decidable (j = i)) → PRSA.Join (setCell d v a) b (setCell d v c)
  | isTrue h =>
      Identity.transport
        (fun x => PRSA.Join (setCell (isTrue h) v a) x (setCell (isTrue h) v c))
        (free h).symm (PRSA.Join.owned _)
  | isFalse _ => σj

def setJoinAt {i j : ι} (v : A i) {a b c : Option (A j)}
    (d : Decidable (j = i)) (σj : Unit → PRSA.Join a b c) (free : j = i → b ≡ none) :
    PRSA.Join (setCell d v a) b (setCell d v c) :=
  match d with
  | isTrue h =>
      Identity.transport
        (fun x => PRSA.Join (setCell (isTrue h) v a) x (setCell (isTrue h) v c))
        (free h).symm (PRSA.Join.owned _)
  | isFalse _ => σj ()

variable [DecidableEq ι]

/-- A write at an index that the frame does not own keeps the composition with the frame, without
forcing `σ j` on the overwritten key `j = i`. -/
def setSep {p f pf : PMap A} (σ : PRSA.Sep p f pf) (i : ι) (v : A i) (free : f i ≡ none) :
    PRSA.Sep (p.set i v) f (pf.set i v) :=
  fun j => setJoinAt v _ (fun _ => σ j) (fun h => h ▸ free)

/-- A map that does not own an index composes with the map that owns that index only. -/
def singleSep (i : ι) (v : A i) (p : PMap A) (free : p i ≡ none) :
    PRSA.Sep (single i v) p (p.set i v) :=
  setSep (PRSA.idLeft p) i v free

/-- A write of owned indices keeps the composition with the frame. -/
def writeListSep : (fp : List ((i : ι) × A i)) → {p f pf : PMap A} → PRSA.Sep p f pf →
    (∀ x ∈ fp, p x.1 ≠ none) → PRSA.Sep (p.writeList fp) f (pf.writeList fp)
  | [], _, _, _, σ, _ => σ
  | ⟨i, v⟩ :: rest, _, _, _, σ, own =>
      writeListSep rest
        (setSep σ i v (frameFree (σ i) (own ⟨i, v⟩ (List.mem_cons_self ..))))
        (fun y hy => setCell_ne_none v (own y (List.mem_cons_of_mem _ hy)) _)

end PMap

/-! ### The specification of a machine with no fault -/

section NoFault

variable {C : Container.{s, p}} {R : Type r}

/-- The specification of a machine with no fault: a call needs that the machine has no fault at
it, and its response is the response of the machine. -/
def noFault (m : Container.Machine C R Halt) : DepPoly (C.runtime R Halt) where
  Pre a := Refute (m a ≡ .inl .fault)
  Post a _ b := m a ≡ b

/-- The machine has the evidence of its specification with no fault. -/
def noFault.evidence (m : Container.Machine C R Halt) : Evidence (noFault m) m :=
  fun _ _ => .refl

/-- No postcondition of the specification with no fault holds at a fault. -/
def noFault.safe (m : Container.Machine C R Halt) (a : (C.runtime R Halt).Shape)
    (pre : (noFault m).Pre a) (stopped : Halt) (post : (noFault m).Post a pre (.inl stopped))
    (bad : stopped.IsFault) : Empty :=
  pre (post.trans (Identity.cong Sum.inl bad))

end NoFault

/-! ### The locality of the machine on partial states -/

namespace OpSem

variable {Ty : Type x} {Eff : Type y} {S : Signature.{x, y, z} Ty Eff}
  {Val : Ty → Type s} {Part : Eff → Type p}

/-- Each write of an operation is at one of its tokens. -/
def WritesWithin (sem : OpSem S Val Part) : Prop :=
  ∀ o args fp outs fp', sem.eval o args fp = some (outs, fp') → ∀ x ∈ fp', x.1 ∈ S.effects o

/-- An outcome with a result is a result of `eval`. -/
theorem eval_of_outcome_ok (sem : OpSem S Val Part) {o : S.Op} {args : List (Tagged Val)}
    {fp : Footprint Part} {r : List (Tagged Val) × Footprint Part}
    (h : sem.outcome o args fp = .ok r) : sem.eval o args fp = some r := by
  unfold OpSem.outcome at h
  cases he : sem.eval o args fp with
  | some r' => rw [he] at h; cases h; rfl
  | none =>
    rw [he] at h
    cases hs : sem.stopsOn o args fp with
    | true => rw [hs] at h; cases h
    | false => rw [hs] at h; cases h

variable [DecidableEq Eff]

/-- The outcome on a partial state, from the outcome on the parts. -/
def afterOutcome (q : PState Part) :
    Outcome (List (Tagged Val) × Footprint Part) → Outcome (List (Tagged Val) × PState Part)
  | .ok (outs, fp') => .ok (outs, q.writeList fp')
  | .stop => .stop
  | .fault => .fault

/-- The outcome on a partial state, from the read of the tokens. -/
def afterRead (sem : OpSem S Val Part) (o : S.Op) (args : List (Tagged Val))
    (q : PState Part) : Option (Footprint Part) → Outcome (List (Tagged Val) × PState Part)
  | none => .fault
  | some fp => afterOutcome q (sem.outcome o args fp)

/-- The writes of an outcome keep the composition with the frame. -/
def afterOutcomeLocal {s₁ s₂ s : PState Part} (σ : PRSA.Sep s₁ s₂ s) :
    (out : Outcome (List (Tagged Val) × Footprint Part)) →
      (∀ outs fp', out = .ok (outs, fp') → ∀ x ∈ fp', s₁ x.1 ≠ none) →
      LocalAt Halt.IsFault s₂ (afterOutcome s₁ out).toSum (afterOutcome s out).toSum
  | .ok (outs, fp'), own =>
      ⟨s.writeList fp', PMap.writeListSep fp' σ (own outs fp' rfl), ⟨.refl⟩⟩
  | .stop, _ => .inr .refl
  | .fault, _ => .inl .refl

/-- The outcome after the read keeps the relation of the two responses. -/
def afterReadLocal (sem : OpSem S Val Part) (within : sem.WritesWithin) (o : S.Op)
    (args : List (Tagged Val)) {s₁ s₂ s : PState Part} (σ : PRSA.Sep s₁ s₂ s) :
    (small big : Option (Footprint Part)) → s₁.readList (S.effects o) = small →
      PMap.ReadLocal small big →
      LocalAt Halt.IsFault s₂ (afterRead sem o args s₁ small).toSum
        (afterRead sem o args s big).toSum
  | none, _, _, _ => .inl .refl
  | some fp, _, hs, rl =>
      Identity.transport
        (fun b => LocalAt Halt.IsFault s₂ (afterRead sem o args s₁ (some fp)).toSum
          (afterRead sem o args s b).toSum)
        rl.symm
        (afterOutcomeLocal σ (sem.outcome o args fp) fun outs fp' h x hx =>
          PMap.owns_of_readList hs x.1
            (within o args fp outs fp' (sem.eval_of_outcome_ok h) x hx))

/-- The machine of an operation semantics on partial states is local, when each write of an
operation is at one of its tokens. -/
def partialLocal (sem : OpSem S Val Part) (within : sem.WritesWithin) :
    sem.partialMachine.Local Halt.IsFault :=
  fun {s₁ _ s} σ a =>
    afterReadLocal sem within a.1 a.2 σ (s₁.readList (S.effects a.1))
      (s.readList (S.effects a.1)) rfl (PMap.readLocal σ (S.effects a.1))

/-- The frame rule of the machine on partial states: the specification with no fault, with each
frame. -/
def partialFramed (sem : OpSem S Val Part) (within : sem.WritesWithin)
    (F : PState Part → Type u) :
    Evidence ((noFault sem.partialMachine).frame F) sem.partialMachine :=
  Evidence.frame F (sem.partialLocal within) (noFault.safe _) (noFault.evidence _)

omit [DecidableEq Eff] in
/-- Every `OpSem.Lawful` semantics writes strictly within its declared `S.effects o` footprint. -/
theorem Lawful.writesWithin {sem : OpSem S Val Part} (hl : sem.Lawful) : sem.WritesWithin :=
  hl.footprint_sub

/-- Progress discharges the `noFault` partial-machine precondition on any partial state
pointwise equal to `PMap.total s`. -/
def Progress.noFaultPre_eq_total (sem : OpSem S Val Part) (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    {p : PState Part} {s : State Part} (h : ∀ e, p e = some (s e)) :
    (noFault sem.partialMachine).Pre ((o, args), p) :=
  fun bad =>
    False.elim
      (hp.stepPartial_eq_total_ne_fault hargs h
        (by
          have heq : (sem.stepPartial o args p).toSum = .inl .fault :=
            Identity.toEq bad
          revert heq
          cases sem.stepPartial o args p with
          | ok _ => intro h; cases h
          | stop => intro h; cases h
          | fault => intro _; rfl))

/-- Progress discharges the `noFault` partial-machine precondition on any total state `PMap.total s`. -/
def Progress.noFaultPre_total (sem : OpSem S Val Part) (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    (s : State Part) : (noFault sem.partialMachine).Pre ((o, args), PMap.total s) :=
  noFaultPre_eq_total sem hp hargs (fun _ => rfl)

/-- Progress discharges the `noFault` partial-machine precondition on any small-footprint partial
state `p` that owns all tokens of `S.effects o`. -/
def Progress.noFaultPre (sem : OpSem S Val Part) (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    {p : PState Part} (hown : ∀ e ∈ S.effects o, p e ≠ none) :
    (noFault sem.partialMachine).Pre ((o, args), p) :=
  fun bad =>
    False.elim
      (hp.stepPartial_ne_fault hargs hown
        (by
          have heq : (sem.stepPartial o args p).toSum = .inl .fault :=
            Identity.toEq bad
          revert heq
          cases sem.stepPartial o args p with
          | ok _ => intro h; cases h
          | stop => intro h; cases h
          | fault => intro _; rfl))

end OpSem

end Sonatina
