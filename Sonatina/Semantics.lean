import Sonatina.Signature

/-!
# Partial maps, footprints, and operational semantics of operations

Defines tagged values, three-outcome results (`Outcome`), two-tier partial maps (`PMap`,
`PState`, `Heap`), total states (`State`), small-footprint updates (`readFootprint`,
`applyFootprint`), and small-footprint operational semantics (`OpSem`) with total-state
(`OpSem.stepGlobal`, `OpSem.stepOutcome`) and partial-state (`OpSem.stepPartial`) step functions.

Proof-relevant separation algebra structure (`PRSA`), local machine framing, and schedule
commutation live in `Sonatina.HeapMachine`, `Sonatina.StateSeparation`, and
`Sonatina.ScheduleCongruence`.
-/

set_option autoImplicit false

namespace Sonatina

/-- A dynamically tagged value carrying its type tag `t : Ty` and payload `Val t`. -/
abbrev Tagged {Ty : Type} (Val : Ty → Type) : Type := (t : Ty) × Val t

/-- A typed list of values matches a list of value types `ts`. -/
def TypedVals {Ty : Type} {Val : Ty → Type} : List Ty → List (Tagged Val) → Prop
  | [], [] => True
  | t :: ts, v :: vs => v.1 = t ∧ TypedVals ts vs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-! ### Outcomes -/

/-- The outcome of a step: a result, a stop of the whole run, or a fault. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | stop
  | fault

namespace Outcome

def map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .ok a => .ok (f a)
  | .stop => .stop
  | .fault => .fault

theorem map_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Outcome α) :
    (x.map f).map g = x.map fun a => g (f a) := by
  cases x <;> rfl

end Outcome

/-! ### Partial maps: static and dynamic tiers -/

/-- A partial map: a part of type `A i` at each index `i` that the map owns. -/
abbrev PMap {ι : Type} (A : ι → Type) : Type := (i : ι) → Option (A i)

/-- The static tier: a partial state owns the parts of some effect tokens. -/
abbrev PState {Eff : Type} (Part : Eff → Type) : Type := PMap Part

/-- The dynamic tier: a partial map from the keys inside one coarse token to values. -/
abbrev Heap (Key Val : Type) : Type := PMap fun _ : Key => Val

namespace PMap

variable {ι : Type} {A : ι → Type}

/-- The partial map that owns each index of a total map. -/
def total (s : (i : ι) → A i) : PMap A := fun i => some (s i)

/-- The part of a partial map at the indices that a test keeps. -/
def restrict (p : PMap A) (keep : ι → Bool) : PMap A := fun i =>
  match keep i with
  | true => p i
  | false => none

/-- The parts of a partial map at a list of indices, where the map owns each of them. -/
def readList (p : PMap A) : List ι → Option (List ((i : ι) × A i))
  | [] => some []
  | i :: is =>
    match p i with
    | none => none
    | some v =>
      match readList p is with
      | none => none
      | some rest => some (⟨i, v⟩ :: rest)

variable [DecidableEq ι]

/-- The partial map that owns the index `i` only, with the part `v`. -/
def single (i : ι) (v : A i) : PMap A := fun j => if h : j = i then some (h ▸ v) else none

/-- The partial map with the part `v` at the index `i`. -/
def set (p : PMap A) (i : ι) (v : A i) : PMap A := fun j =>
  if h : j = i then some (h ▸ v) else p j

/-- The partial map with each part of a list written. -/
def writeList (p : PMap A) : List ((i : ι) × A i) → PMap A
  | [] => p
  | ⟨i, v⟩ :: rest => writeList (p.set i v) rest

end PMap

/-! ### Total states and footprints -/

/-- Token-indexed global machine state. -/
abbrev State {Eff : Type} (Part : Eff → Type) : Type := (e : Eff) → Part e

/-- A small-footprint partial state on a finite list of effect tokens. -/
abbrev Footprint {Eff : Type} (Part : Eff → Type) : Type := List ((e : Eff) × Part e)

/-- Extract the small footprint `es` from a global state `s`. -/
def readFootprint {Eff : Type} {Part : Eff → Type} (s : State Part) (es : List Eff) :
    Footprint Part :=
  es.map fun e => ⟨e, s e⟩

/-- Update a single effect token in a global state. -/
def State.set {Eff : Type} [DecidableEq Eff] {Part : Eff → Type}
    (s : State Part) (e : Eff) (v : Part e) : State Part :=
  fun e' => if h : e' = e then h ▸ v else s e'

/-- Apply a small-footprint state update to a global state, framing all untouched tokens. -/
def applyFootprint {Eff : Type} [DecidableEq Eff] {Part : Eff → Type}
    (s : State Part) : Footprint Part → State Part
  | [] => s
  | ⟨e, v⟩ :: rest => applyFootprint (s.set e v) rest

/-- Small-footprint operational semantics for a signature `S`.

Each operation receives its input values and only the state parts in `S.effects o`, returning
its output values and updated state parts for `S.effects o`. Where `eval` has no result, the
operation stops the whole run on the inputs that `stopsOn` accepts, and faults on the others. -/
structure OpSem {Ty Eff : Type} (S : Signature Ty Eff) (Val : Ty → Type) (Part : Eff → Type) where
  eval : S.Op → List (Tagged Val) → Footprint Part → Option (List (Tagged Val) × Footprint Part)
  stopsOn : S.Op → List (Tagged Val) → Footprint Part → Bool := fun _ _ _ => false

namespace OpSem

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- Footprint discipline: `eval o` only produces updates for tokens in `S.effects o`,
and produces output values matching `S.outVals o`. -/
structure Lawful (sem : OpSem S Val Part) : Prop where
  out_typed : ∀ o args fp outs fp',
    TypedVals (S.inVals o) args →
    sem.eval o args fp = some (outs, fp') →
    TypedVals (S.outVals o) outs
  footprint_sub : ∀ o args fp outs fp',
    sem.eval o args fp = some (outs, fp') →
    ∀ p ∈ fp', p.1 ∈ S.effects o
  footprint_nodup : ∀ o args fp outs fp',
    sem.eval o args fp = some (outs, fp') →
    (fp'.map Sigma.fst).Nodup
  footprint_complete : ∀ o args fp outs fp',
    sem.eval o args fp = some (outs, fp') →
    ∀ e ∈ S.effects o, ∃ v, ⟨e, v⟩ ∈ fp'

/-- The outcome of an operation on its input values and the parts of its footprint. -/
def outcome (sem : OpSem S Val Part) (o : S.Op) (args : List (Tagged Val))
    (fp : Footprint Part) : Outcome (List (Tagged Val) × Footprint Part) :=
  match sem.eval o args fp with
  | some r => .ok r
  | none =>
    match sem.stopsOn o args fp with
    | true => .stop
    | false => .fault

/-- Progress: an operation on typed input values and the parts of its declared tokens has a
result or stops. -/
def Progress (sem : OpSem S Val Part) : Prop :=
  ∀ o args fp, TypedVals (S.inVals o) args → fp.map Sigma.fst = S.effects o →
    sem.outcome o args fp ≠ .fault

/-- Execute one operation on a full global state via its small-footprint semantics. -/
def stepGlobal [DecidableEq Eff] (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (s : State Part) :
    Option (List (Tagged Val) × State Part) :=
  match sem.eval o args (readFootprint s (S.effects o)) with
  | none => none
  | some (outs, fp') => some (outs, applyFootprint s fp')

/-- One operation on total states, with its three outcomes. -/
def stepOutcome [DecidableEq Eff] (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (s : State Part) : Outcome (List (Tagged Val) × State Part) :=
  match sem.outcome o args (readFootprint s (S.effects o)) with
  | .ok (outs, fp') => .ok (outs, applyFootprint s fp')
  | .stop => .stop
  | .fault => .fault

/-- One operation on partial states: it reads the parts of its declared tokens, and a state
that does not own one of them gives a fault. -/
def stepPartial [DecidableEq Eff] (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (p : PState Part) : Outcome (List (Tagged Val) × PState Part) :=
  match p.readList (S.effects o) with
  | none => .fault
  | some fp =>
    match sem.outcome o args fp with
    | .ok (outs, fp') => .ok (outs, p.writeList fp')
    | .stop => .stop
    | .fault => .fault

theorem outcome_eq_ok_iff (sem : OpSem S Val Part) (o : S.Op) (args : List (Tagged Val))
    (fp : Footprint Part) (r : List (Tagged Val) × Footprint Part) :
    sem.outcome o args fp = .ok r ↔ sem.eval o args fp = some r := by
  unfold outcome
  cases sem.eval o args fp with
  | some r' => simp
  | none => cases sem.stopsOn o args fp <;> simp

end OpSem

/-! ### Global state footprint and step lemmas -/

section GlobalStateLaws

variable {Eff : Type} [DecidableEq Eff] {Part : Eff → Type}

theorem State.set_same (s : State Part) (e : Eff) (v : Part e) :
    s.set e v e = v := by
  simp [State.set]

theorem State.set_other (s : State Part) {e e' : Eff} (h : e' ≠ e) (v : Part e) :
    s.set e v e' = s e' := by
  simp [State.set, h]

/-- Framing law: applying a footprint leaves every token outside the footprint unchanged. -/
theorem applyFootprint_other (s : State Part) (fp : Footprint Part) {e : Eff}
    (h : ∀ p ∈ fp, p.1 ≠ e) :
    applyFootprint s fp e = s e := by
  induction fp generalizing s with
  | nil => rfl
  | cons p rest ih =>
    have hp : p.1 ≠ e := h p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 ≠ e := fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [applyFootprint]
    rw [ih (s.set p.1 p.2) hrest, State.set_other s (Ne.symm hp)]

/-- Applying a footprint whose keys are duplicate-free sets every key in the footprint. -/
theorem applyFootprint_mem (s : State Part) (fp : Footprint Part)
    (hnodup : (fp.map Sigma.fst).Nodup) {e : Eff} {v : Part e} (hmem : ⟨e, v⟩ ∈ fp) :
    applyFootprint s fp e = v := by
  induction fp generalizing s with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    simp only [applyFootprint]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      rw [applyFootprint_other (s.set e v) rest]
      · exact State.set_same s e v
      · intro q hq hqe
        exact hnotmem (List.mem_map.mpr ⟨q, hq, hqe⟩)
    | inr htail =>
      exact ih (s.set p.1 p.2) hnodup_rest htail

variable {Ty : Type} {S : Signature Ty Eff} {Val : Ty → Type}

/-- The step with a result on a total state is the `ok` outcome of the operation. -/
theorem OpSem.stepGlobal_eq_some_iff (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (s : State Part) (r : List (Tagged Val) × State Part) :
    sem.stepGlobal o args s = some r ↔ sem.stepOutcome o args s = .ok r := by
  unfold OpSem.stepGlobal OpSem.stepOutcome OpSem.outcome
  cases sem.eval o args (readFootprint s (S.effects o)) with
  | some r' => simp
  | none => cases sem.stopsOn o args (readFootprint s (S.effects o)) <;> simp

/-- An operation with progress has no fault on typed input values and a total state. -/
theorem OpSem.Progress.stepOutcome_ne_fault {sem : OpSem S Val Part} (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    (s : State Part) : sem.stepOutcome o args s ≠ .fault := by
  have hfp : (readFootprint s (S.effects o)).map Sigma.fst = S.effects o := by
    simp [readFootprint, Function.comp_def]
  have h := hp o args _ hargs hfp
  unfold OpSem.stepOutcome
  cases ho : sem.outcome o args (readFootprint s (S.effects o)) with
  | ok r => simp
  | stop => simp
  | fault => exact (h ho).elim

end GlobalStateLaws

end Sonatina
