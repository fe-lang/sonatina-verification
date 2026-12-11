import Sonatina.Core.Signature

/-!
# Partial maps, footprints, and operational semantics of operations

Defines tagged values, three-outcome results (`Outcome`), two-tier partial maps (`PMap`,
`PState`, `Heap`), total states (`State`), small-footprint updates (`readFootprint`,
`applyFootprint`), and small-footprint operational semantics (`OpSem`) with total-state
(`OpSem.stepGlobal`, `OpSem.stepOutcome`) and partial-state (`OpSem.stepPartial`) step functions.

Proof-relevant separation algebra structure (`PRSA`) and local machine framing live in
`Sonatina.Core.StateSeparation`, `Sonatina.Core.HeapMachine`, and
`Sonatina.Core.IteratedSeparation`.
-/

set_option autoImplicit false

universe u v w w' x y

namespace Sonatina

/-- A dynamically tagged value carrying its type tag `t : Ty` and payload `Val t`. -/
abbrev Tagged {Ty : Type u} (Val : Ty → Type v) : Type (max u v) := (t : Ty) × Val t

/-- A typed list of values matches a list of value types `ts`. -/
def TypedVals {Ty : Type u} {Val : Ty → Type v} : List Ty → List (Tagged Val) → Prop
  | [], [] => True
  | t :: ts, v :: vs => v.1 = t ∧ TypedVals ts vs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-! ### Outcomes -/

/-- The outcome of a step: a result, a stop of the whole run, or a fault. -/
inductive Outcome (α : Type u) : Type u where
  | ok (a : α)
  | stop
  | fault

namespace Outcome

def map {α : Type u} {β : Type v} (f : α → β) : Outcome α → Outcome β
  | .ok a => .ok (f a)
  | .stop => .stop
  | .fault => .fault

theorem map_map {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : β → γ) (x : Outcome α) :
    (x.map f).map g = x.map fun a => g (f a) := by
  cases x <;> rfl

end Outcome

/-! ### Partial maps: static and dynamic tiers -/

/-- A partial map: a part of type `A i` at each index `i` that the map owns. -/
abbrev PMap {ι : Type u} (A : ι → Type v) : Type (max u v) := (i : ι) → Option (A i)

/-- The static tier: a partial state owns the parts of some effect tokens. -/
abbrev PState {Eff : Type u} (Part : Eff → Type v) : Type (max u v) := PMap Part

/-- The dynamic tier: a partial map from the keys inside one coarse token to values. -/
abbrev Heap (Key : Type u) (Val : Type v) : Type (max u v) := PMap fun _ : Key => Val

namespace PMap

variable {ι : Type u} {A : ι → Type v}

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

/-- Reading the updated key from `p.set i v` returns `some v`. -/
theorem set_same (p : PMap A) (i : ι) (v : A i) : p.set i v i = some v := by
  unfold PMap.set
  split
  · rfl
  · rename_i h; exact (h rfl).elim

/-- Reading an untouched key `j ≠ i` from `p.set i v` returns `p j`. -/
theorem set_other (p : PMap A) {i j : ι} (h : j ≠ i) (v : A i) :
    p.set i v j = p j := by
  unfold PMap.set
  split
  · rename_i heq; exact (h heq).elim
  · rfl

/-- Reading the key of `PMap.single i v` returns `some v`. -/
theorem single_same (i : ι) (v : A i) : PMap.single i v i = some v := by
  unfold PMap.single
  split
  · rfl
  · rename_i h; exact (h rfl).elim

/-- Reading any other key `j ≠ i` from `PMap.single i v` returns `none`. -/
theorem single_other {i j : ι} (h : j ≠ i) (v : A i) :
    PMap.single i v j = none := by
  unfold PMap.single
  split
  · rename_i heq; exact (h heq).elim
  · rfl

end PMap

/-! ### Total states and footprints -/

/-- Token-indexed global machine state. -/
abbrev State {Eff : Type u} (Part : Eff → Type v) : Type (max u v) := (e : Eff) → Part e

/-- A small-footprint partial state on a finite list of effect tokens. -/
abbrev Footprint {Eff : Type u} (Part : Eff → Type v) : Type (max u v) := List ((e : Eff) × Part e)

/-- Extract the small footprint `es` from a global state `s`. -/
def readFootprint {Eff : Type u} {Part : Eff → Type v} (s : State Part) (es : List Eff) :
    Footprint Part :=
  es.map fun e => ⟨e, s e⟩

/-- Update a single effect token in a global state. -/
def State.set {Eff : Type u} [DecidableEq Eff] {Part : Eff → Type v}
    (s : State Part) (e : Eff) (v : Part e) : State Part :=
  fun e' => if h : e' = e then h ▸ v else s e'

/-- Apply a small-footprint state update to a global state, framing all untouched tokens. -/
def applyFootprint {Eff : Type u} [DecidableEq Eff] {Part : Eff → Type v}
    (s : State Part) : Footprint Part → State Part
  | [] => s
  | ⟨e, v⟩ :: rest => applyFootprint (s.set e v) rest

/-- Small-footprint operational semantics for a signature `S`.

Each operation receives its input values and only the state parts in `S.effects o`, returning
its output values and updated state parts for `S.effects o`. Where `eval` has no result, the
operation stops the whole run on the inputs that `stopsOn` accepts, and faults on the others. -/
structure OpSem {Ty : Type u} {Eff : Type v} (S : Signature.{u, v, w} Ty Eff)
    (Val : Ty → Type x) (Part : Eff → Type y) : Type (max u v w x y) where
  eval : S.Op → List (Tagged Val) → Footprint Part → Option (List (Tagged Val) × Footprint Part)
  stopsOn : S.Op → List (Tagged Val) → Footprint Part → Bool := fun _ _ _ => false

namespace OpSem

variable {Ty : Type u} {Eff : Type v} {S : Signature.{u, v, w} Ty Eff}
  {Val : Ty → Type x} {Part : Eff → Type y}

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

variable {Eff : Type v} [DecidableEq Eff] {Part : Eff → Type y}

theorem State.set_same (s : State Part) (e : Eff) (v : Part e) :
    s.set e v e = v := by
  simp [State.set]

theorem State.set_other (s : State Part) {e e' : Eff} (h : e' ≠ e) (v : Part e) :
    s.set e v e' = s e' := by
  simp [State.set, h]

omit [DecidableEq Eff] in
/-- Reading a list of tokens from any partial map pointwise equal to `PMap.total s` yields
`readFootprint s es`. -/
theorem PMap.readList_eq_total {p : PState Part} {s : State Part} (h : ∀ e, p e = some (s e)) :
    (es : List Eff) → p.readList es = some (readFootprint s es)
  | [] => rfl
  | e :: es => by
      have ih := PMap.readList_eq_total h es
      have he := h e
      change
        (match p e with
         | none => none
         | some v =>
           match p.readList es with
           | none => none
           | some rest => some (⟨e, v⟩ :: rest)) =
          some (⟨e, s e⟩ :: readFootprint s es)
      generalize p e = opt at he ⊢
      generalize p.readList es = rest at ih ⊢
      cases he
      cases ih
      rfl

omit [DecidableEq Eff] in
/-- Reading a list of tokens from `PMap.total s` yields `readFootprint s es`. -/
theorem PMap.readList_total (s : State Part) (es : List Eff) :
    (PMap.total s).readList es = some (readFootprint s es) :=
  PMap.readList_eq_total (fun _ => rfl) es

omit [DecidableEq Eff] in
/-- Reading a list of tokens from a partial map that owns every token in `es` succeeds with a
footprint whose keys match `es`. -/
theorem PMap.readList_eq_some_of_own {p : PState Part} :
    ∀ (es : List Eff), (∀ e ∈ es, p e ≠ none) →
      ∃ fp, p.readList es = some fp ∧ fp.map Sigma.fst = es
  | [], _ => ⟨[], rfl, rfl⟩
  | e :: es, hown => by
      have he : p e ≠ none := hown e (List.Mem.head _)
      have htail : ∀ e' ∈ es, p e' ≠ none := fun e' hmem => hown e' (List.Mem.tail _ hmem)
      obtain ⟨rest, hrest, hfst⟩ := PMap.readList_eq_some_of_own es htail
      generalize hpe : p e = opt
      cases opt with
      | none => exact (he hpe).elim
      | some v =>
          refine ⟨⟨e, v⟩ :: rest, ?_, congrArg (List.cons e) hfst⟩
          change
            (match p e with
             | none => none
             | some v' =>
               match p.readList es with
               | none => none
               | some r => some (⟨e, v'⟩ :: r)) = some (⟨e, v⟩ :: rest)
          generalize p e = opt' at hpe ⊢
          generalize p.readList es = r at hrest ⊢
          cases hpe
          cases hrest
          rfl

/-- Updating an everywhere-defined partial map matches total state update pointwise. -/
theorem PMap.set_total (s : State Part) (e : Eff) (v : Part e) (e' : Eff) :
    (PMap.total s).set e v e' = PMap.total (s.set e v) e' := by
  unfold PMap.set PMap.total State.set
  split <;> rfl

/-- Writing a footprint starting from any map pointwise equal to `PMap.total s` matches
`applyFootprint s fp` pointwise. -/
theorem PMap.writeList_eq_total :
    ∀ (fp : Footprint Part) {p : PState Part} {s : State Part},
      (∀ e, p e = some (s e)) → ∀ e, p.writeList fp e = some (applyFootprint s fp e)
  | [], _, _, h, e => h e
  | ⟨e₀, v₀⟩ :: rest, p, s, h, e => by
    apply PMap.writeList_eq_total rest (p := p.set e₀ v₀) (s := s.set e₀ v₀)
    intro e'
    unfold PMap.set State.set
    split
    · rfl
    · exact h e'

/-- Writing a footprint to `PMap.total s` matches `applyFootprint s fp` at every token. -/
theorem PMap.writeList_total (s : State Part) (fp : Footprint Part) (e : Eff) :
    (PMap.total s).writeList fp e = some (applyFootprint s fp e) :=
  PMap.writeList_eq_total fp (fun _ => rfl) e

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

omit [DecidableEq Eff] in
/-- Extracting `Sigma.fst` from `readFootprint s es` recovers `es` without axioms. -/
theorem readFootprint_fst (s : State Part) :
    (es : List Eff) → (readFootprint s es).map Sigma.fst = es
  | [] => rfl
  | e :: es => congrArg (List.cons e) (readFootprint_fst s es)

variable {Ty : Type u} {S : Signature.{u, v, w} Ty Eff} {Val : Ty → Type x}

/-- Pointwise simulation relation between a partial-state outcome on `PMap.total` and a total-state outcome. -/
def OutcomeEqTotal {α : Type w'} :
    Outcome (α × PState Part) → Outcome (α × State Part) → Prop
  | .ok (outs, p'), .ok (outs', s') => outs = outs' ∧ ∀ e, p' e = some (s' e)
  | .ok _, .stop => False
  | .ok _, .fault => False
  | .stop, .ok _ => False
  | .stop, .stop => True
  | .stop, .fault => False
  | .fault, .ok _ => False
  | .fault, .stop => False
  | .fault, .fault => True

/-- Stepping on any partial map pointwise equal to `PMap.total s` simulates `stepOutcome` on `s`
up to pointwise totality (composable across multiple steps without `funext`). -/
theorem OpSem.stepPartial_eq_total (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) {p : PState Part} {s : State Part}
    (h : ∀ e, p e = some (s e)) :
    OutcomeEqTotal (sem.stepPartial o args p) (sem.stepOutcome o args s) := by
  unfold OpSem.stepPartial OpSem.stepOutcome
  have hr := PMap.readList_eq_total h (S.effects o)
  generalize p.readList (S.effects o) = opt at hr ⊢
  cases hr
  dsimp only
  cases sem.outcome o args (readFootprint s (S.effects o)) with
  | ok res =>
    cases res with
    | mk outs fp' => exact ⟨rfl, PMap.writeList_eq_total fp' h⟩
  | stop => exact True.intro
  | fault => exact True.intro

/-- Stepping on `PMap.total s` simulates `stepOutcome` on `s` up to pointwise totality. -/
theorem OpSem.stepPartial_total (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (s : State Part) :
    OutcomeEqTotal (sem.stepPartial o args (PMap.total s)) (sem.stepOutcome o args s) :=
  sem.stepPartial_eq_total o args (fun _ => rfl)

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
  have h := hp o args _ hargs (readFootprint_fst s (S.effects o))
  unfold OpSem.stepOutcome
  cases ho : sem.outcome o args (readFootprint s (S.effects o)) with
  | ok _ => intro hcontra; cases hcontra
  | stop => intro hcontra; cases hcontra
  | fault => exact fun _ => h ho

/-- Progress ensures `stepPartial` does not fault on any partial map pointwise equal to
`PMap.total s`. -/
theorem OpSem.Progress.stepPartial_eq_total_ne_fault {sem : OpSem S Val Part} (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    {p : PState Part} {s : State Part} (h : ∀ e, p e = some (s e)) :
    sem.stepPartial o args p ≠ .fault := by
  have hsim := sem.stepPartial_eq_total o args h
  have hnf := hp.stepOutcome_ne_fault hargs s
  generalize sem.stepPartial o args p = o1 at hsim ⊢
  generalize sem.stepOutcome o args s = o2 at hsim hnf
  intro hflt
  cases hflt
  cases o2 with
  | ok _ => exact hsim
  | stop => exact hsim
  | fault => exact hnf rfl

/-- Progress ensures `stepPartial` does not fault on any total state `PMap.total s`. -/
theorem OpSem.Progress.stepPartial_total_ne_fault {sem : OpSem S Val Part} (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    (s : State Part) : sem.stepPartial o args (PMap.total s) ≠ .fault :=
  hp.stepPartial_eq_total_ne_fault hargs (fun _ => rfl)

/-- Progress ensures small-footprint `stepPartial` does not fault whenever `p` owns every effect
token of `o`. -/
theorem OpSem.Progress.stepPartial_ne_fault {sem : OpSem S Val Part} (hp : sem.Progress)
    {o : S.Op} {args : List (Tagged Val)} (hargs : TypedVals (S.inVals o) args)
    {p : PState Part} (hown : ∀ e ∈ S.effects o, p e ≠ none) :
    sem.stepPartial o args p ≠ .fault := by
  obtain ⟨fp, hread, hfst⟩ := PMap.readList_eq_some_of_own (p := p) (S.effects o) hown
  have hnf := hp o args fp hargs hfst
  unfold OpSem.stepPartial
  generalize p.readList (S.effects o) = r at hread ⊢
  cases hread
  dsimp only
  cases ho : sem.outcome o args fp with
  | ok _ => intro hc; cases hc
  | stop => intro hc; cases hc
  | fault => exact fun _ => hnf ho

end GlobalStateLaws

end Sonatina
