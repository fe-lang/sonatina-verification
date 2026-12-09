import Sonatina.Signature

/-!
# Separation algebras and the semantics of operations

Machine states form a separation algebra `(Σ, •, ε)`: a cancellative partial commutative monoid
(`SepAlg`, `LawfulSepAlg`) with the separating conjunction `∗`, the separating implication `−∗`,
local commands, fault-avoiding triples, and the frame rule (`SepAlg.Triple.frame`). Two local
commands that run without fault on separate parts of a state commute (`SepAlg.Local.commute`).

One instance serves both tiers of state. A partial map `PMap A` owns a part of type `A i` at
some of the indices `i`, and two partial maps join when no index has two owners.

- **Static tier.** `PState Part` has the effect tokens as indices. An operation of a signature
  runs on the parts of its declared tokens (`OpSem.stepPartial`), a lawful operation is a local
  command (`OpSem.stepPartial_local`), and two operations with disjoint tokens commute on a
  total state (`OpSem.stepOutcome_comm`).
- **Dynamic tier.** `Heap Key Val` has the keys inside one coarse token as indices. The
  assertion `i ↦ v₁ ∗ j ↦ v₂` gives `i ≠ j` (`PMap.pointsTo_star_ne`), and a write at `i`
  commutes with a read at `j ≠ i` (`PMap.store_load_comm`).

A total state `State Part` is the partial state that owns each token (`PMap.total`), and the
step of an operation on a total state (`OpSem.stepOutcome`) is its step on that partial state
(`OpSem.stepPartial_total`).

A command has three outcomes: a result with a final state, a stop of the whole run with no
final state, and a fault. An operation with no result stops where `OpSem.stopsOn` holds, and
faults on each other input.

Sources: Calcagno, O'Hearn, Yang, "Local Action and Abstract Separation Logic", LICS 2007;
Reynolds, "Separation Logic: A Logic for Shared Mutable Data Structures", LICS 2002;
Yang, O'Hearn, "A Semantic Basis for Local Reasoning", FoSSaCS 2002.
-/

set_option autoImplicit false

namespace Sonatina

/-- A dynamically tagged value carrying its type tag `t : Ty` and payload `Val t`. -/
abbrev Tagged {Ty : Type} (Val : Ty → Type) : Type := (t : Ty) × Val t

/-- A typed list of values matches a list of value types `ts`. -/
def TypedVals {Ty : Type} {Val : Ty → Type} : List Ty → List (Tagged Val) → Prop
  | [], [] => True
  | t :: ts, v :: vs => v.1 = t ∧ TypedVals ts vs
  | _, _ => False

/-! ### Outcomes and commands -/

/-- The outcome of a command: a result, a stop of the whole run, or a fault. -/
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

theorem map_injective {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {x y : Outcome α} (h : x.map f = y.map f) : x = y := by
  cases x with
  | ok a =>
    cases y with
    | ok b =>
      simp only [map, ok.injEq] at h
      rw [hf a b h]
    | stop => simp [map] at h
    | fault => simp [map] at h
  | stop => cases y <;> simp [map] at h ⊢
  | fault => cases y <;> simp [map] at h ⊢

end Outcome

/-- A deterministic command on states `St` with results in `α`. -/
abbrev Cmd (St α : Type) : Type := St → Outcome (α × St)

namespace Cmd

variable {St St' α β : Type}

/-- Two commands in sequence, with both results. -/
def andThen (c₁ : Cmd St α) (c₂ : Cmd St β) : Cmd St (α × β) := fun s =>
  match c₁ s with
  | .ok (a, s₁) =>
    match c₂ s₁ with
    | .ok (b, s₂) => .ok ((a, b), s₂)
    | .stop => .stop
    | .fault => .fault
  | .stop => .stop
  | .fault => .fault

/-- A sequence of two commands agrees with an embedding of states that each command agrees
with. -/
theorem andThen_embed (emb : St → St') {c₁ : Cmd St α} {c₂ : Cmd St β}
    {d₁ : Cmd St' α} {d₂ : Cmd St' β}
    (h₁ : ∀ s, d₁ (emb s) = (c₁ s).map fun r => (r.1, emb r.2))
    (h₂ : ∀ s, d₂ (emb s) = (c₂ s).map fun r => (r.1, emb r.2)) (s : St) :
    d₁.andThen d₂ (emb s) = (c₁.andThen c₂ s).map fun r => (r.1, emb r.2) := by
  unfold andThen
  rw [h₁ s]
  cases c₁ s with
  | ok r =>
    obtain ⟨a, s₁⟩ := r
    simp only [Outcome.map]
    rw [h₂ s₁]
    cases c₂ s₁ with
    | ok r₂ => rfl
    | stop => rfl
    | fault => rfl
  | stop => rfl
  | fault => rfl

end Cmd

/-! ### Separation algebras -/

/-- A separation algebra `(Σ, •, ε)` on the states `St`. `sep a b c` says that the parts `a`
and `b` are disjoint and that `c` is their join `a • b`, and `emp` is the empty part `ε`. -/
class SepAlg (St : Type) where
  sep : St → St → St → Prop
  emp : St

/-- The laws of a cancellative partial commutative monoid, for the join as a relation. -/
class LawfulSepAlg (St : Type) [SepAlg St] : Prop where
  comm {a b c : St} : SepAlg.sep a b c → SepAlg.sep b a c
  assoc {a b ab c abc : St} : SepAlg.sep a b ab → SepAlg.sep ab c abc →
    ∃ bc, SepAlg.sep b c bc ∧ SepAlg.sep a bc abc
  emp_left (a : St) : SepAlg.sep SepAlg.emp a a
  emp_left_eq {a b : St} : SepAlg.sep SepAlg.emp a b → a = b
  functional {a b c c' : St} : SepAlg.sep a b c → SepAlg.sep a b c' → c = c'
  cancel {a b b' c : St} : SepAlg.sep a b c → SepAlg.sep a b' c → b = b'

namespace SepAlg

variable {St : Type} [SepAlg St]

/-- The separating conjunction: the state is the join of a part with `P` and a part with `Q`. -/
def star (P Q : St → Prop) : St → Prop := fun s => ∃ a b, sep a b s ∧ P a ∧ Q b

/-- The separating implication: each join of the state with a part with `P` has `Q`. -/
def wand (P Q : St → Prop) : St → Prop := fun a => ∀ b ab, sep a b ab → P b → Q ab

/-- The assertion of the empty part. -/
def Emp : St → Prop := fun s => s = emp

@[inherit_doc] scoped infixr:35 " ∗ " => star
@[inherit_doc] scoped infixr:25 " −∗ " => wand

theorem star_comm [LawfulSepAlg St] (P Q : St → Prop) (s : St) : (P ∗ Q) s ↔ (Q ∗ P) s :=
  ⟨fun ⟨a, b, h, hP, hQ⟩ => ⟨b, a, LawfulSepAlg.comm h, hQ, hP⟩,
    fun ⟨a, b, h, hQ, hP⟩ => ⟨b, a, LawfulSepAlg.comm h, hP, hQ⟩⟩

theorem star_assoc [LawfulSepAlg St] (P Q R : St → Prop) (s : St) :
    ((P ∗ Q) ∗ R) s ↔ (P ∗ (Q ∗ R)) s := by
  constructor
  · rintro ⟨pq, r, h, ⟨p, q, hpq, hP, hQ⟩, hR⟩
    obtain ⟨qr, hqr, hs⟩ := LawfulSepAlg.assoc hpq h
    exact ⟨p, qr, hs, hP, q, r, hqr, hQ, hR⟩
  · rintro ⟨p, qr, h, hP, q, r, hqr, hQ, hR⟩
    obtain ⟨qp, hqp, hs⟩ := LawfulSepAlg.assoc (LawfulSepAlg.comm hqr) (LawfulSepAlg.comm h)
    exact ⟨qp, r, LawfulSepAlg.comm hs, ⟨p, q, LawfulSepAlg.comm hqp, hP, hQ⟩, hR⟩

theorem emp_star [LawfulSepAlg St] (P : St → Prop) (s : St) : (Emp ∗ P) s ↔ P s := by
  constructor
  · rintro ⟨a, b, h, ha, hP⟩
    have ha : a = emp := ha
    subst ha
    exact LawfulSepAlg.emp_left_eq h ▸ hP
  · intro hP
    exact ⟨emp, s, LawfulSepAlg.emp_left s, rfl, hP⟩

/-- The separating implication is the right adjoint of the separating conjunction. -/
theorem star_wand (P Q R : St → Prop) :
    (∀ s, (P ∗ Q) s → R s) ↔ (∀ s, P s → (Q −∗ R) s) :=
  ⟨fun h a hP b ab hsep hQ => h ab ⟨a, b, hsep, hP, hQ⟩,
    fun h _ ⟨a, b, hsep, hP, hQ⟩ => h a hP b _ hsep hQ⟩

variable {α β : Type}

/-- A local command: a run without fault on a part of a state is the run on the state, and it
leaves the rest of the state as it is. This is safety monotonicity with the frame property, for
a deterministic command. -/
structure Local (c : Cmd St α) : Prop where
  ok : ∀ {s f sf s' : St} {a : α}, c s = .ok (a, s') → sep s f sf →
    ∃ sf', c sf = .ok (a, sf') ∧ sep s' f sf'
  stop : ∀ {s f sf : St}, c s = .stop → sep s f sf → c sf = .stop

/-- The triple `{P} c {Q}`: from a state with `P` the command has no fault, and a result `a`
comes with a final state with `Q a`. A stop has no final state. -/
def Triple (P : St → Prop) (c : Cmd St α) (Q : α → St → Prop) : Prop :=
  ∀ s, P s →
    match c s with
    | .ok (a, s') => Q a s'
    | .stop => True
    | .fault => False

/-- The frame rule: `{P} c {Q}` gives `{P ∗ R} c {Q ∗ R}` for a local command. -/
theorem Triple.frame {P : St → Prop} {c : Cmd St α} {Q : α → St → Prop}
    (h : Triple P c Q) (loc : Local c) (R : St → Prop) :
    Triple (P ∗ R) c (fun a => Q a ∗ R) := by
  intro s ⟨p, r, hsep, hP, hR⟩
  have hp := h p hP
  cases hc : c p with
  | ok res =>
    obtain ⟨a, p'⟩ := res
    rw [hc] at hp
    obtain ⟨s', hs', hsep'⟩ := loc.ok hc hsep
    rw [hs']
    exact ⟨p', r, hsep', hp, hR⟩
  | stop =>
    rw [loc.stop hc hsep]
    trivial
  | fault =>
    rw [hc] at hp
    exact hp.elim

/-- Two local commands that run without fault on separate parts of a state commute: the two
orders have the same outcome, with the same results and the same final state. -/
theorem Local.commute [LawfulSepAlg St] {c₁ : Cmd St α} {c₂ : Cmd St β}
    (l₁ : Local c₁) (l₂ : Local c₂) {s₁ s₂ s : St} (hsep : sep s₁ s₂ s)
    (h₁ : c₁ s₁ ≠ .fault) (h₂ : c₂ s₂ ≠ .fault) :
    c₁.andThen c₂ s = (c₂.andThen c₁ s).map fun r => (r.1.swap, r.2) := by
  have hsep' := LawfulSepAlg.comm hsep
  cases e₁ : c₁ s₁ with
  | fault => exact (h₁ e₁).elim
  | stop =>
    have hs : c₁ s = .stop := l₁.stop e₁ hsep
    cases e₂ : c₂ s₂ with
    | fault => exact (h₂ e₂).elim
    | stop =>
      have hs₂ : c₂ s = .stop := l₂.stop e₂ hsep'
      simp only [Cmd.andThen, hs, hs₂, Outcome.map]
    | ok r₂ =>
      obtain ⟨b, s₂'⟩ := r₂
      obtain ⟨t, ht, htsep⟩ := l₂.ok e₂ hsep'
      have hst : c₁ t = .stop := l₁.stop e₁ (LawfulSepAlg.comm htsep)
      simp only [Cmd.andThen, hs, ht, hst, Outcome.map]
  | ok r₁ =>
    obtain ⟨a, s₁'⟩ := r₁
    obtain ⟨t, ht, htsep⟩ := l₁.ok e₁ hsep
    cases e₂ : c₂ s₂ with
    | fault => exact (h₂ e₂).elim
    | stop =>
      have hst : c₂ t = .stop := l₂.stop e₂ (LawfulSepAlg.comm htsep)
      have hs₂ : c₂ s = .stop := l₂.stop e₂ hsep'
      simp only [Cmd.andThen, ht, hst, hs₂, Outcome.map]
    | ok r₂ =>
      obtain ⟨b, s₂'⟩ := r₂
      obtain ⟨u, hu, husep⟩ := l₂.ok e₂ (LawfulSepAlg.comm htsep)
      obtain ⟨v, hv, hvsep⟩ := l₂.ok e₂ hsep'
      obtain ⟨w, hw, hwsep⟩ := l₁.ok e₁ (LawfulSepAlg.comm hvsep)
      have huw : u = w := LawfulSepAlg.functional husep (LawfulSepAlg.comm hwsep)
      simp only [Cmd.andThen, ht, hu, hv, hw, Outcome.map, huw, Prod.swap]

end SepAlg

open SepAlg

/-! ### Partial maps: the separation algebra of both tiers -/

/-- A partial map: a part of type `A i` at each index `i` that the map owns. -/
abbrev PMap {ι : Type} (A : ι → Type) : Type := (i : ι) → Option (A i)

/-- The static tier: a partial state owns the parts of some effect tokens. -/
abbrev PState {Eff : Type} (Part : Eff → Type) : Type := PMap Part

/-- The dynamic tier: a partial map from the keys inside one coarse token to values. -/
abbrev Heap (Key Val : Type) : Type := PMap fun _ : Key => Val

/-- The join of two cells with one owner at most. -/
inductive ExclJoin {α : Type} : Option α → Option α → Option α → Prop where
  | left (a : Option α) : ExclJoin a none a
  | right (a : Option α) : ExclJoin none a a

namespace ExclJoin

variable {α : Type} {a b b' c c' ab abc : Option α}

theorem comm (h : ExclJoin a b c) : ExclJoin b a c := by
  cases h
  · exact .right _
  · exact .left _

theorem assoc (h₁ : ExclJoin a b ab) (h₂ : ExclJoin ab c abc) :
    ExclJoin b c (b.or c) ∧ ExclJoin a (b.or c) abc := by
  cases h₁ with
  | left a =>
    cases h₂ with
    | left => exact ⟨.right _, .left _⟩
    | right c => exact ⟨.right _, .right _⟩
  | right b =>
    cases h₂ with
    | left =>
      exact match b with
        | none => ⟨.left _, .right _⟩
        | some _ => ⟨.left _, .right _⟩
    | right c => exact ⟨.right _, .right _⟩

theorem emp_left_eq (h : ExclJoin none a b) : a = b := by
  cases h <;> rfl

theorem functional (h₁ : ExclJoin a b c) (h₂ : ExclJoin a b c') : c = c' := by
  cases h₁ <;> cases h₂ <;> rfl

theorem cancel (h₁ : ExclJoin a b c) (h₂ : ExclJoin a b' c) : b = b' := by
  cases h₁ <;> cases h₂ <;> rfl

/-- An owned cell joins with an empty cell only, and the join is the owned cell. -/
theorem of_owned (h : ExclJoin a b c) (ha : a ≠ none) : b = none ∧ c = a := by
  cases h
  · exact ⟨rfl, rfl⟩
  · exact (ha rfl).elim

end ExclJoin

instance {ι : Type} {A : ι → Type} : SepAlg (PMap A) where
  sep p q r := ∀ i, ExclJoin (p i) (q i) (r i)
  emp := fun _ => none

instance {ι : Type} {A : ι → Type} : LawfulSepAlg (PMap A) where
  comm h i := (h i).comm
  assoc {_ b _ c _} h₁ h₂ :=
    ⟨fun i => (b i).or (c i), fun i => ((h₁ i).assoc (h₂ i)).1, fun i => ((h₁ i).assoc (h₂ i)).2⟩
  emp_left p i := .right (p i)
  emp_left_eq h := funext fun i => (h i).emp_left_eq
  functional h₁ h₂ := funext fun i => (h₁ i).functional (h₂ i)
  cancel h₁ h₂ := funext fun i => (h₁ i).cancel (h₂ i)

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

/-- Read the part at `i`. A map that does not own `i` gives a fault. -/
def load (i : ι) : Cmd (PMap A) (A i) := fun p =>
  match p i with
  | some v => .ok (v, p)
  | none => .fault

theorem total_injective {s s' : (i : ι) → A i} (h : total s = total s') : s = s' :=
  funext fun i => Option.some.inj (congrFun h i)

/-- A partial map is the join of its part at the kept indices and its part at the others. -/
theorem sep_restrict (p : PMap A) (keep : ι → Bool) :
    sep (p.restrict keep) (p.restrict fun i => !keep i) p := by
  intro i
  show ExclJoin (p.restrict keep i) (p.restrict (fun i => !keep i) i) (p i)
  simp only [restrict]
  cases keep i
  · exact .right _
  · exact .left _

theorem readList_congr {p q : PMap A} {is : List ι} (h : ∀ i ∈ is, p i = q i) :
    p.readList is = q.readList is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [readList]
    rw [h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem i hj)]

/-- A partial map owns each index of a list that it reads. -/
theorem readList_owned {p : PMap A} {is : List ι} {fp : List ((i : ι) × A i)}
    (h : p.readList is = some fp) : ∀ i ∈ is, p i ≠ none := by
  induction is generalizing fp with
  | nil => intro i hi; cases hi
  | cons j is ih =>
    intro i hi
    simp only [readList] at h
    cases hj : p j with
    | none => simp [hj] at h
    | some v =>
      cases hr : p.readList is with
      | none => simp [hj, hr] at h
      | some rest =>
        cases List.mem_cons.mp hi with
        | inl heq => rw [heq, hj]; exact Option.some_ne_none v
        | inr hmem => exact ih hr i hmem

theorem readList_total (s : (i : ι) → A i) (is : List ι) :
    (total s).readList is = some (is.map fun i => ⟨i, s i⟩) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [readList, total, List.map_cons] at ih ⊢; rw [ih]

/-- A read of owned indices is the same read on each extension of the map. -/
theorem readList_sep {p f pf : PMap A} (hsep : sep p f pf) {is : List ι}
    {fp : List ((i : ι) × A i)} (h : p.readList is = some fp) : pf.readList is = some fp := by
  rw [← h]
  exact readList_congr fun i hi => ((hsep i).of_owned (readList_owned h i hi)).2

theorem load_local (i : ι) : Local (load (A := A) i) where
  ok := by
    intro s f sf s' a h hsep
    unfold load at h ⊢
    cases hs : s i with
    | none => simp [hs] at h
    | some v =>
      simp only [hs, Outcome.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsf : sf i = some v := by
        rw [((hsep i).of_owned (by rw [hs]; exact Option.some_ne_none v)).2, hs]
      exact ⟨sf, by simp [hsf], hsep⟩
  stop := by
    intro s f sf h hsep
    unfold load at h
    cases hs : s i <;> simp [hs] at h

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

/-- Write the part at `i`. A map that does not own `i` gives a fault. -/
def store (i : ι) (v : A i) : Cmd (PMap A) Unit := fun p =>
  match p i with
  | some _ => .ok ((), p.set i v)
  | none => .fault

/-- `i ↦ v`: the state owns the index `i` only, and has the part `v` there. -/
def pointsTo (i : ι) (v : A i) : PMap A → Prop := fun p => p = single i v

theorem single_self (i : ι) (v : A i) : single i v i = some v := by
  simp [single]

theorem set_self (p : PMap A) (i : ι) (v : A i) : p.set i v i = some v := by
  simp [set]

theorem set_other (p : PMap A) {i j : ι} (h : j ≠ i) (v : A i) : p.set i v j = p j := by
  simp [set, h]

theorem set_single (i : ι) (w v : A i) : (single i w).set i v = single i v := by
  funext j
  by_cases h : j = i <;> simp [set, single, h]

/-- Two parts with one owned index each join only when the indices differ. -/
theorem pointsTo_star_ne {i j : ι} {v₁ : A i} {v₂ : A j} {p : PMap A}
    (h : (pointsTo i v₁ ∗ pointsTo j v₂) p) : i ≠ j := by
  intro hij
  obtain ⟨a, b, hsep, ha, hb⟩ := h
  subst hij
  have ha : a = single i v₁ := ha
  have hb : b = single i v₂ := hb
  have hi := hsep i
  rw [ha, hb, single_self, single_self] at hi
  cases hi

theorem set_sep {p f pf : PMap A} (hsep : sep p f pf) {i : ι} (hi : p i ≠ none) (v : A i) :
    sep (p.set i v) f (pf.set i v) := by
  intro j
  show ExclJoin (p.set i v j) (f j) (pf.set i v j)
  by_cases h : j = i
  · subst h
    rw [set_self, set_self, ((hsep j).of_owned hi).1]
    exact .left _
  · rw [set_other p h, set_other pf h]
    exact hsep j

theorem set_owned (p : PMap A) (i : ι) (v : A i) {j : ι} (hj : p j ≠ none) :
    p.set i v j ≠ none := by
  by_cases h : j = i
  · subst h
    rw [set_self]
    exact Option.some_ne_none v
  · rw [set_other p h]
    exact hj

/-- A write of owned indices leaves the rest of the state as it is. -/
theorem writeList_sep {p f pf : PMap A} (hsep : sep p f pf) {fp : List ((i : ι) × A i)}
    (h : ∀ x ∈ fp, p x.1 ≠ none) : sep (p.writeList fp) f (pf.writeList fp) := by
  induction fp generalizing p pf with
  | nil => exact hsep
  | cons x rest ih =>
    obtain ⟨i, v⟩ := x
    simp only [writeList]
    exact ih (set_sep hsep (h ⟨i, v⟩ (List.mem_cons_self ..)) v) fun y hy =>
      set_owned p i v (h y (List.mem_cons_of_mem _ hy))

theorem store_local (i : ι) (v : A i) : Local (store i v) where
  ok := by
    intro s f sf s' a h hsep
    unfold store at h ⊢
    cases hs : s i with
    | none => simp [hs] at h
    | some w =>
      simp only [hs, Outcome.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hown : s i ≠ none := by rw [hs]; exact Option.some_ne_none w
      have hsf : sf i = some w := by rw [((hsep i).of_owned hown).2, hs]
      exact ⟨sf.set i v, by simp [hsf], set_sep hsep hown v⟩
  stop := by
    intro s f sf h hsep
    unfold store at h
    cases hs : s i <;> simp [hs] at h

/-- The small axiom of a read: `{i ↦ v} load i {r. r = v ∧ i ↦ v}`. -/
theorem load_triple (i : ι) (v : A i) :
    Triple (pointsTo i v) (load i) (fun r p => r = v ∧ pointsTo i v p) := by
  intro s hs
  have hs : s = single i v := hs
  subst hs
  simp only [load, single_self]
  exact ⟨trivial, rfl⟩

/-- The small axiom of a write: `{i ↦ w} store i v {i ↦ v}`. -/
theorem store_triple (i : ι) (w v : A i) :
    Triple (pointsTo i w) (store i v) (fun _ => pointsTo i v) := by
  intro s hs
  have hs : s = single i w := hs
  subst hs
  simp only [store, single_self]
  exact set_single i w v

/-- A write at `i` commutes with a read at another index `j`, in a state that owns both. -/
theorem store_load_comm {p : PMap A} {i j : ι} (hij : i ≠ j) {w : A i} {u : A j}
    (hi : p i = some w) (hj : p j = some u) (v : A i) :
    (store i v).andThen (load j) p =
      ((load j).andThen (store i v) p).map fun r => (r.1.swap, r.2) := by
  refine Local.commute (store_local i v) (load_local j)
    (sep_restrict p fun k => decide (k = i)) ?_ ?_
  · simp [store, restrict, hi]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [load, restrict, hji, hj]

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

/-- Update a single effect token in a global state (using boolean equality on `Eff`). -/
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

/-- One operation as a command on total states, with its three outcomes. -/
def stepOutcome [DecidableEq Eff] (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) : Cmd (State Part) (List (Tagged Val)) := fun s =>
  match sem.outcome o args (readFootprint s (S.effects o)) with
  | .ok (outs, fp') => .ok (outs, applyFootprint s fp')
  | .stop => .stop
  | .fault => .fault

/-- One operation as a command on partial states: it reads the parts of its declared tokens,
and a state that does not own one of them gives a fault. -/
def stepPartial [DecidableEq Eff] (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) : Cmd (PState Part) (List (Tagged Val)) := fun p =>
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

/-! ### Frame and commutation theorems (in `Prop`) -/

section FrameLaws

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

/-- A write on the partial state of a total state is the write on the total state. -/
theorem PMap.set_total (s : State Part) (e : Eff) (v : Part e) :
    (PMap.total s).set e v = PMap.total (s.set e v) := by
  funext e'
  by_cases h : e' = e <;> simp [PMap.set, PMap.total, State.set, h]

theorem PMap.writeList_total (s : State Part) (fp : Footprint Part) :
    (PMap.total s).writeList fp = PMap.total (applyFootprint s fp) := by
  induction fp generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨e, v⟩ := p
    simp only [PMap.writeList, applyFootprint]
    rw [PMap.set_total, ih]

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

/-- The step on the partial state of a total state is the step on the total state. -/
theorem OpSem.stepPartial_total (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (s : State Part) :
    sem.stepPartial o args (PMap.total s) =
      (sem.stepOutcome o args s).map fun r => (r.1, PMap.total r.2) := by
  have hr : (PMap.total s).readList (S.effects o) = some (readFootprint s (S.effects o)) :=
    PMap.readList_total s _
  unfold OpSem.stepPartial OpSem.stepOutcome
  simp only [hr]
  cases sem.outcome o args (readFootprint s (S.effects o)) with
  | ok r => simp only [Outcome.map, PMap.writeList_total]
  | stop => rfl
  | fault => rfl

/-- A partial state that owns the declared tokens of an operation gives no fault where the
operation has none on their parts. -/
theorem OpSem.stepPartial_ne_fault (sem : OpSem S Val Part) {o : S.Op}
    {args : List (Tagged Val)} {p : PState Part} {fp : Footprint Part}
    (hr : p.readList (S.effects o) = some fp) (h : sem.outcome o args fp ≠ .fault) :
    sem.stepPartial o args p ≠ .fault := by
  unfold OpSem.stepPartial
  simp only [hr]
  cases ho : sem.outcome o args fp with
  | ok r => simp
  | stop => simp
  | fault => exact (h ho).elim

/-- A lawful operation is a local command on partial states. -/
theorem OpSem.stepPartial_local (sem : OpSem S Val Part) (hlaw : sem.Lawful) (o : S.Op)
    (args : List (Tagged Val)) : Local (sem.stepPartial o args) where
  ok := by
    intro s f sf s' a h hsep
    unfold OpSem.stepPartial at h ⊢
    cases hr : s.readList (S.effects o) with
    | none => simp [hr] at h
    | some fp =>
      simp only [hr] at h
      simp only [PMap.readList_sep hsep hr]
      cases ho : sem.outcome o args fp with
      | ok r =>
        obtain ⟨outs, fp'⟩ := r
        simp only [ho, Outcome.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have heval := (sem.outcome_eq_ok_iff o args fp (outs, fp')).mp ho
        exact ⟨sf.writeList fp', rfl, PMap.writeList_sep hsep fun x hx =>
          PMap.readList_owned hr x.1 (hlaw.footprint_sub o args fp outs fp' heval x hx)⟩
      | stop => simp [ho] at h
      | fault => simp [ho] at h
  stop := by
    intro s f sf h hsep
    unfold OpSem.stepPartial at h ⊢
    cases hr : s.readList (S.effects o) with
    | none => simp [hr] at h
    | some fp =>
      simp only [hr] at h
      simp only [PMap.readList_sep hsep hr]
      cases ho : sem.outcome o args fp with
      | ok r => simp [ho] at h
      | stop => rfl
      | fault => simp [ho] at h

/-- The small-footprint frame rule of an operation: `{P} o {Q}` gives `{P ∗ R} o {Q ∗ R}`. -/
theorem OpSem.frame (sem : OpSem S Val Part) (hlaw : sem.Lawful) {o : S.Op}
    {args : List (Tagged Val)} {P : PState Part → Prop}
    {Q : List (Tagged Val) → PState Part → Prop}
    (h : Triple P (sem.stepPartial o args) Q) (R : PState Part → Prop) :
    Triple (P ∗ R) (sem.stepPartial o args) (fun outs => Q outs ∗ R) :=
  h.frame (sem.stepPartial_local hlaw o args) R

/-- Two operations with disjoint effect tokens commute on a total state where neither has a
fault: the two orders have the same outcome, with the same results and the same final state. -/
theorem OpSem.stepOutcome_comm (sem : OpSem S Val Part) (hlaw : sem.Lawful) {o₁ o₂ : S.Op}
    (hdisj : S.DisjointEff o₁ o₂) (args₁ args₂ : List (Tagged Val)) (s : State Part)
    (h₁ : sem.stepOutcome o₁ args₁ s ≠ .fault) (h₂ : sem.stepOutcome o₂ args₂ s ≠ .fault) :
    (sem.stepOutcome o₁ args₁).andThen (sem.stepOutcome o₂ args₂) s =
      ((sem.stepOutcome o₂ args₂).andThen (sem.stepOutcome o₁ args₁) s).map
        fun r => (r.1.swap, r.2) := by
  let keep : Eff → Bool := fun e => decide (e ∈ S.effects o₁)
  have hne : ∀ (o : S.Op) (args : List (Tagged Val)), sem.stepOutcome o args s ≠ .fault →
      sem.outcome o args (readFootprint s (S.effects o)) ≠ .fault := by
    intro o args h ho
    exact h (by unfold OpSem.stepOutcome; rw [ho])
  have hp₁ : sem.stepPartial o₁ args₁ ((PMap.total s).restrict keep) ≠ .fault := by
    refine sem.stepPartial_ne_fault ?_ (hne o₁ args₁ h₁)
    refine (PMap.readList_congr fun e he => ?_).trans (PMap.readList_total s _)
    simp [PMap.restrict, keep, he]
  have hp₂ : sem.stepPartial o₂ args₂ ((PMap.total s).restrict fun e => !keep e) ≠ .fault := by
    refine sem.stepPartial_ne_fault ?_ (hne o₂ args₂ h₂)
    refine (PMap.readList_congr fun e he => ?_).trans (PMap.readList_total s _)
    have hnot : e ∉ S.effects o₁ := fun h => hdisj e h he
    simp [PMap.restrict, keep, hnot]
  have hc := Local.commute (sem.stepPartial_local hlaw o₁ args₁)
    (sem.stepPartial_local hlaw o₂ args₂) (PMap.sep_restrict (PMap.total s) keep) hp₁ hp₂
  rw [Cmd.andThen_embed PMap.total (sem.stepPartial_total o₁ args₁)
      (sem.stepPartial_total o₂ args₂),
    Cmd.andThen_embed PMap.total (sem.stepPartial_total o₂ args₂)
      (sem.stepPartial_total o₁ args₁), Outcome.map_map] at hc
  refine Outcome.map_injective (f := fun r => (r.1, PMap.total r.2)) ?_ ?_
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (PMap.total_injective hab.2)
  · rw [hc, Outcome.map_map]

end FrameLaws

end Sonatina
