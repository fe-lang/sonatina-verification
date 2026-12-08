import Sonatina.Signature

/-!
# Partial-state separation semantics and operation interpretation

Machine states are modeled as token-indexed state maps `State Part := (e : Eff) → Part e`.
Operations are interpreted with **small-footprint** semantics: an operation `o` only reads and
writes the state parts in `S.effects o`.

Lifting a small-footprint step to the full machine state (`applyFootprint`) automatically leaves
every token outside `S.effects o` untouched (the static Frame Rule). Two operations with disjoint
effect footprints therefore commute on the global state.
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
its output values and updated state parts for `S.effects o`. -/
structure OpSem {Ty Eff : Type} (S : Signature Ty Eff) (Val : Ty → Type) (Part : Eff → Type) where
  eval : S.Op → List (Tagged Val) → Footprint Part → Option (List (Tagged Val) × Footprint Part)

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

/-- Execute one operation on a full global state via its small-footprint semantics. -/
def stepGlobal [DecidableEq Eff] (sem : OpSem S Val Part) (o : S.Op)
    (args : List (Tagged Val)) (s : State Part) :
    Option (List (Tagged Val) × State Part) :=
  match sem.eval o args (readFootprint s (S.effects o)) with
  | none => none
  | some (outs, fp') => some (outs, applyFootprint s fp')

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

theorem State.set_comm (s : State Part) {e₁ e₂ : Eff} (h : e₁ ≠ e₂)
    (v₁ : Part e₁) (v₂ : Part e₂) :
    (s.set e₁ v₁).set e₂ v₂ = (s.set e₂ v₂).set e₁ v₁ := by
  funext e
  by_cases h1 : e = e₁
  · subst h1
    simp [State.set, h]
  · by_cases h2 : e = e₂
    · subst h2
      simp [State.set, h1]
    · simp [State.set, h1, h2]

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

/-- Reading a footprint after applying a disjoint footprint yields the exact same partial state. -/
theorem readFootprint_applyFootprint_disjoint (s : State Part) (fp : Footprint Part)
    (es : List Eff) (hdisj : ∀ p ∈ fp, p.1 ∉ es) :
    readFootprint (applyFootprint s fp) es = readFootprint s es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [readFootprint, List.map_cons]
    have he : ∀ p ∈ fp, p.1 ≠ e := fun p hp hpe => hdisj p hp (hpe ▸ List.mem_cons_self ..)
    have hes : ∀ p ∈ fp, p.1 ∉ es := fun p hp hmem => hdisj p hp (List.mem_cons_of_mem e hmem)
    congr 1
    · exact Sigma.ext rfl (by simp [applyFootprint_other s fp he])
    · exact ih hes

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

/-- Setting a token outside a footprint commutes with applying that footprint. -/
theorem applyFootprint_set_comm (s : State Part) (e : Eff) (v : Part e) (fp : Footprint Part)
    (h : ∀ p ∈ fp, p.1 ≠ e) :
    applyFootprint (s.set e v) fp = (applyFootprint s fp).set e v := by
  induction fp generalizing s with
  | nil => rfl
  | cons p rest ih =>
    have hp : p.1 ≠ e := h p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 ≠ e := fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [applyFootprint]
    rw [State.set_comm s (Ne.symm hp), ih (s.set p.1 p.2) hrest]

/-- Disjoint footprints commute on global state. -/
theorem applyFootprint_comm (s : State Part) (fp₁ fp₂ : Footprint Part)
    (hdisj : ∀ p₁ ∈ fp₁, ∀ p₂ ∈ fp₂, p₁.1 ≠ p₂.1) :
    applyFootprint (applyFootprint s fp₁) fp₂ = applyFootprint (applyFootprint s fp₂) fp₁ := by
  induction fp₁ generalizing s with
  | nil => rfl
  | cons p rest ih =>
    have hp : ∀ p₂ ∈ fp₂, p₂.1 ≠ p.1 := fun p₂ hp₂ heq =>
      hdisj p (List.mem_cons_self ..) p₂ hp₂ heq.symm
    have hrest : ∀ p₁ ∈ rest, ∀ p₂ ∈ fp₂, p₁.1 ≠ p₂.1 := fun p₁ hp₁ p₂ hp₂ =>
      hdisj p₁ (List.mem_cons_of_mem p hp₁) p₂ hp₂
    simp only [applyFootprint]
    rw [ih (s.set p.1 p.2) hrest, applyFootprint_set_comm s p.1 p.2 fp₂ hp]

/-- Operations with disjoint effect footprints commute on global state. -/
theorem OpSem.stepGlobal_comm {Ty : Type} {S : Signature Ty Eff} {Val : Ty → Type}
    (sem : OpSem S Val Part) (hlaw : sem.Lawful)
    {o₁ o₂ : S.Op} (hdisj : S.DisjointEff o₁ o₂)
    (args₁ args₂ : List (Tagged Val)) (s : State Part)
    {outs₁ outs₂ : List (Tagged Val)} {s₁ s₁₂ : State Part}
    (h1 : sem.stepGlobal o₁ args₁ s = some (outs₁, s₁))
    (h2 : sem.stepGlobal o₂ args₂ s₁ = some (outs₂, s₁₂)) :
    ∃ s₂, sem.stepGlobal o₂ args₂ s = some (outs₂, s₂) ∧
          sem.stepGlobal o₁ args₁ s₂ = some (outs₁, s₁₂) := by
  unfold OpSem.stepGlobal at h1 h2 ⊢
  cases he1 : sem.eval o₁ args₁ (readFootprint s (S.effects o₁)) with
  | none => simp [he1] at h1
  | some r1 =>
    rcases r1 with ⟨v1, fp1⟩
    simp [he1] at h1
    rcases h1 with ⟨rfl, rfl⟩
    have hfp1_disj2 : ∀ p ∈ fp1, p.1 ∉ S.effects o₂ := fun p hp =>
      hdisj p.1 (hlaw.footprint_sub o₁ args₁ _ v1 fp1 he1 p hp)
    rw [readFootprint_applyFootprint_disjoint s fp1 (S.effects o₂) hfp1_disj2] at h2
    cases he2 : sem.eval o₂ args₂ (readFootprint s (S.effects o₂)) with
    | none => simp [he2] at h2
    | some r2 =>
      rcases r2 with ⟨v2, fp2⟩
      simp [he2] at h2
      rcases h2 with ⟨rfl, rfl⟩
      refine ⟨applyFootprint s fp2, rfl, ?_⟩
      have hfp2_disj1 : ∀ p ∈ fp2, p.1 ∉ S.effects o₁ := fun p hp h1mem =>
        hdisj p.1 h1mem (hlaw.footprint_sub o₂ args₂ _ v2 fp2 he2 p hp)
      rw [readFootprint_applyFootprint_disjoint s fp2 (S.effects o₁) hfp2_disj1, he1]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      exact applyFootprint_comm s fp2 fp1 fun p2 hp2 p1 hp1 heq =>
        hdisj p1.1 (hlaw.footprint_sub o₁ args₁ _ v1 fp1 he1 p1 hp1)
          (heq ▸ hlaw.footprint_sub o₂ args₂ _ v2 fp2 he2 p2 hp2)

end FrameLaws

end Sonatina
