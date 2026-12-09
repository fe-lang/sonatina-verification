import Sonatina.Trajectory
import Sonatina.Schedule

/-!
# Control combinators of wiring diagrams

The combinators build a wiring diagram with one input case from smaller diagrams. Exit `0` of
a diagram is the exit that a composition continues from.

- `wire` is a diagram with no box, `opBox` is one operation box, and `branch` is one branch box
  with exit `0` on true and exit `1` on false.
- `seq w₁ w₂` continues from exit `0` of `w₁` with `w₂`.
- `iterate w` continues from exit `0` of `w` with `w` again: the trace of the feedback wire in
  `Int(Poly_★)` (Kondyrev, Spivak, "The compact double category Int(Poly_★) models control flow
  and data transformations", 2026).
- `mapExits g` renames the exits.

Each combinator has a theorem that gives the relation of the result (`WiringDiagram.rel`) from
the relations of the parts, in the algebra of `Sonatina.Iteration`: `seq_rel`, `iterate_rel`,
`mapExits_rel`, `wire_rel`, `opBox_rel`, `branch_rel`. A result at an exit and a stop of the
run have the same theorems.
-/

set_option autoImplicit false

namespace Sonatina

/-- The outputs of each operation have the number that the signature declares. -/
def OpSem.OutArity {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
    (sem : OpSem S Val Part) : Prop :=
  ∀ o args fp outs fp', sem.eval o args fp = some (outs, fp') →
    outs.length = (S.outVals o).length

/-- A destination with its box number moved by `offset`. -/
def Dest.shift (offset : Nat) : Dest → Dest
  | .exit c => .exit c
  | .box i m c => .box (i + offset) m c

namespace WireRoute

/-- A route with the box number of its destination moved by `offset`. -/
def shift (offset : Nat) (r : WireRoute) : WireRoute :=
  ⟨r.dest.shift offset, r.portSrc⟩

/-- A route to exit `0` continues with the route `next`, and a route to exit `c + 1` goes to
exit `g c`. -/
def redirect (next : WireRoute) (g : Nat → Nat) (r : WireRoute) : WireRoute :=
  match r.dest with
  | .exit 0 => ⟨next.dest, next.portSrc.map fun j => nthD r.portSrc j 0⟩
  | .exit (c + 1) => ⟨.exit (g c), r.portSrc⟩
  | .box i m c => ⟨.box i m c, r.portSrc⟩

/-- A route to exit `c` goes to exit `g c`. -/
def mapExit (g : Nat → Nat) (r : WireRoute) : WireRoute :=
  match r.dest with
  | .exit c => ⟨.exit (g c), r.portSrc⟩
  | .box i m c => ⟨.box i m c, r.portSrc⟩

end WireRoute

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### The combinators -/

/-- A diagram with no box: one route from the input case to exit `0`. -/
def wire (inTys outTys : List Ty) (portSrc : List Nat) : WiringDiagram S :=
  { outerIn := [inTys]
    outerOut := [outTys]
    boxes := []
    entry := [some ⟨.exit 0, portSrc⟩]
    afterBox := [] }

/-- One operation box. The values before the inputs of the operation pass. -/
def opBox (o : S.Op) (passTys : List Ty) : WiringDiagram S :=
  { outerIn := [passTys ++ S.inVals o]
    outerOut := [passTys ++ S.outVals o]
    boxes := [⟨.op o, [passTys]⟩]
    entry := [some ⟨.box 0 0 0, List.range (passTys.length + (S.inVals o).length)⟩]
    afterBox := [[some ⟨.exit 0, List.range (passTys.length + (S.outVals o).length)⟩]] }

/-- One branch box on the last value: exit `0` when it is true, and exit `1` when it is false.
The other values pass. -/
def branch (boolTy : Ty) (passTys : List Ty) : WiringDiagram S :=
  { outerIn := [passTys ++ [boolTy]]
    outerOut := [passTys, passTys]
    boxes := [⟨.branch boolTy, [passTys]⟩]
    entry := [some ⟨.box 0 0 0, List.range (passTys.length + 1)⟩]
    afterBox :=
      [[some ⟨.exit 0, List.range passTys.length⟩, some ⟨.exit 1, List.range passTys.length⟩]] }

/-- `w₁` and then `w₂` from the entry route `r₂` of `w₂`. -/
def seqWith (r₂ : WireRoute) (w₁ w₂ : WiringDiagram S) : WiringDiagram S :=
  let next := r₂.shift w₁.boxes.length
  { outerIn := w₁.outerIn
    outerOut := w₂.outerOut.take 1 ++ w₁.outerOut.drop 1
    boxes := w₁.boxes ++ w₂.boxes
    entry := w₁.entry.map (Option.map (WireRoute.redirect next Nat.succ))
    afterBox :=
      w₁.afterBox.map (fun rs => rs.map (Option.map (WireRoute.redirect next Nat.succ))) ++
      w₂.afterBox.map (fun rs => rs.map (Option.map (WireRoute.shift w₁.boxes.length))) }

/-- Sequential composition: exit `0` of `w₁` continues with `w₂`. The other exits of `w₁` and
the exits of `w₂` keep their numbers. -/
def seq (w₁ w₂ : WiringDiagram S) : Option (WiringDiagram S) :=
  match nth? w₂.entry 0 with
  | none => none
  | some none => none
  | some (some r₂) => some (seqWith r₂ w₁ w₂)

/-- `w` with its exit `0` continued by its entry route `r`. -/
def iterateWith (r : WireRoute) (w : WiringDiagram S) : WiringDiagram S :=
  { outerIn := w.outerIn
    outerOut := w.outerOut.drop 1
    boxes := w.boxes
    entry := w.entry.map (Option.map (WireRoute.redirect r id))
    afterBox := w.afterBox.map fun rs => rs.map (Option.map (WireRoute.redirect r id)) }

/-- Iteration: exit `0` of `w` continues with `w` again, and exit `c + 1` of `w` is exit `c`.
The entry route of `w` goes to a box. -/
def iterate (w : WiringDiagram S) : Option (WiringDiagram S) :=
  match nth? w.entry 0 with
  | none => none
  | some none => none
  | some (some r) =>
      match r.dest with
      | .exit _ => none
      | .box _ _ _ => some (iterateWith r w)

/-- `w` with exit `c` renamed to exit `g c`, and the output boundary `outerOut`. -/
def mapExits (g : Nat → Nat) (outerOut : Boundary Ty) (w : WiringDiagram S) : WiringDiagram S :=
  { outerIn := w.outerIn
    outerOut := outerOut
    boxes := w.boxes
    entry := w.entry.map (Option.map (WireRoute.mapExit g))
    afterBox := w.afterBox.map fun rs => rs.map (Option.map (WireRoute.mapExit g)) }

/-- The exits `0` and `1` exchanged. -/
def swapExit : Nat → Nat
  | 0 => 1
  | 1 => 0
  | c + 2 => c + 2

/-- A conditional on the last value: `wT` when it is true and `wF` when it is false, with one
exit. The other values are the input of the taken part. -/
def cond (boolTy : Ty) (passTys outTys : List Ty) (wT wF : WiringDiagram S) :
    Option (WiringDiagram S) :=
  match seq (branch boolTy passTys) wT with
  | none => none
  | some w₁ =>
      match seq (mapExits swapExit [passTys, outTys] w₁) wF with
      | none => none
      | some w₂ => some (mapExits (fun _ => 0) [outTys] w₂)

/-- Each box has its list of routes. -/
def Aligned (w : WiringDiagram S) : Prop :=
  w.afterBox.length = w.boxes.length

theorem wire_aligned (inTys outTys : List Ty) (portSrc : List Nat) :
    (wire (S := S) inTys outTys portSrc).Aligned := rfl

theorem opBox_aligned (o : S.Op) (passTys : List Ty) : (opBox o passTys).Aligned := rfl

theorem branch_aligned (boolTy : Ty) (passTys : List Ty) :
    (branch (S := S) boolTy passTys).Aligned := rfl

theorem seq_eq_some {w₁ w₂ w : WiringDiagram S} (h : seq w₁ w₂ = some w) :
    ∃ r₂, w₂.entry[0]? = some (some r₂) ∧ w = seqWith r₂ w₁ w₂ := by
  unfold seq at h
  rw [nth?_eq_getElem?] at h
  cases he : w₂.entry[0]? with
  | none => rw [he] at h; cases h
  | some opt =>
    cases opt with
    | none => rw [he] at h; cases h
    | some r₂ =>
      rw [he] at h
      injection h with h
      exact ⟨r₂, rfl, h.symm⟩

theorem seq_aligned {w₁ w₂ w : WiringDiagram S} (h : seq w₁ w₂ = some w) (h₁ : w₁.Aligned)
    (h₂ : w₂.Aligned) : w.Aligned := by
  obtain ⟨r₂, _, rfl⟩ := seq_eq_some h
  simp only [Aligned, seqWith, List.length_append, List.length_map] at *
  rw [h₁, h₂]

theorem iterate_eq_some {w w' : WiringDiagram S} (h : iterate w = some w') :
    ∃ r i m c, w.entry[0]? = some (some r) ∧ r.dest = .box i m c ∧ w' = iterateWith r w := by
  unfold iterate at h
  rw [nth?_eq_getElem?] at h
  cases he : w.entry[0]? with
  | none => rw [he] at h; cases h
  | some opt =>
    cases opt with
    | none => rw [he] at h; cases h
    | some r =>
      rw [he] at h
      cases hd : r.dest with
      | exit k => simp only [hd] at h; cases h
      | box i m c =>
        simp only [hd] at h
        injection h with h
        exact ⟨r, i, m, c, rfl, hd, h.symm⟩

theorem iterate_aligned {w w' : WiringDiagram S} (h : iterate w = some w') (ha : w.Aligned) :
    w'.Aligned := by
  obtain ⟨r, _, _, _, _, _, rfl⟩ := iterate_eq_some h
  simpa only [Aligned, iterateWith, List.length_map] using ha

theorem mapExits_aligned (g : Nat → Nat) (out : Boundary Ty) {w : WiringDiagram S}
    (ha : w.Aligned) : (mapExits g out w).Aligned := by
  simpa only [Aligned, mapExits, List.length_map] using ha

theorem cond_eq_some {boolTy : Ty} {passTys outTys : List Ty} {wT wF w : WiringDiagram S}
    (h : cond boolTy passTys outTys wT wF = some w) :
    ∃ w₁ w₂, seq (branch boolTy passTys) wT = some w₁ ∧
      seq (mapExits swapExit [passTys, outTys] w₁) wF = some w₂ ∧
      w = mapExits (fun _ => 0) [outTys] w₂ := by
  unfold cond at h
  cases h₁ : seq (branch boolTy passTys) wT with
  | none => rw [h₁] at h; cases h
  | some w₁ =>
    rw [h₁] at h
    cases h₂ : seq (mapExits swapExit [passTys, outTys] w₁) wF with
    | none => simp only [h₂] at h; cases h
    | some w₂ =>
      simp only [h₂] at h
      injection h with h
      exact ⟨w₁, w₂, rfl, h₂, h.symm⟩

theorem cond_aligned {boolTy : Ty} {passTys outTys : List Ty} {wT wF w : WiringDiagram S}
    (h : cond boolTy passTys outTys wT wF = some w) (hT : wT.Aligned) (hF : wF.Aligned) :
    w.Aligned := by
  obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := cond_eq_some h
  exact mapExits_aligned _ _ (seq_aligned h₂
    (mapExits_aligned _ _ (seq_aligned h₁ (branch_aligned _ _) hT)) hF)

/-! ### Routes and ports -/

theorem routeVals_eq_some {α : Type} {r : WireRoute} {vals vs : List α} {d : Dest} :
    routeVals r vals = some (d, vs) ↔ r.dest = d ∧ PolyMap.pullPorts r.portSrc vals = some vs := by
  unfold routeVals
  cases hp : PolyMap.pullPorts r.portSrc vals with
  | none => simp
  | some ws => simp

/-- A pull of ports through two port maps is a pull through their composite. -/
theorem pullPorts_compose {α : Type} {src mid dst : List α} {p₁ p₂ : List Nat}
    (h₁ : PolyMap.pullPorts p₁ src = some mid)
    (h₂ : PolyMap.pullPorts p₂ mid = some dst) :
    PolyMap.pullPorts (p₂.map fun j => nthD p₁ j 0) src = some dst := by
  induction p₂ generalizing dst with
  | nil =>
    simp [PolyMap.pullPorts] at h₂ ⊢; exact h₂
  | cons j rest ih =>
    simp only [PolyMap.pullPorts, List.map_cons, List.mapM_cons, bind, Option.bind,
      nth?_eq_getElem?] at h₂ ⊢
    cases hm : mid[j]? with
    | none => simp [hm] at h₂
    | some a =>
      simp [hm] at h₂
      cases hr : rest.mapM (fun i => mid[i]?) with
      | none => simp [hr] at h₂
      | some ds =>
        simp [hr] at h₂; subst h₂
        have hj_lt : j < p₁.length := by
          have hlen : p₁.length = mid.length := by
            unfold PolyMap.pullPorts at h₁
            exact (Region.mapM_length h₁).symm
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hm).1
        have hget_p1 : p₁[j]? = some (nthD p₁ j 0) := by
          have hnth : nthD p₁ j 0 = p₁[j]'hj_lt := by
            have h1 : nth? p₁ j = some (p₁[j]'hj_lt) := by
              rw [nth?_eq_getElem?, List.getElem?_eq_getElem hj_lt]
            unfold nthD; rw [h1]
          rw [hnth, List.getElem?_eq_getElem hj_lt]
        have hsrc_j : src[nthD p₁ j 0]? = some a := by
          have hpull := Region.mapM_getElem? h₁ hget_p1
          rw [nth?_eq_getElem?, hm] at hpull
          exact hpull.symm
        have hrec := ih (by unfold PolyMap.pullPorts; simpa only [nth?_eq_getElem?] using hr)
        unfold PolyMap.pullPorts at hrec
        simp only [nth?_eq_getElem?] at hrec
        rw [hsrc_j, hrec]; rfl

/-- A pull of the first `k` ports gives the first `k` values. -/
theorem pullPorts_range_take {α : Type} (xs : List α) (k : Nat) (hk : k ≤ xs.length) :
    PolyMap.pullPorts (List.range k) xs = some (xs.take k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ]
    unfold PolyMap.pullPorts
    rw [List.mapM_append]
    have h1 := ih (Nat.le_of_succ_le hk)
    unfold PolyMap.pullPorts at h1
    rw [h1]
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure, nth?_eq_getElem?,
      List.getElem?_eq_getElem hk]
    congr 1
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp

/-- A pull of all ports in order gives the values. -/
theorem pullPorts_range {α : Type} (xs : List α) :
    PolyMap.pullPorts (List.range xs.length) xs = some xs := by
  simpa [List.take_length] using pullPorts_range_take xs xs.length (Nat.le_refl _)

/-- The ends of the exits after `WireRoute.redirect next g`. -/
def redirectExit {α : Type} (next : WireRoute) (g : Nat → Nat) :
    Nat → List α → Dest → List α → Prop
  | 0, vs, d', vs' => routeVals next vs = some (d', vs')
  | c + 1, vs, d', vs' => d' = .exit (g c) ∧ vs' = vs

/-- The ends of the exits after a renaming `g`. -/
def renameExit {α : Type} (g : Nat → Nat) : Nat → List α → Dest → List α → Prop :=
  fun c vs d' vs' => d' = .exit (g c) ∧ vs' = vs

section Moves

variable {Val : Ty → Type}

theorem redirect_moved (next : WireRoute) (g : Nat → Nat) {r : WireRoute}
    {vals vs vs' : List (Tagged Val)} {d d' : Dest} (hr : routeVals r vals = some (d, vs))
    (hm : Moved id (redirectExit next g) d vs d' vs') :
    routeVals (WireRoute.redirect next g r) vals = some (d', vs') := by
  obtain ⟨hd, hp⟩ := routeVals_eq_some.mp hr
  cases d with
  | box i m c =>
    obtain ⟨rfl, rfl⟩ := hm
    exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.redirect, hd, id], by
      simpa only [WireRoute.redirect, hd] using hp⟩
  | exit k =>
    cases k with
    | zero =>
      obtain ⟨hd', hp'⟩ := routeVals_eq_some.mp hm
      exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.redirect, hd, hd'], by
        simpa only [WireRoute.redirect, hd] using pullPorts_compose hp hp'⟩
    | succ k =>
      obtain ⟨rfl, rfl⟩ := hm
      exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.redirect, hd], by
        simpa only [WireRoute.redirect, hd] using hp⟩

theorem shift_moved (offset : Nat) {r : WireRoute} {vals vs vs' : List (Tagged Val)}
    {d d' : Dest} (hr : routeVals r vals = some (d, vs))
    (hm : Moved (· + offset) (renameExit id) d vs d' vs') :
    routeVals (r.shift offset) vals = some (d', vs') := by
  obtain ⟨hd, hp⟩ := routeVals_eq_some.mp hr
  cases d with
  | box i m c =>
    obtain ⟨rfl, rfl⟩ := hm
    exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.shift, hd, Dest.shift], hp⟩
  | exit k =>
    obtain ⟨rfl, rfl⟩ := hm
    exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.shift, hd, Dest.shift, id], hp⟩

theorem shift_route (offset : Nat) {r : WireRoute} {vals vs : List (Tagged Val)} {d : Dest}
    (hr : routeVals r vals = some (d, vs)) :
    routeVals (r.shift offset) vals = some (d.shift offset, vs) := by
  obtain ⟨hd, hp⟩ := routeVals_eq_some.mp hr
  exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.shift, hd], hp⟩

theorem mapExit_moved (g : Nat → Nat) {r : WireRoute} {vals vs vs' : List (Tagged Val)}
    {d d' : Dest} (hr : routeVals r vals = some (d, vs))
    (hm : Moved id (renameExit g) d vs d' vs') :
    routeVals (r.mapExit g) vals = some (d', vs') := by
  obtain ⟨hd, hp⟩ := routeVals_eq_some.mp hr
  cases d with
  | box i m c =>
    obtain ⟨rfl, rfl⟩ := hm
    exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.mapExit, hd, id], by
      simpa only [WireRoute.mapExit, hd] using hp⟩
  | exit k =>
    obtain ⟨rfl, rfl⟩ := hm
    exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.mapExit, hd], by
      simpa only [WireRoute.mapExit, hd] using hp⟩

/-- A redirection does not change a route to a box. -/
theorem redirect_box_route (next : WireRoute) (g : Nat → Nat) {r : WireRoute} {i m c : Nat}
    (hd : r.dest = .box i m c) (vals : List (Tagged Val)) :
    routeVals (WireRoute.redirect next g r) vals = routeVals r vals := by
  unfold routeVals
  simp only [WireRoute.redirect, hd]

end Moves

/-! ### The embeddings of the parts -/

section Embeddings

variable {Val : Ty → Type}

theorem seqWith_left (r₂ : WireRoute) (w₁ w₂ : WiringDiagram S) :
    Embedding (Val := Val) id (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ)
      (redirectExit (r₂.shift w₁.boxes.length) Nat.succ) w₁ (seqWith r₂ w₁ w₂) where
  boxes i b hi := by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    simp only [seqWith, id]
    rw [List.getElem?_append_left hlt, hi]
  after i rs hi := by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    simp only [seqWith, id]
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hi]; rfl
  route _ _ _ _ hr _ _ hm := redirect_moved _ _ hr hm

theorem seqWith_right (r₂ : WireRoute) (w₁ w₂ : WiringDiagram S) (ha : w₁.Aligned) :
    Embedding (Val := Val) (· + w₁.boxes.length) (WireRoute.shift w₁.boxes.length)
      (renameExit id) w₂ (seqWith r₂ w₁ w₂) where
  boxes i b hi := by
    simp only [seqWith]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi
  after i rs hi := by
    have ha' : w₁.afterBox.length = w₁.boxes.length := ha
    simp only [seqWith]
    rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, ha',
      Nat.add_sub_cancel, List.getElem?_map, hi]; rfl
  route _ _ _ _ hr _ _ hm := shift_moved _ hr hm

theorem iterateWith_embedding (r : WireRoute) (w : WiringDiagram S) :
    Embedding (Val := Val) id (WireRoute.redirect r id) (redirectExit r id) w
      (iterateWith r w) where
  boxes i b hi := hi
  after i rs hi := by
    simp only [iterateWith, id]
    rw [List.getElem?_map, hi]; rfl
  route _ _ _ _ hr _ _ hm := redirect_moved _ _ hr hm

theorem mapExits_embedding (g : Nat → Nat) (out : Boundary Ty) (w : WiringDiagram S) :
    Embedding (Val := Val) id (WireRoute.mapExit g) (renameExit g) w (mapExits g out w) where
  boxes i b hi := hi
  after i rs hi := by
    simp only [mapExits, id]
    rw [List.getElem?_map, hi]; rfl
  route _ _ _ _ hr _ _ hm := mapExit_moved _ hr hm

end Embeddings

/-! ### The relations of the combinators -/

section Relations

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
  {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

/-- A sequence of steps of the second part of a composition, in the composition. -/
theorem seqWith_right_steps (r₂ : WireRoute) {w₁ w₂ : WiringDiagram S} (ha : w₁.Aligned)
    {d : Dest} {vals : List (Tagged Val)} {s : State Part} {c₂ : Config Val Part}
    (h : Steps sem asBool w₂ ⟨d, vals, s⟩ c₂) :
    Steps sem asBool (seqWith r₂ w₁ w₂) ⟨d.shift w₁.boxes.length, vals, s⟩
      ⟨c₂.dest.shift w₁.boxes.length, c₂.vals, c₂.state⟩ := by
  cases d with
  | box i m c =>
    refine Steps.embed (seqWith_right r₂ w₁ w₂ ha) h rfl ?_
    cases c₂.dest with
    | box j m' k => exact ⟨rfl, rfl⟩
    | exit k => exact ⟨rfl, rfl⟩
  | exit k =>
    have heq := Steps.of_exit (k := k) rfl h
    subst heq
    exact .refl _

/-- A stop of the second part of a composition, in the composition. -/
theorem seqWith_right_stop (r₂ : WireRoute) {w₁ w₂ : WiringDiagram S} (ha : w₁.Aligned)
    {cfg : Config Val Part} (h : StopsAt sem w₂ cfg) :
    StopsAt sem (seqWith r₂ w₁ w₂) ⟨cfg.dest.shift w₁.boxes.length, cfg.vals, cfg.state⟩ := by
  obtain ⟨j, m, k, bspec, o, hd, hrest⟩ := h
  obtain ⟨d, vals, s⟩ := cfg
  cases hd
  exact StopsAt.embed (seqWith_right r₂ w₁ w₂ ha) ⟨j, m, k, bspec, o, rfl, hrest⟩

/-- The relation of a composition has the composition of the relations. -/
theorem seq_rel {w₁ w₂ w : WiringDiagram S} (h : seq w₁ w₂ = some w) (ha : w₁.Aligned) :
    ExitRel.seq (w₁.rel sem asBool) (w₂.rel sem asBool) ≤ w.rel sem asBool := by
  obtain ⟨r₂, he₂, rfl⟩ := seq_eq_some h
  have hentry : ∀ {r : WireRoute}, w₁.entry[0]? = some (some r) →
      (seqWith r₂ w₁ w₂).entry[0]? =
        some (some (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ r)) := by
    intro r he
    simp only [seqWith]
    rw [List.getElem?_map, he]; rfl
  intro v s o hrun
  cases hrun with
  | @pass _ v₁ _ s₁ _ h₁ h₂ =>
    obtain ⟨r, d, vals, he, hr, hsteps⟩ := h₁
    cases o with
    | ok res =>
      obtain ⟨c, v', s'⟩ := res
      obtain ⟨r', d₂, vals₂, he', hr', hsteps'⟩ := h₂
      rw [he₂] at he'
      cases he'
      obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (seqWith_left r₂ w₁ w₂).run hr hsteps
        (d' := d₂.shift w₁.boxes.length) (vs' := vals₂) (shift_route _ hr')
      exact ⟨_, d₁, vals₁, hentry he, hr₁,
        hsteps₁.trans (seqWith_right_steps r₂ ha hsteps')⟩
    | stop =>
      obtain ⟨r', d₂, vals₂, cfg, he', hr', hsteps', hstop⟩ := h₂
      rw [he₂] at he'
      cases he'
      obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (seqWith_left r₂ w₁ w₂).run hr hsteps
        (d' := d₂.shift w₁.boxes.length) (vs' := vals₂) (shift_route _ hr')
      exact ⟨_, d₁, vals₁, _, hentry he, hr₁,
        hsteps₁.trans (seqWith_right_steps r₂ ha hsteps'), seqWith_right_stop r₂ ha hstop⟩
    | fault => exact h₂
  | @exit _ v₁ _ s₁ c h₁ =>
    obtain ⟨r, d, vals, he, hr, hsteps⟩ := h₁
    obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (seqWith_left r₂ w₁ w₂).run hr hsteps
      (d' := .exit (c + 1)) (vs' := v₁) ⟨rfl, rfl⟩
    exact ⟨_, d₁, vals₁, hentry he, hr₁, hsteps₁⟩
  | stop h₁ =>
    obtain ⟨r, d, vals, cfg, he, hr, hsteps, hstop⟩ := h₁
    obtain ⟨d₁, vals₁, cfg', hr₁, hsteps₁, hstop'⟩ :=
      (seqWith_left r₂ w₁ w₂).run_stop hr hsteps hstop
    exact ⟨_, d₁, vals₁, cfg', hentry he, hr₁, hsteps₁, hstop'⟩

/-- The relation of an iteration has the iteration of the relation. -/
theorem iterate_rel {w w' : WiringDiagram S} (h : iterate w = some w') :
    ExitRel.iter (w.rel sem asBool) ≤ w'.rel sem asBool := by
  obtain ⟨r, i, m, c, he, hd, rfl⟩ := iterate_eq_some h
  have hentry : (iterateWith r w).entry[0]? = some (some (WireRoute.redirect r id r)) := by
    simp only [iterateWith]
    rw [List.getElem?_map, he]; rfl
  intro v s o hrun
  induction hrun with
  | @done v v' s s' k h₁ =>
    obtain ⟨r', d, vals, he', hr, hsteps⟩ := h₁
    rw [he] at he'
    cases he'
    obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (iterateWith_embedding r w).run hr hsteps
      (d' := .exit k) (vs' := v') ⟨rfl, rfl⟩
    exact ⟨_, d₁, vals₁, hentry, hr₁, hsteps₁⟩
  | @again v v₁ s s₁ o h₁ _ ih =>
    obtain ⟨r', d, vals, he', hr, hsteps⟩ := h₁
    rw [he] at he'
    cases he'
    cases o with
    | ok res =>
      obtain ⟨k, v', s'⟩ := res
      obtain ⟨r'', d₂, vals₂, he'', hr'', hsteps''⟩ := ih
      rw [hentry] at he''
      cases he''
      rw [redirect_box_route r id hd] at hr''
      obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (iterateWith_embedding r w).run hr hsteps
        (d' := d₂) (vs' := vals₂) hr''
      exact ⟨_, d₁, vals₁, hentry, hr₁, hsteps₁.trans hsteps''⟩
    | stop =>
      obtain ⟨r'', d₂, vals₂, cfg, he'', hr'', hsteps'', hstop⟩ := ih
      rw [hentry] at he''
      cases he''
      rw [redirect_box_route r id hd] at hr''
      obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (iterateWith_embedding r w).run hr hsteps
        (d' := d₂) (vs' := vals₂) hr''
      exact ⟨_, d₁, vals₁, cfg, hentry, hr₁, hsteps₁.trans hsteps'', hstop⟩
    | fault => exact ih
  | stop h₁ =>
    obtain ⟨r', d, vals, cfg, he', hr, hsteps, hstop⟩ := h₁
    rw [he] at he'
    cases he'
    obtain ⟨d₁, vals₁, cfg', hr₁, hsteps₁, hstop'⟩ :=
      (iterateWith_embedding r w).run_stop hr hsteps hstop
    exact ⟨_, d₁, vals₁, cfg', hentry, hr₁, hsteps₁, hstop'⟩

/-- The relation of a diagram with renamed exits has the relation with renamed exits. -/
theorem mapExits_rel (g : Nat → Nat) (out : Boundary Ty) (w : WiringDiagram S) :
    ExitRel.mapExit g (w.rel sem asBool) ≤ (mapExits g out w).rel sem asBool := by
  have hentry : ∀ {r : WireRoute}, w.entry[0]? = some (some r) →
      (mapExits g out w).entry[0]? = some (some (r.mapExit g)) := by
    intro r he
    simp only [mapExits]
    rw [List.getElem?_map, he]; rfl
  intro v s o hrun
  cases hrun with
  | @ok _ v' _ s' c h₁ =>
    obtain ⟨r, d, vals, he, hr, hsteps⟩ := h₁
    obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := (mapExits_embedding g out w).run hr hsteps
      (d' := .exit (g c)) (vs' := v') ⟨rfl, rfl⟩
    exact ⟨_, d₁, vals₁, hentry he, hr₁, hsteps₁⟩
  | stop h₁ =>
    obtain ⟨r, d, vals, cfg, he, hr, hsteps, hstop⟩ := h₁
    obtain ⟨d₁, vals₁, cfg', hr₁, hsteps₁, hstop'⟩ :=
      (mapExits_embedding g out w).run_stop hr hsteps hstop
    exact ⟨_, d₁, vals₁, cfg', hentry he, hr₁, hsteps₁, hstop'⟩

/-- A diagram with no box gives the values that its route pulls. -/
theorem wire_rel (inTys outTys : List Ty) {portSrc : List Nat} {v v' : List (Tagged Val)}
    (s : State Part) (hp : PolyMap.pullPorts portSrc v = some v') :
    (wire (S := S) inTys outTys portSrc).rel sem asBool v s (.ok (0, v', s)) :=
  ⟨_, .exit 0, v', rfl, routeVals_eq_some.mpr ⟨rfl, hp⟩, .refl _⟩

/-- The result of an operation box. -/
theorem opBox_rel (o : S.Op) (passTys : List Ty) {pass args outs : List (Tagged Val)}
    {s s' : State Part} (hpass : pass.length = passTys.length)
    (hargs : args.length = (S.inVals o).length) (houts : outs.length = (S.outVals o).length)
    (hstep : sem.stepGlobal o args s = some (outs, s')) :
    (opBox o passTys).rel sem asBool (pass ++ args) s (.ok (0, pass ++ outs, s')) := by
  have hsplit : splitAt (Boundary.portCount [passTys] 0) (pass ++ args) = (pass, args) := by
    rw [show Boundary.portCount [passTys] 0 = pass.length from hpass.symm]
    exact Region.splitAt_append pass args
  refine ⟨_, .box 0 0 0, pass ++ args, rfl, routeVals_eq_some.mpr ⟨rfl, ?_⟩, .single ?_⟩
  · have := pullPorts_range (pass ++ args)
    rwa [List.length_append, hpass, hargs] at this
  · refine .op (bspec := ⟨.op o, [passTys]⟩) (r := ⟨.exit 0, _⟩) (outs := outs)
      rfl rfl rfl ?_ rfl ?_
    · rw [hsplit]; exact hstep
    · rw [hsplit]
      refine routeVals_eq_some.mpr ⟨rfl, ?_⟩
      have := pullPorts_range (pass ++ outs)
      rwa [List.length_append, hpass, houts] at this

/-- A stop of an operation box. -/
theorem opBox_rel_stop (o : S.Op) (passTys : List Ty) {pass args : List (Tagged Val)}
    {s : State Part} (hpass : pass.length = passTys.length)
    (hargs : args.length = (S.inVals o).length)
    (hstop : sem.stepOutcome o args s = .stop) :
    (opBox o passTys).rel sem asBool (pass ++ args) s .stop := by
  have hsplit : splitAt (Boundary.portCount [passTys] 0) (pass ++ args) = (pass, args) := by
    rw [show Boundary.portCount [passTys] 0 = pass.length from hpass.symm]
    exact Region.splitAt_append pass args
  refine ⟨_, .box 0 0 0, pass ++ args, ⟨.box 0 0 0, pass ++ args, s⟩, rfl,
    routeVals_eq_some.mpr ⟨rfl, ?_⟩, .refl _, ?_⟩
  · have := pullPorts_range (pass ++ args)
    rwa [List.length_append, hpass, hargs] at this
  · refine ⟨0, 0, 0, ⟨.op o, [passTys]⟩, o, rfl, rfl, rfl, ?_⟩
    show sem.stepOutcome o (splitAt (Boundary.portCount [passTys] 0) (pass ++ args)).2 s = .stop
    rw [hsplit]; exact hstop

/-- The result of a branch box. -/
theorem branch_rel (boolTy : Ty) (passTys : List Ty) {pass : List (Tagged Val)}
    {flag : Tagged Val} {b : Bool} (s : State Part) (hpass : pass.length = passTys.length)
    (hbool : asBool flag = some b) :
    (branch (S := S) boolTy passTys).rel sem asBool (pass ++ [flag]) s
      (.ok (if b then 0 else 1, pass, s)) := by
  have hsplit : splitAt (Boundary.portCount [passTys] 0) (pass ++ [flag]) = (pass, [flag]) := by
    rw [show Boundary.portCount [passTys] 0 = pass.length from hpass.symm]
    exact Region.splitAt_append pass [flag]
  have hpull : PolyMap.pullPorts (List.range passTys.length) pass = some pass := by
    have := pullPorts_range pass
    rwa [hpass] at this
  refine ⟨_, .box 0 0 0, pass ++ [flag], rfl, routeVals_eq_some.mpr ⟨rfl, ?_⟩, .single ?_⟩
  · have := pullPorts_range (pass ++ [flag])
    rwa [List.length_append, hpass] at this
  · refine .branch (bspec := ⟨.branch boolTy, [passTys]⟩)
      (r := ⟨.exit (if b then 0 else 1), List.range passTys.length⟩) (v := flag) (b := b)
      rfl rfl rfl ?_ hbool ?_ ?_
    · rw [hsplit]
    · cases b <;> rfl
    · rw [hsplit]
      exact routeVals_eq_some.mpr ⟨rfl, hpull⟩

/-- A conditional has the outcome of the part that the flag takes. -/
theorem cond_rel {boolTy : Ty} {passTys outTys : List Ty} {wT wF w : WiringDiagram S}
    (h : cond boolTy passTys outTys wT wF = some w) (hT : wT.Aligned)
    {pass : List (Tagged Val)} {flag : Tagged Val} {b : Bool} {s : State Part}
    {o : Outcome (List (Tagged Val) × State Part)} (hpass : pass.length = passTys.length)
    (hbool : asBool flag = some b)
    (harm : (if b then wT else wF).rel sem asBool pass s (o.map fun r => (0, r))) :
    w.rel sem asBool (pass ++ [flag]) s (o.map fun r => (0, r)) := by
  obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := cond_eq_some h
  have ha₁ : w₁.Aligned := seq_aligned h₁ (branch_aligned _ _) hT
  have hbr := branch_rel (S := S) (sem := sem) boolTy passTys s hpass hbool
  refine mapExits_rel _ _ _ _ _ _ ?_
  cases b with
  | true =>
    have hw₁ : w₁.rel sem asBool (pass ++ [flag]) s (o.map fun r => (0, r)) :=
      seq_rel h₁ (branch_aligned _ _) _ _ _ (.pass hbr harm)
    cases o with
    | ok r =>
      obtain ⟨v', s'⟩ := r
      exact .ok (c := 1) (seq_rel h₂ (mapExits_aligned _ _ ha₁) _ _ _
        (.exit (c := 0) (mapExits_rel _ _ _ _ _ _ (.ok (c := 0) hw₁))))
    | stop =>
      exact .stop (seq_rel h₂ (mapExits_aligned _ _ ha₁) _ _ _
        (.stop (mapExits_rel _ _ _ _ _ _ (.stop hw₁))))
    | fault => exact absurd harm id
  | false =>
    have hw₁ : w₁.rel sem asBool (pass ++ [flag]) s (.ok (1, pass, s)) :=
      seq_rel h₁ (branch_aligned _ _) _ _ _ (.exit (c := 0) hbr)
    have hw₂ : w₂.rel sem asBool (pass ++ [flag]) s (o.map fun r => (0, r)) :=
      seq_rel h₂ (mapExits_aligned _ _ ha₁) _ _ _
        (.pass (mapExits_rel _ _ _ _ _ _ (.ok (c := 1) hw₁)) harm)
    cases o with
    | ok r =>
      obtain ⟨v', s'⟩ := r
      exact .ok (c := 0) hw₂
    | stop => exact .stop hw₂
    | fault => exact absurd harm id

end Relations

end WiringDiagram

end Sonatina
