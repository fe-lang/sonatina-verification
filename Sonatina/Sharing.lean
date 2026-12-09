import Sonatina.Control

/-!
# Homomorphisms of wiring diagrams: sharing and unfolding

A homomorphism of wiring diagrams (`WiringDiagram.Hom`) is a map of box numbers that keeps the
box at each number and takes its routes to the routes of the image. A wiring diagram is a
deterministic machine on its boxes, so a homomorphism transfers runs in the two directions:

- a run of the domain is a run of the codomain (`Hom.rel_le`), and
- a run of the codomain is a run of the domain, when each route of the domain goes to a box of
  the domain (`Hom.rel_ge`).

Three passes use a homomorphism that a decidable check confirms (`homCheck`). A pass gives its
input when the check fails, so each pass has the runs of its input with no condition.

- `share` merges two boxes with the same content and the same routes, to a fixed point. The
  map goes from the diagram to the shared diagram. This is the tail sharing of Lawrence,
  "Optimizing compilation with the Value State Dependence Graph", University of Cambridge
  technical report UCAM-CL-TR-705, 2007, §5.4.
- `unpeel` and `unroll2` take a second copy of the boxes of one loop. A loop is a set of boxes
  of the diagram. A header of the loop is a box of the loop that the entry of the diagram or a
  box outside the loop has a route to, and a back edge is a route from a box of the loop to a
  header. A back edge of the first copy goes to the second copy. A back edge of the second
  copy stays in the second copy (`unpeel`: the first round is outside the loop) or goes to the
  first copy (`unroll2`: two rounds for each back edge). A route to a box of an inner loop is
  not a back edge of the loop, so each copy of the loop has its inner loops. The map goes from
  the diagram with the second copy to the diagram. A set of boxes with no back edge has no
  second copy.
-/

set_option autoImplicit false

namespace Sonatina

/-- A destination with its box number changed by `ρ`. -/
def Dest.rename (ρ : Nat → Nat) : Dest → Dest
  | .exit c => .exit c
  | .box i m c => .box (ρ i) m c

/-- A route with the box number of its destination changed by `ρ`. -/
def WireRoute.rename (ρ : Nat → Nat) (r : WireRoute) : WireRoute :=
  ⟨r.dest.rename ρ, r.portSrc⟩

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- A homomorphism from `w` to `w'`: box `i` of `w` is box `ρ i` of `w'`, and the routes of
`w` with their box numbers changed by `ρ` are the routes of `w'`. -/
structure Hom (ρ : Nat → Nat) (w w' : WiringDiagram S) : Prop where
  boxes : ∀ i b, w.boxes[i]? = some b → w'.boxes[ρ i]? = some b
  after : ∀ i rs, w.afterBox[i]? = some rs →
    w'.afterBox[ρ i]? = some (rs.map (Option.map (WireRoute.rename ρ)))
  entry : w'.entry = w.entry.map (Option.map (WireRoute.rename ρ))

/-- A box number of the diagram with its list of routes. -/
def InRange (w : WiringDiagram S) (j : Nat) : Prop :=
  j < w.boxes.length ∧ j < w.afterBox.length

/-- Each route of the diagram goes to an exit or to a box of the diagram. -/
structure Closed (w : WiringDiagram S) : Prop where
  after : ∀ (i : Nat) (rs : List (Option WireRoute)) (q : Nat) (r : WireRoute) (j m c : Nat),
    w.afterBox[i]? = some rs → rs[q]? = some (some r) → r.dest = Dest.box j m c → w.InRange j
  entry : ∀ (q : Nat) (r : WireRoute) (j m c : Nat),
    w.entry[q]? = some (some r) → r.dest = Dest.box j m c → w.InRange j

/-! ### The checks -/

/-- The check that a route goes to an exit or to a box of the diagram. -/
def routeInRange (w : WiringDiagram S) : Option WireRoute → Bool
  | none => true
  | some r =>
      match r.dest with
      | .exit _ => true
      | .box j _ _ => decide (j < w.boxes.length) && decide (j < w.afterBox.length)

/-- The check that each route of the diagram goes to an exit or to a box of the diagram. -/
def closedCheck (w : WiringDiagram S) : Bool :=
  w.afterBox.all (fun rs => rs.all (routeInRange w)) && w.entry.all (routeInRange w)

theorem closed_of_check {w : WiringDiagram S} (h : closedCheck w = true) : Closed w := by
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨ha, he⟩ := h
  have key : ∀ r j m c, routeInRange w (some r) = true → r.dest = .box j m c → w.InRange j := by
    intro r j m c hr hd
    simp only [routeInRange, hd, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr
  refine ⟨fun i rs q r j m c hi hq hd => ?_, fun q r j m c hq hd => ?_⟩
  · exact key r j m c (ha rs (List.mem_of_getElem? hi) (some r) (List.mem_of_getElem? hq)) hd
  · exact key r j m c (he (some r) (List.mem_of_getElem? hq)) hd

section Checks

variable [DecidableEq Ty] [DecidableEq S.Op]

instance : DecidableEq (BoxKind S)
  | .op a, .op b =>
      if h : a = b then isTrue (congrArg BoxKind.op h)
      else isFalse fun h' => h (BoxKind.op.inj h')
  | .branch a, .branch b =>
      if h : a = b then isTrue (congrArg BoxKind.branch h)
      else isFalse fun h' => h (BoxKind.branch.inj h')
  | .op _, .branch _ => isFalse fun h => nomatch h
  | .branch _, .op _ => isFalse fun h => nomatch h

instance : DecidableEq (BoxSpec S)
  | ⟨k₁, b₁⟩, ⟨k₂, b₂⟩ =>
      if hk : k₁ = k₂ then
        if hb : b₁ = b₂ then isTrue (by rw [hk, hb])
        else isFalse fun h => hb (BoxSpec.mk.inj h).2
      else isFalse fun h => hk (BoxSpec.mk.inj h).1

/-- The check of a homomorphism from `w` to `w'`. -/
def homCheck (ρ : Nat → Nat) (w w' : WiringDiagram S) : Bool :=
  (List.range w.boxes.length).all (fun i => decide (nth? w'.boxes (ρ i) = nth? w.boxes i)) &&
  (List.range w.afterBox.length).all (fun i =>
    decide (nth? w'.afterBox (ρ i) =
      (nth? w.afterBox i).map fun rs => rs.map (Option.map (WireRoute.rename ρ)))) &&
  decide (w'.entry = w.entry.map (Option.map (WireRoute.rename ρ)))

theorem hom_of_check {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : homCheck ρ w w' = true) :
    Hom ρ w w' := by
  simp only [homCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, nth?_eq_getElem?] at h
  obtain ⟨⟨hb, ha⟩, he⟩ := h
  refine ⟨fun i b hi => ?_, fun i rs hi => ?_, he⟩
  · rw [hb i (List.getElem?_eq_some_iff.mp hi).1, hi]
  · rw [ha i (List.getElem?_eq_some_iff.mp hi).1, hi]; rfl

end Checks

/-! ### Transfer of runs -/

section Transfer

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
  {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

theorem rename_route {ρ : Nat → Nat} {r : WireRoute} {vals vs : List (Tagged Val)} {d : Dest}
    (hr : routeVals r vals = some (d, vs)) :
    routeVals (r.rename ρ) vals = some (d.rename ρ, vs) := by
  obtain ⟨hd, hp⟩ := routeVals_eq_some.mp hr
  exact routeVals_eq_some.mpr ⟨by simp only [WireRoute.rename, hd], hp⟩

omit [DecidableEq Eff] in
theorem Hom.embedding {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : Hom ρ w w') :
    Embedding (Val := Val) ρ (WireRoute.rename ρ) (renameExit id) w w' where
  boxes := h.boxes
  after := h.after
  route r vals d vs hr d' vs' hm := by
    have hr' := rename_route (ρ := ρ) hr
    cases d with
    | box i m c =>
      obtain ⟨rfl, rfl⟩ := hm
      exact hr'
    | exit k =>
      obtain ⟨rfl, rfl⟩ := hm
      exact hr'

/-- A run of the domain of a homomorphism is a run of the codomain. -/
theorem Hom.rel_le {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : Hom ρ w w') :
    w.rel sem asBool ≤ w'.rel sem asBool := by
  have hentry : ∀ {r : WireRoute}, w.entry[0]? = some (some r) →
      w'.entry[0]? = some (some (r.rename ρ)) := by
    intro r he
    rw [h.entry, List.getElem?_map, he]; rfl
  intro v s o hrun
  cases o with
  | ok res =>
    obtain ⟨c, vs', s'⟩ := res
    obtain ⟨r, d, vals, he, hr, hsteps⟩ := hrun
    obtain ⟨d₁, vals₁, hr₁, hsteps₁⟩ := h.embedding.run hr hsteps
      (d' := .exit c) (vs' := vs') ⟨rfl, rfl⟩
    exact ⟨_, d₁, vals₁, hentry he, hr₁, hsteps₁⟩
  | stop =>
    obtain ⟨r, d, vals, cfg, he, hr, hsteps, hstop⟩ := hrun
    obtain ⟨d₁, vals₁, cfg', hr₁, hsteps₁, hstop'⟩ := h.embedding.run_stop hr hsteps hstop
    exact ⟨_, d₁, vals₁, cfg', hentry he, hr₁, hsteps₁, hstop'⟩
  | fault => exact hrun

/-- A destination of the diagram: an exit, or a box of the diagram with its routes. -/
def ValidDest (w : WiringDiagram S) : Dest → Prop
  | .exit _ => True
  | .box j _ _ => w.InRange j

/-- A route of the codomain of a homomorphism is the image of a route of the domain at the
same place. -/
theorem Hom.route_inv {ρ : Nat → Nat} {rs' : List (Option WireRoute)} {q : Nat} {r : WireRoute}
    (hq : (rs'.map (Option.map (WireRoute.rename ρ)))[q]? = some (some r)) :
    ∃ r', rs'[q]? = some (some r') ∧ r = r'.rename ρ := by
  rw [List.getElem?_map] at hq
  cases hrs : rs'[q]? with
  | none => rw [hrs] at hq; cases hq
  | some opt =>
    rw [hrs] at hq
    cases opt with
    | none => cases hq
    | some r' =>
      injection hq with hq
      injection hq with hq
      exact ⟨r', rfl, hq.symm⟩

theorem rename_route_inv {ρ : Nat → Nat} {r' : WireRoute} {vals vs : List (Tagged Val)}
    {d : Dest} (hr : routeVals (r'.rename ρ) vals = some (d, vs)) :
    routeVals r' vals = some (r'.dest, vs) ∧ d = r'.dest.rename ρ := by
  obtain ⟨hd, hp⟩ := routeVals_eq_some.mp hr
  exact ⟨routeVals_eq_some.mpr ⟨rfl, hp⟩, hd.symm⟩

/-- A step of the codomain of a homomorphism from the image of a box is a step of the domain
from the box. -/
theorem Hom.lift_step {ρ : Nat → Nat} {w' w : WiringDiagram S} (h : Hom ρ w' w)
    (hclosed : w'.Closed) {i m c : Nat} {vals : List (Tagged Val)} {s : State Part}
    {cfg : Config Val Part} (hi : w'.InRange i)
    (hstep : Step sem asBool w ⟨.box (ρ i) m c, vals, s⟩ cfg) :
    ∃ d', Step sem asBool w' ⟨.box i m c, vals, s⟩ ⟨d', cfg.vals, cfg.state⟩ ∧
      cfg.dest = d'.rename ρ ∧ w'.ValidDest d' := by
  obtain ⟨b', hb'⟩ : ∃ b', w'.boxes[i]? = some b' := ⟨_, List.getElem?_eq_getElem hi.1⟩
  obtain ⟨rs', hrs'⟩ : ∃ rs', w'.afterBox[i]? = some rs' := ⟨_, List.getElem?_eq_getElem hi.2⟩
  have hbox' := h.boxes i b' hb'
  have hafter' := h.after i rs' hrs'
  have hvalid : ∀ {q : Nat} {r' : WireRoute}, rs'[q]? = some (some r') →
      w'.ValidDest r'.dest := by
    intro q r' hq
    cases hd : r'.dest with
    | exit k => trivial
    | box j m' c' => exact hclosed.after i rs' q r' j m' c' hrs' hq hd
  cases hstep with
  | op hbox hroutes hkind hstep' hroute hnext =>
    rw [hbox'] at hbox
    cases hbox
    rw [hafter'] at hroutes
    cases hroutes
    obtain ⟨r', hq, rfl⟩ := Hom.route_inv hroute
    obtain ⟨hnext', hd⟩ := rename_route_inv hnext
    exact ⟨r'.dest, .op hb' hrs' hkind hstep' hq hnext', hd, hvalid hq⟩
  | branch hbox hroutes hkind hin hbool hroute hnext =>
    rw [hbox'] at hbox
    cases hbox
    rw [hafter'] at hroutes
    cases hroutes
    obtain ⟨r', hq, rfl⟩ := Hom.route_inv hroute
    obtain ⟨hnext', hd⟩ := rename_route_inv hnext
    exact ⟨r'.dest, .branch hb' hrs' hkind hin hbool hq hnext', hd, hvalid hq⟩

/-- A sequence of steps of the codomain of a homomorphism from the image of a destination is a
sequence of steps of the domain from the destination. -/
theorem Hom.lift_steps {ρ : Nat → Nat} {w' w : WiringDiagram S} (h : Hom ρ w' w)
    (hclosed : w'.Closed) {c₁ c₂ : Config Val Part} (hsteps : Steps sem asBool w c₁ c₂) :
    ∀ {d₁' : Dest}, w'.ValidDest d₁' → c₁.dest = d₁'.rename ρ →
      ∃ d₂', Steps sem asBool w' ⟨d₁', c₁.vals, c₁.state⟩ ⟨d₂', c₂.vals, c₂.state⟩ ∧
        c₂.dest = d₂'.rename ρ ∧ w'.ValidDest d₂' := by
  induction hsteps with
  | refl c₀ =>
    intro d₁' hv hd
    exact ⟨d₁', .refl _, hd, hv⟩
  | @head c₀ c' c'' hstep hrest ih =>
    intro d₁' hv hd
    obtain ⟨d₀, v₀, s₀⟩ := c₀
    obtain ⟨j, m, k, hbox⟩ := hstep.dest_box
    cases d₁' with
    | exit k' =>
      cases hd
      cases hbox
    | box i m' k' =>
      cases hd
      obtain ⟨d', hstep', hd', hv'⟩ := h.lift_step hclosed hv hstep
      obtain ⟨d₂', hsteps', hd₂, hv₂⟩ := ih hv' hd'
      exact ⟨d₂', .head hstep' hsteps', hd₂, hv₂⟩

/-- A run of the codomain of a homomorphism is a run of the domain, when each route of the
domain goes to a box of the domain. -/
theorem Hom.rel_ge {ρ : Nat → Nat} {w' w : WiringDiagram S} (h : Hom ρ w' w)
    (hclosed : w'.Closed) : w.rel sem asBool ≤ w'.rel sem asBool := by
  have hentry : ∀ {r : WireRoute}, w.entry[0]? = some (some r) →
      ∃ r', w'.entry[0]? = some (some r') ∧ r = r'.rename ρ := by
    intro r he
    rw [h.entry] at he
    exact Hom.route_inv he
  have hstart : ∀ {r' : WireRoute}, w'.entry[0]? = some (some r') → w'.ValidDest r'.dest := by
    intro r' he
    cases hd : r'.dest with
    | exit k => trivial
    | box j m c => exact hclosed.entry 0 r' j m c he hd
  intro v s o hrun
  cases o with
  | ok res =>
    obtain ⟨c, vs', s'⟩ := res
    obtain ⟨r, d, vals, he, hr, hsteps⟩ := hrun
    obtain ⟨r', he', rfl⟩ := hentry he
    obtain ⟨hr', hd⟩ := rename_route_inv hr
    obtain ⟨d₂', hsteps', hd₂, _⟩ := h.lift_steps hclosed hsteps (hstart he') hd
    cases d₂' with
    | exit k =>
      cases hd₂
      exact ⟨r', _, vals, he', hr', hsteps'⟩
    | box j m k => cases hd₂
  | stop =>
    obtain ⟨r, d, vals, cfg, he, hr, hsteps, hstop⟩ := hrun
    obtain ⟨r', he', rfl⟩ := hentry he
    obtain ⟨hr', hd⟩ := rename_route_inv hr
    obtain ⟨d₂', hsteps', hd₂, hv₂⟩ := h.lift_steps hclosed hsteps (hstart he') hd
    obtain ⟨j, m, k, bspec, o, hdest, hbox, hkind, hout⟩ := hstop
    rw [hdest] at hd₂
    cases d₂' with
    | exit k' => cases hd₂
    | box i m' k' =>
      cases hd₂
      obtain ⟨b', hb'⟩ : ∃ b', w'.boxes[i]? = some b' := ⟨_, List.getElem?_eq_getElem hv₂.1⟩
      have hbox' := h.boxes i b' hb'
      rw [hbox'] at hbox
      cases hbox
      exact ⟨r', _, vals, _, he', hr', hsteps', ⟨i, m, k, _, o, rfl, hb', hkind, hout⟩⟩
  | fault => exact hrun

end Transfer

/-! ### Sharing -/

/-- The first result of a function on a list. -/
def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | x :: xs =>
      match f x with
      | some y => some y
      | none => firstSome f xs

theorem firstSome_some {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (h : firstSome f xs = some y) : ∃ x, f x = some y := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    unfold firstSome at h
    cases hx : f x with
    | some y' =>
      rw [hx] at h
      exact ⟨x, by rw [hx, ← h]⟩
    | none =>
      rw [hx] at h
      exact ih h

/-- A list without its element at a place. -/
def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

/-- The map of box numbers that takes box `j` to box `i` and closes the gap at `j`. -/
def mergeMap (i j : Nat) : Nat → Nat :=
  fun k => if k = j then i else if j < k then k - 1 else k

/-- The diagram with box `j` taken as box `i`. -/
def merge (i j : Nat) (w : WiringDiagram S) : WiringDiagram S :=
  { outerIn := w.outerIn
    outerOut := w.outerOut
    boxes := dropAt j w.boxes
    entry := w.entry.map (Option.map (WireRoute.rename (mergeMap i j)))
    afterBox := (dropAt j w.afterBox).map fun rs =>
      rs.map (Option.map (WireRoute.rename (mergeMap i j))) }

section Share

variable [DecidableEq Ty] [DecidableEq S.Op]

/-- Box `j` after box `i` has the content of box `i`, and the routes of the two boxes agree
when `j` is taken as `i`. -/
def sameBox (w : WiringDiagram S) (i j : Nat) : Bool :=
  decide (i < j) && decide (nth? w.boxes i = nth? w.boxes j) &&
  decide ((nth? w.afterBox i).map (fun rs => rs.map (Option.map (WireRoute.rename (mergeMap i j)))) =
    (nth? w.afterBox j).map (fun rs => rs.map (Option.map (WireRoute.rename (mergeMap i j)))))

/-- One merge of two boxes with the same content and the same routes, when the diagram has such
boxes and the merge is a homomorphism. -/
def mergeStep (w : WiringDiagram S) : Option (WiringDiagram S) :=
  firstSome (fun i =>
    firstSome (fun j =>
      match sameBox w i j with
      | false => none
      | true =>
          match homCheck (mergeMap i j) w (merge i j w) with
          | false => none
          | true => some (merge i j w))
      (List.range w.boxes.length))
    (List.range w.boxes.length)

/-- The diagram with its boxes of the same content and the same routes merged, with at most
`fuel` merges. -/
def share : Nat → WiringDiagram S → WiringDiagram S
  | 0, w => w
  | fuel + 1, w =>
      match mergeStep w with
      | none => w
      | some w' => share fuel w'

end Share

/-! ### Unfolding -/

/-- A map of a list with the place of each element, from the place `i`. -/
def mapIdxFrom {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x :: mapIdxFrom f (i + 1) xs

/-- The elements of a list at the places that `p` selects, with the first element at the
place `i`. -/
def keepIdxFrom {α : Type} (p : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
      match p i with
      | true => x :: keepIdxFrom p (i + 1) xs
      | false => keepIdxFrom p (i + 1) xs

/-- The number of the places before `i` that `p` selects. -/
def countBefore (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 =>
      match p i with
      | true => countBefore p i + 1
      | false => countBefore p i

/-- The box that a route goes to. -/
def routeBox : Option WireRoute → Option Nat
  | none => none
  | some r =>
      match r.dest with
      | .exit _ => none
      | .box j _ _ => some j

/-- The headers of the loop on the boxes `inLoop`: the boxes of the loop that the entry of the
diagram or a box outside the loop has a route to. -/
def headers (inLoop : Nat → Bool) (w : WiringDiagram S) : List Nat :=
  (w.entry.filterMap routeBox ++
    (keepIdxFrom (fun i => !inLoop i) 0 w.afterBox).flatMap fun rs =>
      rs.filterMap routeBox).filter inLoop

/-- A box of the loop `inLoop` has a route to a header of the loop. -/
def hasBackEdge (inLoop : Nat → Bool) (w : WiringDiagram S) : Bool :=
  ((keepIdxFrom inLoop 0 w.afterBox).flatMap fun rs => rs.filterMap routeBox).any
    fun j => (headers inLoop w).contains j

/-- A route with its destination at `place j` when `toCopy` selects the box `j` of the
destination. -/
def copyRoute (toCopy : Nat → Bool) (place : Nat → Nat) (r : WireRoute) : WireRoute :=
  match r.dest with
  | .exit c => ⟨.exit c, r.portSrc⟩
  | .box j m c =>
      match toCopy j with
      | true => ⟨.box (place j) m c, r.portSrc⟩
      | false => ⟨.box j m c, r.portSrc⟩

/-- The diagram with a second copy of the boxes of the loop `inLoop`, after the boxes of the
diagram. A back edge is a route from a box of the loop to a header of the loop. A back edge of
the first copy goes to the second copy. A back edge of the second copy stays in the second
copy when `stay` is true, and goes to the first copy when it is false. Each other route of the
second copy goes to the second copy for a box of the loop, and to the first copy for a box
outside the loop. -/
def unfold (stay : Bool) (inLoop : Nat → Bool) (w : WiringDiagram S) : WiringDiagram S :=
  let place := fun j => w.boxes.length + countBefore inLoop j
  let back := fun j => (headers inLoop w).contains j
  { outerIn := w.outerIn
    outerOut := w.outerOut
    boxes := w.boxes ++ keepIdxFrom inLoop 0 w.boxes
    entry := w.entry
    afterBox :=
      mapIdxFrom (fun i rs => rs.map (Option.map
        (copyRoute (fun j => inLoop i && back j) place))) 0 w.afterBox ++
      keepIdxFrom inLoop 0 (w.afterBox.map fun rs => rs.map (Option.map
        (copyRoute (fun j => inLoop j && (stay || !back j)) place))) }

/-- The map of box numbers from the unfolding of the loop `inLoop` of a diagram with `n` boxes
to the diagram. -/
def unfoldMap (inLoop : Nat → Bool) (n : Nat) : Nat → Nat :=
  fun k => match Nat.blt k n with
    | true => k
    | false => nthD (keepIdxFrom inLoop 0 (List.range n)) (k - n) 0

section Unfold

variable [DecidableEq Ty] [DecidableEq S.Op]

/-- The unfolding of a loop of a diagram, when the loop has a back edge, the unfolding is a
homomorphism to the diagram, and its routes go to its boxes; the diagram in the other case. -/
def unfoldChecked (stay : Bool) (inLoop : Nat → Bool) (w : WiringDiagram S) :
    WiringDiagram S :=
  match hasBackEdge inLoop w &&
      homCheck (unfoldMap inLoop w.boxes.length) (unfold stay inLoop w) w &&
      closedCheck (unfold stay inLoop w) with
  | true => unfold stay inLoop w
  | false => w

/-- The first round of the loop `inLoop` outside the loop. -/
def unpeel (inLoop : Nat → Bool) (w : WiringDiagram S) : WiringDiagram S :=
  unfoldChecked true inLoop w

/-- Two rounds of the loop `inLoop` for each back edge. -/
def unroll2 (inLoop : Nat → Bool) (w : WiringDiagram S) : WiringDiagram S :=
  unfoldChecked false inLoop w

end Unfold

/-! ### The runs of the passes -/

section Passes

variable [DecidableEq Ty] [DecidableEq S.Op] {Val : Ty → Type} {Part : Eff → Type}
  [DecidableEq Eff] {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

theorem mergeStep_rel {w w' : WiringDiagram S} (h : mergeStep w = some w') :
    w.rel sem asBool ≤ w'.rel sem asBool := by
  obtain ⟨i, hi⟩ := firstSome_some h
  obtain ⟨j, hj⟩ := firstSome_some hi
  cases hs : sameBox w i j with
  | false => simp only [hs] at hj; cases hj
  | true =>
    simp only [hs] at hj
    cases hc : homCheck (mergeMap i j) w (merge i j w) with
    | false => simp only [hc] at hj; cases hj
    | true =>
      simp only [hc] at hj
      injection hj with hj
      subst hj
      exact (hom_of_check hc).rel_le

/-- A run of a diagram is a run of the diagram with shared boxes. -/
theorem share_rel (fuel : Nat) (w : WiringDiagram S) :
    w.rel sem asBool ≤ (share fuel w).rel sem asBool := by
  induction fuel generalizing w with
  | zero => exact ExitRel.le_refl _
  | succ fuel ih =>
    unfold share
    cases hm : mergeStep w with
    | none => exact ExitRel.le_refl _
    | some w' => exact ExitRel.le_trans (mergeStep_rel hm) (ih w')

theorem unfoldChecked_rel (stay : Bool) (inLoop : Nat → Bool) (w : WiringDiagram S) :
    w.rel sem asBool ≤ (unfoldChecked stay inLoop w).rel sem asBool := by
  unfold unfoldChecked
  cases hc : hasBackEdge inLoop w &&
      homCheck (unfoldMap inLoop w.boxes.length) (unfold stay inLoop w) w &&
      closedCheck (unfold stay inLoop w) with
  | false => exact ExitRel.le_refl _
  | true =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (hom_of_check hc.1.2).rel_ge (closed_of_check hc.2)

/-- A run of a diagram is a run of the diagram with the first round of the loop `inLoop`
outside the loop. -/
theorem unpeel_rel (inLoop : Nat → Bool) (w : WiringDiagram S) :
    w.rel sem asBool ≤ (unpeel inLoop w).rel sem asBool :=
  unfoldChecked_rel true inLoop w

/-- A run of a diagram is a run of the diagram with two rounds of the loop `inLoop` for each
back edge. -/
theorem unroll2_rel (inLoop : Nat → Bool) (w : WiringDiagram S) :
    w.rel sem asBool ≤ (unroll2 inLoop w).rel sem asBool :=
  unfoldChecked_rel false inLoop w

end Passes

end WiringDiagram

end Sonatina
