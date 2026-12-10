import Sonatina.DiagramRun
import Sonatina.Sharing

/-!
# Homomorphisms of wiring diagrams and the runs of the sharing passes

A homomorphism of wiring diagrams renames the box numbers. `HomAt ρ w w'` is the statement that
`ρ` is a homomorphism from `w` to `w'`, with each lookup by `nth?`, and `ClosedAt w` is the
statement that each route of `w` goes to an exit or to a box of `w`. The decidable checks
`homCheck` and `closedCheck` give the two statements (`homAt_of_check`, `closedAt_of_check`).

One step of a diagram commutes with the renaming of a homomorphism (`stepRename`), at each
configuration whose destination is an exit or a box of the domain. A step of the domain is a
step of the codomain at the renamed configuration (`stepForward`), so a homomorphism is a
simulation of the steps of the domain by the steps of the codomain (`HomAt.forward`). When the
domain is closed, a step of the codomain at a renamed configuration is the image of a step of
the domain (`stepBackward`), and the homomorphism is a simulation of the steps of the codomain
by the steps of the domain (`HomAt.backward`). A simulation of the steps gives the runs
(`StepSim.run`): `HomAt.run` and `HomAt.lift` take a run from an outer input case to a run of
the other diagram from the same input case, with the same end.

The three passes of `Sonatina.Sharing` keep each run from an outer input case, with its end:
`shareRun` for the tail sharing, and `unpeelRun` and `unroll2Run` for the two unfoldings of a
loop. Each pass gives its input when its check fails, so its map of the runs has no condition.

## References

Kondyrev, Spivak, "The compact double category Int(Poly_★) models control flow and data
transformations", 2026, for the wiring diagrams. Lawrence, "Optimizing compilation with the
Value State Dependence Graph", University of Cambridge technical report UCAM-CL-TR-705, 2007,
§5.4, for the tail sharing and the unfoldings of a loop.
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

open Prelude
open scoped Prelude

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### Lists and checks -/

/-- The element of a mapped list is the map of the element. -/
def nth?Map {α β : Type} (f : α → β) :
    (xs : List α) → (i : Nat) → nth? (xs.map f) i ≡ (nth? xs i).map f
  | [], _ => .refl
  | _ :: _, 0 => .refl
  | _ :: xs, i + 1 => nth?Map f xs i

/-- An index with an element is below the length. -/
theorem nth?_lt {α : Type} : ∀ {xs : List α} {i : Nat} {x : α}, nth? xs i = some x →
    i < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (nth?_lt (xs := xs) h)

/-- An index below the length has an element. -/
theorem nth?_of_lt {α : Type} : ∀ {xs : List α} {i : Nat}, i < xs.length →
    ∃ x, nth? xs i = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, _ + 1, h => nth?_of_lt (xs := xs) (Nat.lt_of_succ_lt_succ h)

/-- A mapped option with a value is the map of a value. -/
theorem map_eq_some {α β : Type} {f : α → β} : ∀ {x : Option α} {y : β}, x.map f = some y →
    ∃ a, x = some a ∧ f a = y
  | none, _, h => nomatch h
  | some a, _, h => ⟨a, rfl, Option.some.inj h⟩

/-- The first part of a true conjunction is true. -/
theorem and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

/-- The second part of a true conjunction is true. -/
theorem and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

/-- A check of each element of a list holds at each index with an element. -/
theorem all_nth {α : Type} {p : α → Bool} : ∀ {xs : List α} {i : Nat} {x : α},
    xs.all p = true → nth? xs i = some x → p x = true
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, hall, h => Option.some.inj h ▸ and_true_left hall
  | _ :: xs, _ + 1, _, hall, h => all_nth (xs := xs) (and_true_right hall) h

/-- A check of each number that `List.range.loop` puts before a list holds at each number below
the bound and at each element of the list. -/
theorem all_range_loop (p : Nat → Bool) : ∀ (n : Nat) (acc : List Nat),
    (List.range.loop n acc).all p = true → (∀ i, i < n → p i = true) ∧ acc.all p = true
  | 0, _, h => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | n + 1, acc, h =>
    have ih := all_range_loop p n (n :: acc) h
    ⟨fun i hi =>
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | .inl hlt => ih.1 i hlt
      | .inr heq => heq ▸ and_true_left ih.2,
     and_true_right ih.2⟩

/-- A check of each number below a bound holds at each number below the bound. -/
theorem all_range {p : Nat → Bool} {n : Nat} (h : (List.range n).all p = true) {i : Nat}
    (hi : i < n) : p i = true :=
  (all_range_loop p n [] h).1 i hi

/-! ### Homomorphisms and closed diagrams, with each lookup by `nth?` -/

/-- A configuration with the box number of its destination changed by `ρ`. -/
def Config.rename (ρ : Nat → Nat) {Val : Ty → Type} {Part : Eff → Type} (c : Config Val Part) :
    Config Val Part :=
  ⟨c.dest.rename ρ, c.vals, c.state⟩

/-- A homomorphism from `w` to `w'`: box `i` of `w` is box `ρ i` of `w'`, and the routes of
`w` with their box numbers changed by `ρ` are the routes of `w'`. -/
structure HomAt (ρ : Nat → Nat) (w w' : WiringDiagram S) : Prop where
  boxes : ∀ i b, nth? w.boxes i = some b → nth? w'.boxes (ρ i) = some b
  after : ∀ i rs, nth? w.afterBox i = some rs →
    nth? w'.afterBox (ρ i) = some (rs.map (Option.map (WireRoute.rename ρ)))
  entry : w'.entry = w.entry.map (Option.map (WireRoute.rename ρ))

/-- Each route of the diagram goes to an exit or to a box of the diagram. -/
structure ClosedAt (w : WiringDiagram S) : Prop where
  after : ∀ (i : Nat) (rs : List (Option WireRoute)) (q : Nat) (r : WireRoute) (j m c : Nat),
    nth? w.afterBox i = some rs → nth? rs q = some (some r) → r.dest = Dest.box j m c →
    w.InRange j
  entry : ∀ (q : Nat) (r : WireRoute) (j m c : Nat),
    nth? w.entry q = some (some r) → r.dest = Dest.box j m c → w.InRange j

/-- A route that passes the check of its destination and goes to a box goes to a box of the
diagram. -/
theorem routeInRange_box {w : WiringDiagram S} : ∀ {r : WireRoute} {j m c : Nat},
    routeInRange w (some r) = true → r.dest = Dest.box j m c → w.InRange j
  | ⟨_, _⟩, _, _, _, h, rfl =>
    ⟨of_decide_eq_true (and_true_left h), of_decide_eq_true (and_true_right h)⟩

/-- A diagram that passes `closedCheck` is closed. -/
theorem closedAt_of_check {w : WiringDiagram S} (h : closedCheck w = true) : ClosedAt w :=
  have hafter : w.afterBox.all (fun rs => rs.all (routeInRange w)) = true := and_true_left h
  have hentry : w.entry.all (routeInRange w) = true := and_true_right h
  { after := fun _ rs _ _ _ _ _ hi hq hd =>
      have hrs : rs.all (routeInRange w) = true :=
        all_nth (p := fun rs => List.all rs (routeInRange w)) hafter hi
      routeInRange_box (all_nth hrs hq) hd
    entry := fun _ _ _ _ _ hq hd => routeInRange_box (all_nth hentry hq) hd }

/-- A map of box numbers that passes `homCheck` is a homomorphism. -/
theorem homAt_of_check [DecidableEq Ty] [DecidableEq S.Op] {ρ : Nat → Nat}
    {w w' : WiringDiagram S} (h : homCheck ρ w w' = true) : HomAt ρ w w' where
  boxes _ _ hb :=
    (of_decide_eq_true (all_range (and_true_left (and_true_left h)) (nth?_lt hb))).trans hb
  after _ _ hrs :=
    (of_decide_eq_true (all_range (and_true_right (and_true_left h)) (nth?_lt hrs))).trans
      (congrArg (Option.map _) hrs)
  entry := of_decide_eq_true (and_true_right h)

/-- A homomorphism has the box of the domain at the image of each box number of the domain. -/
theorem HomAt.boxes_eq {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') {i : Nat}
    (hi : i < w.boxes.length) : nth? w'.boxes (ρ i) = nth? w.boxes i :=
  match nth?_of_lt hi with
  | ⟨b, hb⟩ => (h.boxes i b hb).trans hb.symm

/-- A homomorphism has the renamed routes of the domain at the image of each box number of the
domain. -/
theorem HomAt.after_eq {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') {i : Nat}
    (hi : i < w.afterBox.length) :
    nthD w'.afterBox (ρ i) [] = (nthD w.afterBox i []).map (Option.map (WireRoute.rename ρ)) :=
  match nth?_of_lt hi with
  | ⟨rs, hrs⟩ => by
    unfold nthD
    rw [hrs, h.after i rs hrs]

/-- A destination is a destination of the diagram when it is no box or a box of the diagram. -/
theorem validDest_of_box [DecidableEq Eff] {w : WiringDiagram S} : ∀ (d : Dest),
    (∀ j m c, d = Dest.box j m c → w.InRange j) → w.ValidDest d
  | .exit _, _ => trivial
  | .box j m c, h => h j m c rfl

/-! ### The renaming of a route -/

section Routes

variable {Val : Ty → Type} {Part : Eff → Type}

/-- The end of a route is its destination with the values that its port map pulls. -/
def routeValsMap {α : Type} (r : WireRoute) (vals : List α) :
    routeVals r vals ≡ (PolyMap.pullPorts r.portSrc vals).map fun v => (r.dest, v) := by
  unfold routeVals
  cases PolyMap.pullPorts r.portSrc vals with
  | none => exact .refl
  | some _ => exact .refl

/-- The destination at the end of a route is the destination of the route. -/
theorem routeVals_dest {α : Type} {r : WireRoute} {vals : List α} {p : Dest × List α}
    (h : routeVals r vals = some p) : p.1 = r.dest :=
  match map_eq_some ((routeValsMap r vals).toEq.symm.trans h) with
  | ⟨_, _, hp⟩ => hp ▸ rfl

/-- The configuration at the end of a route has the destination of the route. -/
theorem routeConfig_dest {vals : List (Tagged Val)} {s : State Part} :
    ∀ (o : Option (Option WireRoute)) {c : Config Val Part}, routeConfig vals s o = some c →
      ∃ r, o = some (some r) ∧ r.dest = c.dest
  | none, _, h => nomatch h
  | some none, _, h => nomatch h
  | some (some r), _, h =>
    match map_eq_some h with
    | ⟨_, hp, hc⟩ => ⟨r, rfl, hc ▸ (routeVals_dest hp).symm⟩

/-- The pulled values with a renamed destination, as a configuration. -/
def pulledRename (ρ : Nat → Nat) (d : Dest) (s : State Part) :
    (x : Option (List (Tagged Val))) →
    (x.map fun v => (d.rename ρ, v)).map (fun (p : Dest × List (Tagged Val)) => (⟨p.1, p.2, s⟩ : Config Val Part)) ≡
      ((x.map fun v => (d, v)).map fun (p : Dest × List (Tagged Val)) => (⟨p.1, p.2, s⟩ : Config Val Part)).map
        (Config.rename ρ)
  | none => .refl
  | some _ => .refl

/-- The configuration at the end of a renamed route is the renamed configuration at the end of
the route. -/
def routeConfigRename (ρ : Nat → Nat) (vals : List (Tagged Val)) (s : State Part) :
    (o : Option (Option WireRoute)) →
    routeConfig vals s (o.map (Option.map (WireRoute.rename ρ))) ≡
      (routeConfig vals s o).map (Config.rename ρ)
  | none => .refl
  | some none => .refl
  | some (some r) =>
    ((Identity.cong (Option.map fun (p : Dest × List (Tagged Val)) => (⟨p.1, p.2, s⟩ : Config Val Part))
        (routeValsMap (r.rename ρ) vals)).trans
      (pulledRename ρ r.dest s (PolyMap.pullPorts r.portSrc vals))).trans
      (Identity.cong
        (fun x => (x.map fun (p : Dest × List (Tagged Val)) => (⟨p.1, p.2, s⟩ : Config Val Part)).map (Config.rename ρ))
        (routeValsMap r vals)).symm

/-- The first configuration of the codomain of a homomorphism is the renamed first
configuration of the domain. -/
def entryConfigRename {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') (inCase : Nat)
    (inVals : List (Tagged Val)) (s : State Part) :
    entryConfig w' inCase inVals s ≡ (entryConfig w inCase inVals s).map (Config.rename ρ) :=
  ((Identity.cong (fun entry => routeConfig inVals s (nth? entry inCase))
      (Identity.ofEq h.entry)).trans
    (Identity.cong (routeConfig inVals s)
      (nth?Map (Option.map (WireRoute.rename ρ)) w.entry inCase))).trans
    (routeConfigRename ρ inVals s (nth? w.entry inCase))

/-- A next configuration and its renaming, as results of a step. -/
def mapInrRename (ρ : Nat → Nat) : (x : Option (Config Val Part)) →
    (x.map (Config.rename ρ)).map (Sum.inr (α := End Val Part)) ≡
      (x.map Sum.inr).map (Sum.map id (Config.rename ρ))
  | none => .refl
  | some _ => .refl

/-- The step after a box with renamed routes is the renamed step after the box. -/
def followRename (ρ : Nat → Nat) (routes : List (Option WireRoute)) :
    (out : BoxEnd Val Part) →
    follow (routes.map (Option.map (WireRoute.rename ρ))) out ≡
      (follow routes out).map (Sum.map id (Config.rename ρ))
  | none => .refl
  | some out =>
    ((Identity.cong (fun o => (routeConfig out.2.1 out.2.2 o).map Sum.inr)
        (nth?Map (Option.map (WireRoute.rename ρ)) routes out.1)).trans
      (Identity.cong (Option.map Sum.inr)
        (routeConfigRename ρ out.2.1 out.2.2 (nth? routes out.1)))).trans
      (mapInrRename ρ (routeConfig out.2.1 out.2.2 (nth? routes out.1)))

/-- The step after the box of a lookup with renamed routes is the renamed step. -/
def bindFollowRename (ρ : Nat → Nat) (routes : List (Option WireRoute)) :
    (x : Option (BoxEnd Val Part)) →
    x.bind (follow (routes.map (Option.map (WireRoute.rename ρ)))) ≡
      (x.bind (follow routes)).map (Sum.map id (Config.rename ρ))
  | none => .refl
  | some out => followRename ρ routes out

/-- A step after a box with no route is a stop, and it is the step after the box with each list
of routes. -/
def bindFollowNil (ρ : Nat → Nat) : (x : Option (BoxEnd Val Part)) →
    {r : End Val Part ⊕ Config Val Part} → x.bind (follow []) ≡ some r →
    (routes : List (Option WireRoute)) →
    x.bind (follow routes) ≡ some (Sum.map id (Config.rename ρ) r)
  | none, _, p, _ => (Identity.noneNotSome p).elim
  | some none, _, p, _ => Identity.cong (Option.map (Sum.map id (Config.rename ρ))) p
  | some (some _), _, p, _ => (Identity.noneNotSome p).elim

/-- A step after a box, to a list of routes that has the renamed routes of each list of routes
of the first lookup. -/
def routesForward (ρ : Nat → Nat) (x : Option (BoxEnd Val Part)) :
    (found found' : Option (List (Option WireRoute))) →
    (∀ rs, found = some rs → found' = some (rs.map (Option.map (WireRoute.rename ρ)))) →
    {r : End Val Part ⊕ Config Val Part} → x.bind (follow (found.getD [])) ≡ some r →
    x.bind (follow (found'.getD [])) ≡ some (Sum.map id (Config.rename ρ) r)
  | none, found', _, _, p => bindFollowNil ρ x p (found'.getD [])
  | some rs, _, h, _, p =>
    Identity.transport
      (fun found' => x.bind (follow (Option.getD found' [])) ≡ some _)
      (Identity.ofEq (h rs rfl).symm)
      ((bindFollowRename ρ rs x).trans
        (Identity.cong (Option.map (Sum.map id (Config.rename ρ))) p))

/-- A step to a next configuration after a box takes a route of the list of routes. -/
theorem bind_follow_inr {routes : List (Option WireRoute)} : ∀ (x : Option (BoxEnd Val Part))
    {c' : Config Val Part}, x.bind (follow routes) = some (.inr c') →
      ∃ q r, nth? routes q = some (some r) ∧ r.dest = c'.dest
  | none, _, h => nomatch h
  | some none, _, h => nomatch h
  | some (some out), _, h =>
    match map_eq_some h with
    | ⟨_, hc, hinr⟩ =>
      match routeConfig_dest _ (Sum.inr.inj hinr ▸ hc) with
      | ⟨r, hr, hd⟩ => ⟨out.1, r, hr, hd⟩

end Routes

/-! ### One step and a homomorphism -/

section Steps

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
  {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

/-- A step at the box of a lookup, when a second lookup has each box of the first: the two
lookups are the same. -/
theorem box_eq_of_step {m : Nat} {vals : List (Tagged Val)} {s : State Part}
    {g : BoxEnd Val Part → Option (End Val Part ⊕ Config Val Part)}
    {r : End Val Part ⊕ Config Val Part} :
    ∀ (found found' : Option (BoxSpec S)), (∀ b, found = some b → found' = some b) →
      (boxStep sem asBool m vals s found).bind g = some r → found' = found
  | none, _, _, p => nomatch p
  | some b, _, h, _ => h b rfl

/-- An element of the list at a place of a list of lists, with the empty list at a place with
no list. -/
theorem nth?_nthD_nil {α : Type} {xss : List (List α)} {i q : Nat} {x : α}
    (h : nth? (nthD xss i []) q = some x) : ∃ xs, nth? xss i = some xs ∧ nth? xs q = some x := by
  unfold nthD at h
  cases hx : nth? xss i with
  | none => rw [hx] at h; cases h
  | some xs => rw [hx] at h; exact ⟨xs, rfl, h⟩

/-- A step of the domain of a homomorphism is a step of the codomain at the renamed
configuration, with the renamed result. -/
def stepForward {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') :
    (c : Config Val Part) → {r : End Val Part ⊕ Config Val Part} →
    step sem asBool w c ≡ some r →
    step sem asBool w' (c.rename ρ) ≡ some (Sum.map id (Config.rename ρ) r)
  | ⟨.exit _, _, _⟩, _, p => Identity.cong (Option.map (Sum.map id (Config.rename ρ))) p
  | ⟨.box i m _, vals, s⟩, r, p =>
    Identity.transport
      (fun found => (boxStep sem asBool m vals s found).bind (follow (nthD w'.afterBox (ρ i) [])) ≡
        some (Sum.map id (Config.rename ρ) r))
      (Identity.ofEq
        (box_eq_of_step (nth? w.boxes i) (nth? w'.boxes (ρ i)) (h.boxes i) p.toEq).symm)
      (routesForward ρ (boxStep sem asBool m vals s (nth? w.boxes i)) (nth? w.afterBox i)
        (nth? w'.afterBox (ρ i)) (h.after i) p)

/-- One step commutes with the renaming of a homomorphism, at a configuration whose destination
is an exit or a box of the domain. -/
def stepRename {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') :
    (c : Config Val Part) → w.ValidDest c.dest →
    step sem asBool w' (c.rename ρ) ≡
      (step sem asBool w c).map (Sum.map id (Config.rename ρ))
  | ⟨.exit _, _, _⟩, _ => .refl
  | ⟨.box i m _, vals, s⟩, hv =>
    Identity.transport
      (fun found => (boxStep sem asBool m vals s found).bind (follow (nthD w'.afterBox (ρ i) [])) ≡
        ((boxStep sem asBool m vals s (nth? w.boxes i)).bind (follow (nthD w.afterBox i []))).map
          (Sum.map id (Config.rename ρ)))
      (Identity.ofEq (h.boxes_eq hv.1).symm)
      (Identity.transport
        (fun routes => (boxStep sem asBool m vals s (nth? w.boxes i)).bind (follow routes) ≡
          ((boxStep sem asBool m vals s (nth? w.boxes i)).bind
            (follow (nthD w.afterBox i []))).map (Sum.map id (Config.rename ρ)))
        (Identity.ofEq (h.after_eq hv.2).symm)
        (bindFollowRename ρ (nthD w.afterBox i []) (boxStep sem asBool m vals s (nth? w.boxes i))))

/-- A step of a closed diagram to a next configuration goes to a destination of the diagram. -/
theorem step_valid {w : WiringDiagram S} (hclosed : ClosedAt w) :
    ∀ {c c' : Config Val Part}, step sem asBool w c = some (.inr c') → w.ValidDest c'.dest
  | ⟨.exit _, _, _⟩, _, h => nomatch h
  | ⟨.box i _ _, _, _⟩, _, h =>
    match bind_follow_inr _ h with
    | ⟨q, r, hr, hd⟩ =>
      match nth?_nthD_nil hr with
      | ⟨rs, hrs, hq⟩ =>
        hd ▸ validDest_of_box r.dest fun j m k hj => hclosed.after i rs q r j m k hrs hq hj

/-- The first configuration of a closed diagram is at a destination of the diagram. -/
theorem entryConfig_valid {w : WiringDiagram S} (hclosed : ClosedAt w) {inCase : Nat}
    {inVals : List (Tagged Val)} {s : State Part} {c : Config Val Part}
    (h : entryConfig w inCase inVals s = some c) : w.ValidDest c.dest :=
  match routeConfig_dest _ h with
  | ⟨r, hr, hd⟩ =>
    hd ▸ validDest_of_box r.dest fun j m k hj => hclosed.entry inCase r j m k hr hj

/-- A step of the codomain of a homomorphism at a renamed configuration is the image of a step
of the domain, at a configuration whose destination is an exit or a box of the domain. -/
def stepBackward {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w')
    {c : Config Val Part} (hv : w.ValidDest c.dest) {r' : End Val Part ⊕ Config Val Part}
    (p : step sem asBool w' (c.rename ρ) ≡ some r') :
    (r : End Val Part ⊕ Config Val Part) ×
      ((step sem asBool w c ≡ some r) × (Sum.map id (Config.rename ρ) r ≡ r')) :=
  Identity.ofMapSome (step sem asBool w c) ((stepRename h c hv).symm.trans p)

/-! ### A homomorphism as a simulation -/

/-- A homomorphism as a simulation of the steps of its domain by the steps of its codomain. A
configuration of the domain is related to its renamed configuration, and an end is related to
the same end. -/
def HomAt.forward {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') :
    StepSim (Stepped sem asBool w) (Stepped sem asBool w') (fun c x => x ≡ c.rename ρ)
      (fun e e' => e' ≡ e) where
  exit c e p _ i :=
    ⟨e, .exit (Identity.transport (fun x => step sem asBool w' x ≡ some (.inl e)) i.symm
      (stepForward h c p)), .refl⟩
  next c c' p _ i :=
    ⟨c'.rename ρ, Prelude.Steps.single (Identity.transport
      (fun x => step sem asBool w' x ≡ some (.inr (c'.rename ρ))) i.symm (stepForward h c p)),
      .refl⟩

/-- The configuration `x` is the configuration `c` renamed by `ρ`, and the destination of `c`
is an exit or a box of the diagram `w`. -/
structure Config.ImageOf (ρ : Nat → Nat) (w : WiringDiagram S) (x c : Config Val Part) :
    Type where
  /-- The identity of `x` and the renamed `c`. -/
  image : x ≡ c.rename ρ
  /-- The destination of `c` is an exit or a box of `w`. -/
  valid : w.ValidDest c.dest

/-- The run of the domain to an end, from a step of the domain whose renamed result is the
end. -/
def backwardExit {ρ : Nat → Nat} {w : WiringDiagram S} {c : Config Val Part}
    {e' : End Val Part} : (r : End Val Part ⊕ Config Val Part) → step sem asBool w c ≡ some r →
    Sum.map id (Config.rename ρ) r ≡ .inl e' →
    (e : End Val Part) × Run sem asBool w c e × (e ≡ e')
  | .inl e, p, q => ⟨e, .exit p, Identity.inlInject q⟩
  | .inr _, _, q => (Identity.inrNotInl q).elim

/-- The step of a closed domain to a next configuration, from a step of the domain whose
renamed result is a next configuration. -/
def backwardNext {ρ : Nat → Nat} {w : WiringDiagram S} (hclosed : ClosedAt w)
    {c x' : Config Val Part} : (r : End Val Part ⊕ Config Val Part) →
    step sem asBool w c ≡ some r → Sum.map id (Config.rename ρ) r ≡ .inr x' →
    (c' : Config Val Part) × Prelude.Steps (Stepped sem asBool w).continues c c' ×
      Config.ImageOf ρ w x' c'
  | .inl _, _, q => (Identity.inlNotInr q).elim
  | .inr c', p, q =>
    ⟨c', Prelude.Steps.single p, ⟨(Identity.inrInject q).symm, step_valid hclosed p.toEq⟩⟩

/-- A homomorphism from a closed diagram as a simulation of the steps of its codomain by the
steps of its domain. A renamed configuration is related to the configuration of the domain, at
an exit or a box of the domain, and an end is related to the same end. -/
def HomAt.backward {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w')
    (hclosed : ClosedAt w) :
    StepSim (Stepped sem asBool w') (Stepped sem asBool w)
      (fun x c => Config.ImageOf ρ w x c) (fun e' e => e ≡ e') where
  exit _ e' p _ i :=
    let found := stepBackward h i.valid
      (Identity.transport (fun x => step sem asBool w' x ≡ some (.inl e')) i.image p)
    backwardExit found.1 found.2.1 found.2.2
  next _ x' p _ i :=
    let found := stepBackward h i.valid
      (Identity.transport (fun x => step sem asBool w' x ≡ some (.inr x')) i.image p)
    backwardNext hclosed found.1 found.2.1 found.2.2

/-- A run of the domain of a homomorphism from an outer input case is a run of the codomain
from the same input case, with the same end. -/
def HomAt.run {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w') {inCase : Nat}
    {inVals : List (Tagged Val)} {s : State Part} {c : Config Val Part} {e : End Val Part}
    (start : entryConfig w inCase inVals s ≡ some c) (run : Run sem asBool w c e) :
    (c' : Config Val Part) × (entryConfig w' inCase inVals s ≡ some c') ×
      Run sem asBool w' c' e :=
  let found := (h.forward (sem := sem) (asBool := asBool)).run run (c.rename ρ) .refl
  ⟨c.rename ρ,
    (entryConfigRename h inCase inVals s).trans
      (Identity.cong (Option.map (Config.rename ρ)) start),
    Identity.transport (fun e' => Run sem asBool w' (c.rename ρ) e') found.2.2 found.2.1⟩

/-- A run of the codomain of a homomorphism from an outer input case is a run of the domain
from the same input case, with the same end, when the domain is closed. -/
def HomAt.lift {ρ : Nat → Nat} {w w' : WiringDiagram S} (h : HomAt ρ w w')
    (hclosed : ClosedAt w) {inCase : Nat} {inVals : List (Tagged Val)} {s : State Part}
    {c' : Config Val Part} {e : End Val Part}
    (start : entryConfig w' inCase inVals s ≡ some c') (run : Run sem asBool w' c' e) :
    (c : Config Val Part) × (entryConfig w inCase inVals s ≡ some c) × Run sem asBool w c e :=
  let first := Identity.ofMapSome (entryConfig w inCase inVals s)
    ((entryConfigRename h inCase inVals s).symm.trans start)
  let found := (h.backward (sem := sem) (asBool := asBool) hclosed).run run first.1
    ⟨first.2.2.symm, entryConfig_valid hclosed first.2.1.toEq⟩
  ⟨first.1, first.2.1,
    Identity.transport (fun e' => Run sem asBool w first.1 e') found.2.2 found.2.1⟩

end Steps

/-! ### The runs of the passes -/

section Passes

variable [DecidableEq Ty] [DecidableEq S.Op]

/-- The first result of a function on a list with a first element that has a result. -/
theorem firstSome_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {y : β}
    (hx : f x = some y) : firstSome f (x :: xs) = some y := by
  rw [firstSome, hx]

/-- The first result of a function on a list with a first element that has no result. -/
theorem firstSome_cons_none {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    (hx : f x = none) : firstSome f (x :: xs) = firstSome f xs := by
  rw [firstSome, hx]

/-- An element of a list at which a function has the first result on the list. -/
def firstSomeWitness {α β : Type} (f : α → Option β) {y : β} :
    (xs : List α) → firstSome f xs = some y → {x : α // f x = some y}
  | [], h => nomatch h
  | x :: xs, h =>
    match hx : f x with
    | some _ => ⟨x, hx.trans ((firstSome_cons_some hx).symm.trans h)⟩
    | none => firstSomeWitness f xs ((firstSome_cons_none hx).symm.trans h)

/-- The merge of two boxes that `mergeStep` tries is a homomorphism to its result. -/
theorem homAt_of_mergeCandidate {w w' : WiringDiagram S} {i j : Nat}
    (h : (match sameBox w i j with
      | false => none
      | true =>
          match homCheck (mergeMap i j) w (merge i j w) with
          | false => none
          | true => some (merge i j w)) = some w') :
    HomAt (mergeMap i j) w w' := by
  cases hs : sameBox w i j with
  | false => rw [hs] at h; cases h
  | true =>
    rw [hs] at h
    cases hc : homCheck (mergeMap i j) w (merge i j w) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases h
      exact homAt_of_check hc

/-- The map of box numbers of one merge, with the evidence that it is a homomorphism from the
diagram to the merged diagram. -/
def mergeStepMap {w w' : WiringDiagram S} (hm : mergeStep w = some w') :
    {ρ : Nat → Nat // HomAt ρ w w'} :=
  let first := firstSomeWitness _ _ hm
  let second := firstSomeWitness _ _ first.property
  ⟨mergeMap first.val second.val, homAt_of_mergeCandidate second.property⟩

/-- The sharing of a diagram with no merge is the diagram. -/
theorem share_succ_none {fuel : Nat} {w : WiringDiagram S} (h : mergeStep w = none) :
    share (fuel + 1) w = w := by
  rw [share, h]

/-- The sharing of a diagram with a merge is the sharing of the merged diagram, with one merge
less. -/
theorem share_succ_some {fuel : Nat} {w w' : WiringDiagram S} (h : mergeStep w = some w') :
    share (fuel + 1) w = share fuel w' := by
  rw [share, h]

/-- The checked unfolding of a loop is the unfolding when the checks pass. -/
theorem unfoldChecked_of_true {stay : Bool} {inLoop : Nat → Bool} {w : WiringDiagram S}
    (h : (hasBackEdge inLoop w &&
      homCheck (unfoldMap inLoop w.boxes.length) (unfold stay inLoop w) w &&
      closedCheck (unfold stay inLoop w)) = true) :
    unfoldChecked stay inLoop w = unfold stay inLoop w := by
  unfold unfoldChecked
  rw [h]

/-- The checked unfolding of a loop is the diagram when a check fails. -/
theorem unfoldChecked_of_false {stay : Bool} {inLoop : Nat → Bool} {w : WiringDiagram S}
    (h : (hasBackEdge inLoop w &&
      homCheck (unfoldMap inLoop w.boxes.length) (unfold stay inLoop w) w &&
      closedCheck (unfold stay inLoop w)) = false) :
    unfoldChecked stay inLoop w = w := by
  unfold unfoldChecked
  rw [h]

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff] {sem : OpSem S Val Part}
  {asBool : Tagged Val → Option Bool}

/-- A run of a diagram from an outer input case is a run of the diagram with shared boxes from
the same input case, with the same end. -/
def shareRun : (fuel : Nat) → (w : WiringDiagram S) → {inCase : Nat} →
    {inVals : List (Tagged Val)} → {s : State Part} → {c : Config Val Part} →
    {e : End Val Part} → entryConfig w inCase inVals s ≡ some c → Run sem asBool w c e →
    (c' : Config Val Part) × (entryConfig (share fuel w) inCase inVals s ≡ some c') ×
      Run sem asBool (share fuel w) c' e
  | 0, _, _, _, _, c, _, start, run => ⟨c, start, run⟩
  | fuel + 1, w, inCase, inVals, s, c, e, start, run =>
    match hm : mergeStep w with
    | none =>
      Identity.transport
        (fun d => (c' : Config Val Part) × (entryConfig d inCase inVals s ≡ some c') ×
          Run sem asBool d c' e)
        (Identity.ofEq (share_succ_none hm).symm) ⟨c, start, run⟩
    | some w' =>
      let merged := (mergeStepMap hm).property.run start run
      Identity.transport
        (fun d => (c' : Config Val Part) × (entryConfig d inCase inVals s ≡ some c') ×
          Run sem asBool d c' e)
        (Identity.ofEq (share_succ_some hm).symm) (shareRun fuel w' merged.2.1 merged.2.2)

/-- A run of a diagram from an outer input case is a run of the checked unfolding of a loop of
the diagram from the same input case, with the same end. -/
def unfoldCheckedRun (stay : Bool) (inLoop : Nat → Bool) (w : WiringDiagram S) {inCase : Nat}
    {inVals : List (Tagged Val)} {s : State Part} {c : Config Val Part} {e : End Val Part}
    (start : entryConfig w inCase inVals s ≡ some c) (run : Run sem asBool w c e) :
    (c' : Config Val Part) ×
      (entryConfig (unfoldChecked stay inLoop w) inCase inVals s ≡ some c') ×
      Run sem asBool (unfoldChecked stay inLoop w) c' e :=
  match hc : hasBackEdge inLoop w &&
      homCheck (unfoldMap inLoop w.boxes.length) (unfold stay inLoop w) w &&
      closedCheck (unfold stay inLoop w) with
  | false =>
    Identity.transport
      (fun d => (c' : Config Val Part) × (entryConfig d inCase inVals s ≡ some c') ×
        Run sem asBool d c' e)
      (Identity.ofEq (unfoldChecked_of_false hc).symm) ⟨c, start, run⟩
  | true =>
    Identity.transport
      (fun d => (c' : Config Val Part) × (entryConfig d inCase inVals s ≡ some c') ×
        Run sem asBool d c' e)
      (Identity.ofEq (unfoldChecked_of_true hc).symm)
      ((homAt_of_check (and_true_right (and_true_left hc))).lift
        (closedAt_of_check (and_true_right hc)) start run)

/-- A run of a diagram from an outer input case is a run of the diagram with the first round of
the loop `inLoop` outside the loop, from the same input case and with the same end. -/
def unpeelRun (inLoop : Nat → Bool) (w : WiringDiagram S) {inCase : Nat}
    {inVals : List (Tagged Val)} {s : State Part} {c : Config Val Part} {e : End Val Part}
    (start : entryConfig w inCase inVals s ≡ some c) (run : Run sem asBool w c e) :
    (c' : Config Val Part) × (entryConfig (unpeel inLoop w) inCase inVals s ≡ some c') ×
      Run sem asBool (unpeel inLoop w) c' e :=
  unfoldCheckedRun true inLoop w start run

/-- A run of a diagram from an outer input case is a run of the diagram with two rounds of the
loop `inLoop` for each back edge, from the same input case and with the same end. -/
def unroll2Run (inLoop : Nat → Bool) (w : WiringDiagram S) {inCase : Nat}
    {inVals : List (Tagged Val)} {s : State Part} {c : Config Val Part} {e : End Val Part}
    (start : entryConfig w inCase inVals s ≡ some c) (run : Run sem asBool w c e) :
    (c' : Config Val Part) × (entryConfig (unroll2 inLoop w) inCase inVals s ≡ some c') ×
      Run sem asBool (unroll2 inLoop w) c' e :=
  unfoldCheckedRun false inLoop w start run

end Passes

end WiringDiagram

end Sonatina
