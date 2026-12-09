import Sonatina.Bytecode
import Sonatina.EvmTarget

/-!
# Fallthrough in a listing of EVM code

A jump to the label that the next code point binds has the effect of no instruction: control
comes to the binder with the same stack. `fallthrough l` is the listing `l` without each such
jump, and without the binder after it when no other point of the listing has a reference to
its label. The machine code has no `PUSH2` and no `JUMP` for the jump, and no `JUMPDEST` for
the binder.

`Elides l l'` is the relation of a listing `l` to a listing `l'` with fewer points: `l'` is
`l` without some jumps to the label of the next binder and without some binders. The relation
holds between a listing and its part in a larger listing (`Elides.append`), `l'` is not larger
than `l` (`Elides.size_le`) and is smaller when a point is absent (`Elides.size_lt`), and `l'`
binds labels of `l` only, in the same order (`Elides.binders_sublist`).

`fallthrough l` is in this relation to `l` (`elides_fallthrough`). It keeps the binder of each
label that it has a reference to, so a listing that binds each label of its references gives a
listing that binds each label of its references (`fallthrough_closed`). The stack shape after
it is the stack shape after `l` (`listingPost_fallthrough`), so it has each type of `l`
(`wellShaped_fallthrough`).
-/

set_option autoImplicit false

namespace Sonatina

variable {L : Type}

/-- `Elides l l'`: the listing `l'` is the listing `l` without some jumps to the label that
the next point binds and without some binders. -/
inductive Elides : List (Point evmTarget L) → List (Point evmTarget L) → Prop where
  | nil : Elides [] []
  | keep (p : Point evmTarget L) {l l' : List (Point evmTarget L)} :
      Elides l l' → Elides (p :: l) (p :: l')
  | dropGoto (ℓ : L) {l l' : List (Point evmTarget L)} :
      Elides (.label ℓ :: l) l' → Elides (.jump .goto ℓ :: .label ℓ :: l) l'
  | dropLabel (ℓ : L) {l l' : List (Point evmTarget L)} :
      Elides l l' → Elides (.label ℓ :: l) l'

/-- The first point of the listing is the binder of the label. -/
def bindsFirst [DecidableEq L] (ℓ : L) : List (Point evmTarget L) → Bool
  | [] => false
  | .plain _ :: _ => false
  | .jump _ _ :: _ => false
  | .ret _ _ :: _ => false
  | .label ℓ' :: _ =>
      match decEq ℓ' ℓ with
      | isTrue _ => true
      | isFalse _ => false

/-- The listing without each jump to the label that the next point binds, and without the
binder after such a jump when `keep` is `false` at its label. `fell` says that the point before
the listing is such a jump. -/
def elideWith [DecidableEq L] (keep : L → Bool) :
    Bool → List (Point evmTarget L) → List (Point evmTarget L)
  | _, [] => []
  | _, .plain o :: rest => .plain o :: elideWith keep false rest
  | _, .jump .goto ℓ :: rest =>
      match bindsFirst ℓ rest with
      | true => elideWith keep true rest
      | false => .jump .goto ℓ :: elideWith keep false rest
  | _, .jump .iftrue ℓ :: rest => .jump .iftrue ℓ :: elideWith keep false rest
  | _, .jump .pushLabel ℓ :: rest => .jump .pushLabel ℓ :: elideWith keep false rest
  | _, .ret o ℓs :: rest => .ret o ℓs :: elideWith keep false rest
  | false, .label ℓ :: rest => .label ℓ :: elideWith keep false rest
  | true, .label ℓ :: rest =>
      match keep ℓ with
      | true => .label ℓ :: elideWith keep false rest
      | false => elideWith keep false rest

/-- The listing without each jump to the label that the next point binds, and without the
binder after such a jump when the listing has no other reference to its label. -/
def fallthrough [DecidableEq L] (l : List (Point evmTarget L)) : List (Point evmTarget L) :=
  elideWith (fun ℓ => (references (elideWith (fun _ => true) false l)).contains ℓ) false l

/-! ### The relation -/

namespace Elides

/-- A listing is in the relation to itself. -/
theorem refl : ∀ l : List (Point evmTarget L), Elides l l
  | [] => .nil
  | p :: l => .keep p (refl l)

/-- The relation with the same points before the two listings. -/
theorem append_left : ∀ (pre : List (Point evmTarget L)) {l l' : List (Point evmTarget L)},
    Elides l l' → Elides (pre ++ l) (pre ++ l')
  | [], _, _, h => h
  | p :: pre, _, _, h => .keep p (append_left pre h)

/-- The relation with the same points after the two listings. -/
theorem append_right {l l' : List (Point evmTarget L)} (h : Elides l l')
    (post : List (Point evmTarget L)) : Elides (l ++ post) (l' ++ post) := by
  induction h with
  | nil => exact refl post
  | keep p _ ih => exact .keep p ih
  | dropGoto ℓ _ ih => exact .dropGoto ℓ ih
  | dropLabel ℓ _ ih => exact .dropLabel ℓ ih

/-- The relation of a part of a listing is the relation of the listing. -/
theorem append (pre : List (Point evmTarget L)) {l l' : List (Point evmTarget L)}
    (h : Elides l l') (post : List (Point evmTarget L)) :
    Elides (pre ++ l ++ post) (pre ++ l' ++ post) :=
  (append_left pre h).append_right post

/-- The second listing is the first listing, or it has a smaller size. -/
theorem size_lt_or_eq {l l' : List (Point evmTarget L)} (h : Elides l l') :
    listingSize l' < listingSize l ∨ l' = l := by
  induction h with
  | nil => exact .inr rfl
  | keep p _ ih =>
      rcases ih with ih | ih
      · exact .inl (Nat.add_lt_add_left ih _)
      · exact .inr (congrArg (p :: ·) ih)
  | @dropGoto ℓ l l' _ ih =>
      refine .inl ?_
      have h4 : listingSize (Point.jump EvmJump.goto ℓ :: Point.label ℓ :: l)
          = 4 + listingSize (Point.label ℓ :: l) := rfl
      rcases ih with ih | ih
      · omega
      · rw [ih]; omega
  | @dropLabel ℓ l l' _ ih =>
      refine .inl ?_
      have h1 : listingSize (Point.label ℓ :: l) = 1 + listingSize l := rfl
      rcases ih with ih | ih
      · omega
      · rw [ih]; omega

/-- The second listing is not larger than the first. -/
theorem size_le {l l' : List (Point evmTarget L)} (h : Elides l l') :
    listingSize l' ≤ listingSize l := by
  rcases h.size_lt_or_eq with h | h
  · exact Nat.le_of_lt h
  · rw [h]; exact Nat.le_refl _

/-- A second listing with a point less is smaller than the first. -/
theorem size_lt {l l' : List (Point evmTarget L)} (h : Elides l l') (hne : l' ≠ l) :
    listingSize l' < listingSize l := by
  rcases h.size_lt_or_eq with h | h
  · exact h
  · exact absurd h hne

/-- The second listing binds labels of the first, in the same order. -/
theorem binders_sublist {l l' : List (Point evmTarget L)} (h : Elides l l') :
    (binders l').Sublist (binders l) := by
  induction h with
  | nil => exact .slnil
  | keep p _ ih =>
      cases p with
      | plain o => exact ih
      | jump j ℓ => exact ih
      | ret o ℓs => exact ih
      | label ℓ => exact ih.cons₂ ℓ
  | dropGoto ℓ _ ih => exact ih
  | dropLabel ℓ _ ih => exact ih.cons ℓ

/-- The second listing binds no label two times when the first binds no label two times. -/
theorem binders_nodup {l l' : List (Point evmTarget L)} (h : Elides l l')
    (hn : (binders l).Nodup) : (binders l').Nodup :=
  h.binders_sublist.nodup hn

/-- A label that the second listing binds is a label that the first binds. -/
theorem mem_binders {l l' : List (Point evmTarget L)} (h : Elides l l') {ℓ : L}
    (hℓ : ℓ ∈ binders l') : ℓ ∈ binders l :=
  h.binders_sublist.subset hℓ

/-- A reference of the second listing is a reference of the first. -/
theorem mem_references {l l' : List (Point evmTarget L)} (h : Elides l l') {ℓ : L}
    (hℓ : ℓ ∈ references l') : ℓ ∈ references l := by
  induction h with
  | nil => exact hℓ
  | keep p _ ih =>
      cases p with
      | plain o => exact ih hℓ
      | label ℓ' => exact ih hℓ
      | jump j ℓ' =>
          rcases List.mem_cons.mp hℓ with h | h
          · exact h ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)
      | ret o ℓs =>
          rcases List.mem_append.mp hℓ with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (ih h)
  | dropGoto ℓ' _ ih => exact List.mem_cons_of_mem _ (ih hℓ)
  | dropLabel ℓ' _ ih => exact ih hℓ

end Elides

/-! ### The listing with fallthrough -/

section Fallthrough

variable [DecidableEq L]

/-- A listing with the binder of a label as its first point. -/
theorem bindsFirst_eq_true {ℓ : L} : ∀ {l : List (Point evmTarget L)},
    bindsFirst ℓ l = true → ∃ rest, l = .label ℓ :: rest
  | [], h => by cases h
  | .plain _ :: _, h => by cases h
  | .jump _ _ :: _, h => by cases h
  | .ret _ _ :: _, h => by cases h
  | .label ℓ' :: rest, h => by
      have h' : (match decEq ℓ' ℓ with
          | isTrue _ => true
          | isFalse _ => false) = true := h
      cases hd : decEq ℓ' ℓ with
      | isTrue heq => exact ⟨rest, by rw [heq]⟩
      | isFalse hne =>
          rw [hd] at h'
          cases h'

/-- The listing of `elideWith` is in the relation to its listing. -/
theorem elides_elideWith (keep : L → Bool) : ∀ (l : List (Point evmTarget L)) (fell : Bool),
    Elides l (elideWith keep fell l)
  | [], _ => by
      unfold elideWith
      exact .nil
  | .plain o :: rest, _ => by
      unfold elideWith
      exact .keep _ (elides_elideWith keep rest false)
  | .jump .goto ℓ :: rest, _ => by
      unfold elideWith
      split
      · rename_i hb
        obtain ⟨rest', rfl⟩ := bindsFirst_eq_true hb
        exact .dropGoto ℓ (elides_elideWith keep (.label ℓ :: rest') true)
      · exact .keep _ (elides_elideWith keep rest false)
  | .jump .iftrue ℓ :: rest, _ => by
      unfold elideWith
      exact .keep _ (elides_elideWith keep rest false)
  | .jump .pushLabel ℓ :: rest, _ => by
      unfold elideWith
      exact .keep _ (elides_elideWith keep rest false)
  | .ret o ℓs :: rest, _ => by
      unfold elideWith
      exact .keep _ (elides_elideWith keep rest false)
  | .label ℓ :: rest, false => by
      unfold elideWith
      exact .keep _ (elides_elideWith keep rest false)
  | .label ℓ :: rest, true => by
      unfold elideWith
      split
      · exact .keep _ (elides_elideWith keep rest false)
      · exact .dropLabel ℓ (elides_elideWith keep rest false)

/-- The listing with fallthrough is in the relation to its listing. -/
theorem elides_fallthrough (l : List (Point evmTarget L)) : Elides l (fallthrough l) :=
  elides_elideWith _ l false

/-- The references of the listing of `elideWith` do not depend on the binders that it
keeps. -/
theorem references_elideWith (keep keep' : L → Bool) :
    ∀ (l : List (Point evmTarget L)) (fell : Bool),
      references (elideWith keep fell l) = references (elideWith keep' fell l)
  | [], _ => by
      unfold elideWith
      rfl
  | .plain o :: rest, _ => by
      unfold elideWith
      exact references_elideWith keep keep' rest false
  | .jump .goto ℓ :: rest, _ => by
      unfold elideWith
      split
      · exact references_elideWith keep keep' rest true
      · exact congrArg (ℓ :: ·) (references_elideWith keep keep' rest false)
  | .jump .iftrue ℓ :: rest, _ => by
      unfold elideWith
      exact congrArg (ℓ :: ·) (references_elideWith keep keep' rest false)
  | .jump .pushLabel ℓ :: rest, _ => by
      unfold elideWith
      exact congrArg (ℓ :: ·) (references_elideWith keep keep' rest false)
  | .ret o ℓs :: rest, _ => by
      unfold elideWith
      exact congrArg (ℓs ++ ·) (references_elideWith keep keep' rest false)
  | .label ℓ :: rest, false => by
      unfold elideWith
      exact references_elideWith keep keep' rest false
  | .label ℓ :: rest, true => by
      unfold elideWith
      have ih := references_elideWith keep keep' rest false
      split <;> split <;> exact ih

/-- The listing of `elideWith` binds each label of its listing that `keep` keeps. -/
theorem mem_binders_elideWith {keep : L → Bool} {ℓ : L} (hk : keep ℓ = true) :
    ∀ (l : List (Point evmTarget L)) (fell : Bool), ℓ ∈ binders l →
      ℓ ∈ binders (elideWith keep fell l)
  | [], _, h => by cases h
  | .plain o :: rest, _, h => by
      unfold elideWith
      exact mem_binders_elideWith hk rest false h
  | .jump .goto ℓ' :: rest, _, h => by
      unfold elideWith
      split
      · exact mem_binders_elideWith hk rest true h
      · exact mem_binders_elideWith hk rest false h
  | .jump .iftrue ℓ' :: rest, _, h => by
      unfold elideWith
      exact mem_binders_elideWith hk rest false h
  | .jump .pushLabel ℓ' :: rest, _, h => by
      unfold elideWith
      exact mem_binders_elideWith hk rest false h
  | .ret o ℓs :: rest, _, h => by
      unfold elideWith
      exact mem_binders_elideWith hk rest false h
  | .label ℓ' :: rest, false, h => by
      unfold elideWith
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_binders_elideWith hk rest false h)
  | .label ℓ' :: rest, true, h => by
      unfold elideWith
      rcases List.mem_cons.mp h with h | h
      · subst h
        rw [hk]
        exact List.mem_cons_self
      · split
        · exact List.mem_cons_of_mem _ (mem_binders_elideWith hk rest false h)
        · exact mem_binders_elideWith hk rest false h

/-- The listing with fallthrough of a listing that binds each label of its references binds
each label of its references. -/
theorem fallthrough_closed {l : List (Point evmTarget L)}
    (h : ∀ ℓ ∈ references l, ℓ ∈ binders l) :
    ∀ ℓ ∈ references (fallthrough l), ℓ ∈ binders (fallthrough l) := by
  intro ℓ hℓ
  have hrefs : ℓ ∈ references (elideWith (fun _ => true) false l) := by
    rw [← references_elideWith _ (fun _ => true) l false]
    exact hℓ
  have hk : (references (elideWith (fun _ => true) false l)).contains ℓ = true :=
    List.contains_iff_mem.mpr hrefs
  exact mem_binders_elideWith (keep := fun ℓ =>
    (references (elideWith (fun _ => true) false l)).contains ℓ) hk l false
    (h ℓ ((elides_fallthrough l).mem_references hℓ))

end Fallthrough

/-! ### The stack shapes of the listing with fallthrough -/

section Shapes

variable [DecidableEq L] {stackOf : L → List Entry}

omit [DecidableEq L] in
/-- The shape after a listing with one more point at its start, from the shape after the
rest. -/
theorem listingPost_keep {p : Point evmTarget L} {ps ps' : List (Point evmTarget L)}
    {x y : Option (List Entry)} (h : listingPost stackOf (p :: ps) x = some y)
    (ih : ∀ x₁, listingPost stackOf ps x₁ = some y → listingPost stackOf ps' x₁ = some y) :
    listingPost stackOf (p :: ps') x = some y := by
  unfold listingPost at h ⊢
  cases hp : p.post stackOf x with
  | none =>
      rw [hp] at h
      cases h
  | some x₁ =>
      rw [hp] at h
      exact ih x₁ h

/-- The shape after the listing of `elideWith` is the shape after its listing. After a jump to
the label that the next point binds, the shape before the binder is the shape of the label. -/
theorem listingPost_elideWith (keep : L → Bool) :
    ∀ (l : List (Point evmTarget L)) (fell : Bool) (x x' y : Option (List Entry)),
      (fell = false → x' = x) →
      (fell = true → x = none ∧ ∃ ℓ rest, l = .label ℓ :: rest ∧ x' = some (stackOf ℓ)) →
      listingPost stackOf l x = some y →
      listingPost stackOf (elideWith keep fell l) x' = some y
  | [], fell, x, x', y, hF, hT, h => by
      cases fell with
      | false =>
          rw [hF rfl]
          unfold elideWith
          exact h
      | true =>
          obtain ⟨_, _, _, hl, _⟩ := hT rfl
          cases hl
  | .plain o :: rest, fell, x, x', y, hF, hT, h => by
      have hx : x' = x := by
        cases fell with
        | false => exact hF rfl
        | true =>
            obtain ⟨_, _, _, hl, _⟩ := hT rfl
            cases hl
      rw [hx]
      unfold elideWith
      exact listingPost_keep h fun x₁ h₁ =>
        listingPost_elideWith keep rest false x₁ x₁ y (fun _ => rfl) (fun hc => nomatch hc) h₁
  | .jump .goto ℓ :: rest, fell, x, x', y, hF, hT, h => by
      have hx : x' = x := by
        cases fell with
        | false => exact hF rfl
        | true =>
            obtain ⟨_, _, _, hl, _⟩ := hT rfl
            cases hl
      rw [hx]
      unfold elideWith
      split
      · rename_i hb
        obtain ⟨rest', rfl⟩ := bindsFirst_eq_true hb
        cases x with
        | none => cases h
        | some ψ =>
            have hpost : (Point.jump EvmJump.goto ℓ : Point evmTarget L).post stackOf (some ψ) =
                (if ψ = stackOf ℓ then some none else none) := rfl
            rw [listingPost, hpost] at h
            by_cases hψ : ψ = stackOf ℓ
            · rw [if_pos hψ] at h
              exact listingPost_elideWith keep (Point.label ℓ :: rest') true none (some ψ) y
                (fun hc => nomatch hc) (fun _ => ⟨rfl, ℓ, rest', rfl, by rw [hψ]⟩) h
            · rw [if_neg hψ] at h
              cases h
      · exact listingPost_keep h fun x₁ h₁ =>
          listingPost_elideWith keep rest false x₁ x₁ y (fun _ => rfl) (fun hc => nomatch hc) h₁
  | .jump .iftrue ℓ :: rest, fell, x, x', y, hF, hT, h => by
      have hx : x' = x := by
        cases fell with
        | false => exact hF rfl
        | true =>
            obtain ⟨_, _, _, hl, _⟩ := hT rfl
            cases hl
      rw [hx]
      unfold elideWith
      exact listingPost_keep h fun x₁ h₁ =>
        listingPost_elideWith keep rest false x₁ x₁ y (fun _ => rfl) (fun hc => nomatch hc) h₁
  | .jump .pushLabel ℓ :: rest, fell, x, x', y, hF, hT, h => by
      have hx : x' = x := by
        cases fell with
        | false => exact hF rfl
        | true =>
            obtain ⟨_, _, _, hl, _⟩ := hT rfl
            cases hl
      rw [hx]
      unfold elideWith
      exact listingPost_keep h fun x₁ h₁ =>
        listingPost_elideWith keep rest false x₁ x₁ y (fun _ => rfl) (fun hc => nomatch hc) h₁
  | .ret o ℓs :: rest, fell, x, x', y, hF, hT, h => by
      have hx : x' = x := by
        cases fell with
        | false => exact hF rfl
        | true =>
            obtain ⟨_, _, _, hl, _⟩ := hT rfl
            cases hl
      rw [hx]
      unfold elideWith
      exact listingPost_keep h fun x₁ h₁ =>
        listingPost_elideWith keep rest false x₁ x₁ y (fun _ => rfl) (fun hc => nomatch hc) h₁
  | .label ℓ :: rest, false, x, x', y, hF, _, h => by
      rw [hF rfl]
      unfold elideWith
      exact listingPost_keep h fun x₁ h₁ =>
        listingPost_elideWith keep rest false x₁ x₁ y (fun _ => rfl) (fun hc => nomatch hc) h₁
  | .label ℓ :: rest, true, x, x', y, _, hT, h => by
      obtain ⟨hxn, ℓ', rest', hl, hx'⟩ := hT rfl
      cases hl
      subst hxn
      subst hx'
      have h' : listingPost stackOf rest (some (stackOf ℓ)) = some y := h
      have ih := listingPost_elideWith keep rest false (some (stackOf ℓ)) (some (stackOf ℓ)) y
        (fun _ => rfl) (fun hc => nomatch hc) h'
      unfold elideWith
      split
      · rw [listingPost, Point.post_label]
        exact ih
      · exact ih

/-- The shape after the listing with fallthrough is the shape after its listing. -/
theorem listingPost_fallthrough {l : List (Point evmTarget L)} {x y : Option (List Entry)}
    (h : listingPost stackOf l x = some y) : listingPost stackOf (fallthrough l) x = some y :=
  listingPost_elideWith _ l false x x y (fun _ => rfl) (fun hc => nomatch hc) h

/-- The listing with fallthrough has each type of its listing. -/
theorem wellShaped_fallthrough {ψ₁ ψ₂ : List Entry} {l : List (Point evmTarget L)}
    (h : wellShaped stackOf ψ₁ ψ₂ l = true) : wellShaped stackOf ψ₁ ψ₂ (fallthrough l) = true := by
  unfold wellShaped at h ⊢
  cases hp : listingPost stackOf l (some ψ₁) with
  | none =>
      rw [hp] at h
      cases h
  | some y =>
      rw [listingPost_fallthrough hp]
      rw [hp] at h
      exact h

end Shapes

end Sonatina
