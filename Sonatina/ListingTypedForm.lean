import Sonatina.Bytecode

/-!
# The typed form of a listing with a type

`Bytecode.ofListing` gives the typed form of each listing with a type that binds no label two
times and whose return points have no reference two times
(`Bytecode.ofListing_of_wellShaped`). Each import of the interface of the typed form is a
reference of the listing that the listing does not bind, so the interface has no import when
the listing binds each label of its references (`Bytecode.ofListing_closed_of_wellShaped`).

* `Sep.find?_cons_isSome` is one step of the search of `Sep.find?`: the flags of the head are
  its membership in the two parts, and the search continues with the parts without the first
  occurrence of the head.
* `Sep.find?_filter_isSome`, `Sep.find?_cover_filter_isSome`, `Sep.find?_append_isSome`, and
  `Sep.find?_union_isSome` are the four separations of `Comp.link`, and `Comp.link_eq_some`
  gives the composition at the interface of `Intf.link`.
* `Bytecode.ofListingFrom_of_post` is the typed form after code points with given references,
  with the properties of its interface.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §3.2 for the composition of interfaces.
-/

set_option autoImplicit false

namespace Sonatina

/-! ### Lists -/

/-- A list with no element is the empty list. -/
theorem eq_nil_of_forall_not_mem {α : Type} {xs : List α} (h : ∀ x, x ∉ xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact absurd (List.mem_cons_self ..) (h x)

section Find

variable {α : Type} [DecidableEq α]

/-- An element that is not in a list is not found in it. -/
theorem contains_eq_false_of_not_mem {x : α} {xs : List α} (h : x ∉ xs) :
    xs.contains x = false := by
  cases hc : xs.contains x with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) h

/-- An element that is not found in a list is not in it. -/
theorem not_mem_of_not_contains {x : α} {xs : List α} (h : (!xs.contains x) = true) :
    x ∉ xs := by
  intro m
  rw [List.contains_iff_mem.mpr m] at h
  cases h

/-- An element of a list is in the list without the first occurrence of another element. -/
theorem mem_erase_of_ne_of_mem {x y : α} (h : x ≠ y) : ∀ {xs : List α}, x ∈ xs →
    x ∈ xs.erase y
  | [], hm => by cases hm
  | z :: xs, hm => by
    cases hzy : (z == y) with
    | true =>
      have e : z = y := eq_of_beq hzy
      subst e
      rw [List.erase_cons_head]
      rcases List.mem_cons.mp hm with h' | h'
      · exact absurd h' h
      · exact h'
    | false =>
      rw [List.erase_cons_tail (by rw [hzy]; decide)]
      rcases List.mem_cons.mp hm with h' | h'
      · exact h' ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_erase_of_ne_of_mem h h')

/-- A list with no element two times, without the first occurrence of an element, is the list
of its other elements. -/
theorem erase_eq_filter_of_nodup (a : α) : ∀ {xs : List α}, xs.Nodup →
    xs.erase a = xs.filter fun x => !(x == a)
  | [], _ => rfl
  | z :: xs, hn => by
    obtain ⟨hz, hn'⟩ := List.nodup_cons.mp hn
    cases hza : (z == a) with
    | true =>
      have e : z = a := eq_of_beq hza
      subst e
      have hf : (xs.filter fun x => !(x == z)) = xs := by
        refine List.filter_eq_self.mpr (fun x hx => ?_)
        cases hxz : (x == z) with
        | false => rfl
        | true => exact absurd (eq_of_beq hxz ▸ hx) hz
      rw [List.erase_cons_head, List.filter_cons, if_neg (by rw [hza]; decide), hf]
    | false =>
      rw [List.erase_cons_tail (by rw [hza]; decide), List.filter_cons,
        if_pos (by rw [hza]; rfl), erase_eq_filter_of_nodup a hn']

/-- An element is not in a list with no element two times without its first occurrence. -/
theorem not_mem_erase_self_of_nodup {a : α} {xs : List α} (hn : xs.Nodup) : a ∉ xs.erase a := by
  rw [erase_eq_filter_of_nodup a hn]
  intro hm
  have h := (List.mem_filter.mp hm).2
  rw [beq_self_eq_true] at h
  cases h

/-- The head of a list is found in a filter of the list when the filter selects it. -/
theorem filter_cons_contains_self (p : α → Bool) (z : α) (zs : List α) :
    ((z :: zs).filter p).contains z = p z := by
  cases h : p z with
  | true => rw [List.filter_cons, if_pos h, List.contains_cons, beq_self_eq_true, Bool.true_or]
  | false =>
    rw [List.filter_cons, if_neg (by rw [h]; decide)]
    refine contains_eq_false_of_not_mem (fun m => ?_)
    have hp := (List.mem_filter.mp m).2
    rw [h] at hp
    cases hp

/-- A filter of a list, without the first occurrence of the head of the list, is the filter of
the tail. -/
theorem filter_cons_erase_self (p : α → Bool) (z : α) (zs : List α) :
    ((z :: zs).filter p).erase z = zs.filter p := by
  cases h : p z with
  | true => rw [List.filter_cons, if_pos h, List.erase_cons_head]
  | false =>
    rw [List.filter_cons, if_neg (by rw [h]; decide)]
    refine List.erase_of_not_mem (fun m => ?_)
    have hp := (List.mem_filter.mp m).2
    rw [h] at hp
    cases hp

/-! ### The search for a separation -/

/-- The search for an element that is not in a list has no result. -/
theorem Ins.find?_of_not_mem {x : α} : ∀ {ys : List α}, x ∉ ys → Ins.find? x ys = none
  | [], _ => rfl
  | y :: ys, h => by
    have hne : y ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    have hx : x ∉ ys := fun m => h (List.mem_cons_of_mem _ m)
    unfold Ins.find?
    cases decEq y x with
    | isTrue e => exact absurd e hne
    | isFalse _ =>
      dsimp only
      rw [Ins.find?_of_not_mem hx]

/-- The search for an element of a list gives an insertion into the list without the first
occurrence of the element. -/
theorem Ins.find?_of_mem {x : α} : ∀ {ys : List α}, x ∈ ys →
    ∃ i : Ins x (ys.erase x) ys, Ins.find? x ys = some ⟨ys.erase x, i⟩
  | [], h => by cases h
  | y :: ys, h => by
    unfold Ins.find?
    cases decEq y x with
    | isTrue e =>
      subst e
      dsimp only
      rw [List.erase_cons_head]
      exact ⟨.here, rfl⟩
    | isFalse e =>
      dsimp only
      have hx : x ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨i, hi⟩ := Ins.find?_of_mem hx
      rw [hi]
      have he : (y :: ys).erase x = y :: ys.erase x :=
        List.erase_cons_tail (fun c => e (eq_of_beq c))
      rw [he]
      exact ⟨.there i, rfl⟩

/-- The first occurrence of an element has the flag of its membership, and the remaining list
is the list without the first occurrence. -/
theorem InsIf.first_eq (x : α) (ys : List α) :
    ∃ i : InsIf x (ys.contains x) (ys.erase x) ys,
      InsIf.first x ys = ⟨ys.contains x, ys.erase x, i⟩ := by
  by_cases h : x ∈ ys
  · obtain ⟨i, hi⟩ := Ins.find?_of_mem h
    have hc : ys.contains x = true := List.contains_iff_mem.mpr h
    rw [hc]
    refine ⟨.ins i, ?_⟩
    unfold InsIf.first
    rw [hi]
  · have he : ys.erase x = ys := List.erase_of_not_mem h
    rw [contains_eq_false_of_not_mem h, he]
    refine ⟨.skip, ?_⟩
    unfold InsIf.first
    rw [Ins.find?_of_not_mem h]

/-- The search for a separation of a list with a head succeeds when the flags of the head
satisfy the condition and the search succeeds for the tail and the parts without the head. -/
theorem Sep.find?_cons_isSome (ok : Bool → Bool → Bool) (xs ys zs : List α) (z : α) :
    (Sep.find? ok xs ys (z :: zs)).isSome =
      (ok (xs.contains z) (ys.contains z) &&
        (Sep.find? ok (xs.erase z) (ys.erase z) zs).isSome) := by
  obtain ⟨il, hl⟩ := InsIf.first_eq z xs
  obtain ⟨ir, hr⟩ := InsIf.first_eq z ys
  rw [Sep.find?.eq_4, hl, hr]
  dsimp only
  cases decEq (ok (xs.contains z) (ys.contains z)) true with
  | isTrue h =>
    dsimp only
    rw [Option.isSome_map, h, Bool.true_and]
  | isFalse h =>
    dsimp only
    rw [Bool.eq_false_iff.mpr h, Bool.false_and]
    rfl

/-- The search finds the separation of a list into two of its filters when the two flags of
each element satisfy the condition. -/
theorem Sep.find?_filter_isSome {ok : Bool → Bool → Bool} (p q : α → Bool) :
    ∀ (zs : List α), (∀ z ∈ zs, ok (p z) (q z) = true) →
      (Sep.find? ok (zs.filter p) (zs.filter q) zs).isSome = true
  | [], _ => rfl
  | z :: zs, h => by
    rw [Sep.find?_cons_isSome, filter_cons_contains_self, filter_cons_contains_self,
      filter_cons_erase_self, filter_cons_erase_self, h z (List.mem_cons_self ..), Bool.true_and]
    exact Sep.find?_filter_isSome p q zs (fun z' hz' => h z' (List.mem_cons_of_mem _ hz'))

/-- The search finds the separation with overlap of a list with no element two times into a
filter of the list and a list of its elements with no element two times, when the filter
selects each element that is not in the second part. -/
theorem Sep.find?_cover_filter_isSome (k : α → Bool) :
    ∀ (E ys : List α), E.Nodup → ys.Nodup → (∀ y ∈ ys, y ∈ E) →
      (∀ e ∈ E, k e = true ∨ e ∈ ys) → (Sep.find? inSome (E.filter k) ys E).isSome = true
  | [], ys, _, _, hsub, _ => by
    have hys : ys = [] := eq_nil_of_forall_not_mem (fun y hy => by cases hsub y hy)
    subst hys
    rfl
  | e :: E, ys, hE, hys, hsub, hcov => by
    obtain ⟨heE, hE'⟩ := List.nodup_cons.mp hE
    have hok : inSome (k e) (ys.contains e) = true := by
      rcases hcov e (List.mem_cons_self ..) with hk | hm
      · rw [hk]
        rfl
      · rw [List.contains_iff_mem.mpr hm]
        cases k e <;> rfl
    rw [Sep.find?_cons_isSome, filter_cons_contains_self, filter_cons_erase_self, hok,
      Bool.true_and]
    refine Sep.find?_cover_filter_isSome k E (ys.erase e) hE' (hys.erase e) ?_ ?_
    · intro y hy
      rcases List.mem_cons.mp (hsub y (List.mem_of_mem_erase hy)) with h | h
      · exact absurd (h ▸ hy) (not_mem_erase_self_of_nodup hys)
      · exact h
    · intro e' he'
      have hne : e' ≠ e := fun c => heE (c ▸ he')
      rcases hcov e' (List.mem_cons_of_mem _ he') with hk | hm
      · exact .inl hk
      · exact .inr (mem_erase_of_ne_of_mem hne hm)

/-- The search finds the separation of a list into the empty list and the list, when the
condition holds for an element of the second part only. -/
theorem Sep.find?_nil_left_isSome {ok : Bool → Bool → Bool} (h : ok false true = true) :
    ∀ (ys : List α), (Sep.find? ok [] ys ys).isSome = true
  | [] => rfl
  | y :: ys => by
    rw [Sep.find?_cons_isSome, List.erase_cons_head, List.erase_nil, List.contains_nil,
      List.contains_cons, beq_self_eq_true, Bool.true_or, h, Bool.true_and]
    exact Sep.find?_nil_left_isSome h ys

/-- The search finds the disjoint separation of two lists in sequence into the two lists, when
the lists have no common element. -/
theorem Sep.find?_append_isSome : ∀ (xs ys : List α), (∀ x ∈ xs, x ∉ ys) →
    (Sep.find? inOne xs ys (xs ++ ys)).isSome = true
  | [], ys, _ => Sep.find?_nil_left_isSome rfl ys
  | x :: xs, ys, h => by
    have hx : x ∉ ys := h x (List.mem_cons_self ..)
    rw [List.cons_append, Sep.find?_cons_isSome, List.erase_cons_head, List.erase_of_not_mem hx,
      List.contains_cons, beq_self_eq_true, Bool.true_or, contains_eq_false_of_not_mem hx]
    exact Sep.find?_append_isSome xs ys (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))

/-- The search finds the separation with overlap into two lists of the first list in sequence
with the elements of the second list that are not in the first, when the second list has no
element two times. -/
theorem Sep.find?_union_isSome : ∀ (A B : List α), B.Nodup →
    (Sep.find? inSome A B (A ++ B.filter fun x => !A.contains x)).isSome = true
  | [], B, _ => by
    have hf : (B.filter fun x => !([] : List α).contains x) = B :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [List.nil_append, hf]
    exact Sep.find?_nil_left_isSome rfl B
  | a :: A, B, hB => by
    have hf : (B.filter fun x => !(a :: A).contains x) =
        (B.erase a).filter fun x => !A.contains x := by
      rw [erase_eq_filter_of_nodup a hB, List.filter_filter]
      refine List.filter_congr (fun x _ => ?_)
      rw [List.contains_cons]
      cases (x == a) <;> cases A.contains x <;> rfl
    rw [List.cons_append, Sep.find?_cons_isSome, List.erase_cons_head, List.contains_cons,
      beq_self_eq_true, Bool.true_or, hf]
    exact Sep.find?_union_isSome A (B.erase a) (hB.erase a)

/-! ### The composition of two interfaces by `Comp.link` -/

/-- The binding of the imports with the name of an export has a witness when no export and no
import is in its list two times. -/
theorem Binds.link_eq_some (keep : α → Bool) (E I : List α) (hE : E.Nodup) (hI : I.Nodup) :
    ∃ b, Binds.link keep E I = some b := by
  have h₁ : (Sep.find? inOne (Binds.free E I) (Binds.bound E I) I).isSome = true :=
    Sep.find?_filter_isSome (fun x => !E.contains x) (fun x => E.contains x) I
      (fun z _ => by
        show inOne (!E.contains z) (E.contains z) = true
        cases E.contains z <;> rfl)
  have h₂ : (Sep.find? inSome (Binds.kept keep E I) (Binds.bound E I) E).isSome = true := by
    refine Sep.find?_cover_filter_isSome (fun x => keep x || !I.contains x) E (Binds.bound E I)
      hE (List.Nodup.sublist List.filter_sublist hI) ?_ ?_
    · intro y hy
      exact List.contains_iff_mem.mp (List.mem_filter.mp hy).2
    · intro e he
      show (keep e || !I.contains e) = true ∨ e ∈ Binds.bound E I
      cases hc : I.contains e with
      | false => exact .inl (Bool.or_true _)
      | true =>
        exact .inr (List.mem_filter.mpr
          ⟨List.contains_iff_mem.mp hc, List.contains_iff_mem.mpr he⟩)
  obtain ⟨imp, hi⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨exp, he⟩ := Option.isSome_iff_exists.mp h₂
  refine ⟨{ imp := imp, exp := exp }, ?_⟩
  unfold Binds.link
  rw [hi, he]
  rfl

/-- The composition of two interfaces by `Comp.link` has a witness at the interface of
`Intf.link`, when no export and no import is in a part two times and no export is in the two
parts. -/
theorem Comp.link_eq_some (keep : α → Bool) (K₁ K₂ : Intf α) (h₁e : K₁.exp.Nodup)
    (h₁i : K₁.imp.Nodup) (h₂e : K₂.exp.Nodup) (h₂i : K₂.imp.Nodup)
    (hd : ∀ x ∈ K₁.exp, x ∉ K₂.exp) :
    ∃ σ, Comp.link keep K₁ K₂ = some σ ∧ σ.1 = Intf.link keep K₁ K₂ := by
  obtain ⟨b₁, hb₁⟩ := Binds.link_eq_some keep K₁.exp K₂.imp h₁e h₂i
  obtain ⟨b₂, hb₂⟩ := Binds.link_eq_some keep K₂.exp K₁.imp h₂e h₁i
  have he : (Sep.find? inOne (Binds.kept keep K₁.exp K₂.imp) (Binds.kept keep K₂.exp K₁.imp)
      (Intf.link keep K₁ K₂).exp).isSome = true :=
    Sep.find?_append_isSome _ _
      (fun x hx hx' => hd x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx').1)
  have hi : (Sep.find? inSome (Binds.free K₂.exp K₁.imp) (Binds.free K₁.exp K₂.imp)
      (Intf.link keep K₁ K₂).imp).isSome = true :=
    Sep.find?_union_isSome _ _ (List.Nodup.sublist List.filter_sublist h₂i)
  obtain ⟨exp, he⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨imp, hi⟩ := Option.isSome_iff_exists.mp hi
  refine ⟨⟨Intf.link keep K₁ K₂, { b₁ := b₁, b₂ := b₂, exp := exp, imp := imp }⟩, ?_, rfl⟩
  unfold Comp.link
  rw [hb₁, hb₂, he, hi]
  rfl

/-- No import is in the interface of `Intf.link` two times when no import is in a part two
times. -/
theorem Intf.link_imp_nodup (keep : α → Bool) (K₁ K₂ : Intf α) (h₁ : K₁.imp.Nodup)
    (h₂ : K₂.imp.Nodup) : (Intf.link keep K₁ K₂).imp.Nodup := by
  refine List.nodup_append.mpr ⟨List.Nodup.sublist List.filter_sublist h₁,
    List.Nodup.sublist List.filter_sublist (List.Nodup.sublist List.filter_sublist h₂), ?_⟩
  intro a ha b hb e
  subst e
  exact not_mem_of_not_contains (List.mem_filter.mp hb).2 ha

/-- No export is in the interface of `Intf.link` two times when no export is in a part two
times and no export is in the two parts. -/
theorem Intf.link_exp_nodup (keep : α → Bool) (K₁ K₂ : Intf α) (h₁ : K₁.exp.Nodup)
    (h₂ : K₂.exp.Nodup) (hd : ∀ x ∈ K₁.exp, x ∉ K₂.exp) :
    (Intf.link keep K₁ K₂).exp.Nodup := by
  refine List.nodup_append.mpr ⟨List.Nodup.sublist List.filter_sublist h₁,
    List.Nodup.sublist List.filter_sublist h₂, ?_⟩
  intro a ha b hb e
  subst e
  exact hd a (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1

/-- An export of the interface of `Intf.link` is an export of a part. -/
theorem Intf.mem_link_exp {keep : α → Bool} {K₁ K₂ : Intf α} {x : α}
    (h : x ∈ (Intf.link keep K₁ K₂).exp) : x ∈ K₁.exp ∨ x ∈ K₂.exp := by
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_filter.mp h).1
  · exact .inr (List.mem_filter.mp h).1

/-- An export of a part that `keep` selects is an export of the interface of `Intf.link`. -/
theorem Intf.mem_link_exp_of_keep {keep : α → Bool} {K₁ K₂ : Intf α} {x : α}
    (h : x ∈ K₁.exp ∨ x ∈ K₂.exp) (hk : keep x = true) : x ∈ (Intf.link keep K₁ K₂).exp := by
  have hf : ∀ I : List α, (keep x || !I.contains x) = true := fun I => by
    rw [hk]
    rfl
  rcases h with h | h
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, hf _⟩)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, hf _⟩)

/-- An import of the interface of `Intf.link` is an import of one part that is not an export
of the other part. -/
theorem Intf.mem_link_imp {keep : α → Bool} {K₁ K₂ : Intf α} {x : α}
    (h : x ∈ (Intf.link keep K₁ K₂).imp) :
    (x ∈ K₁.imp ∧ x ∉ K₂.exp) ∨ (x ∈ K₂.imp ∧ x ∉ K₁.exp) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨hm, hc⟩ := List.mem_filter.mp h
    exact .inl ⟨hm, not_mem_of_not_contains hc⟩
  · obtain ⟨hm, hc⟩ := List.mem_filter.mp (List.mem_filter.mp h).1
    exact .inr ⟨hm, not_mem_of_not_contains hc⟩

end Find

/-! ### The typed form of a listing -/

section TypedForm

variable {T : Target} {L : Type}

/-- The binders of a listing with a head are the exports of the head and the binders of the
tail. -/
theorem binders_cons (p : Point T L) (ps : List (Point T L)) :
    binders (p :: ps) = p.intf.exp ++ binders ps := by
  cases p <;> rfl

/-- The references of a listing with a head are the imports of the head and the references of
the tail. -/
theorem references_cons (p : Point T L) (ps : List (Point T L)) :
    references (p :: ps) = p.intf.imp ++ references ps := by
  cases p <;> rfl

/-- No export is in the interface of a code point two times. -/
theorem Point.intf_exp_nodup (p : Point T L) : p.intf.exp.Nodup := by
  cases p with
  | plain _ => exact List.nodup_nil
  | label ℓ => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | jump _ _ => exact List.nodup_nil
  | ret _ _ => exact List.nodup_nil

/-- No import is in the interface of a code point two times, when no reference is in the
references of a return point two times. -/
theorem Point.intf_imp_nodup (p : Point T L) (h : ∀ q ℓs, p = .ret q ℓs → ℓs.Nodup) :
    p.intf.imp.Nodup := by
  cases p with
  | plain _ => exact List.nodup_nil
  | label _ => exact List.nodup_nil
  | jump _ ℓ => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | ret q ℓs => exact h q ℓs rfl

/-- A code point with an import has no export. -/
theorem Point.intf_exp_of_imp {p : Point T L} {ℓ : L} (h : ℓ ∈ p.intf.imp) :
    p.intf.exp = [] := by
  cases p with
  | plain _ => rfl
  | label _ => cases h
  | jump _ _ => rfl
  | ret _ _ => rfl

/-- `IStar.empty?` gives a chain between equal indices. -/
theorem IStar.empty?_self {A : Type} [Prelude.PRSA A] {I : Type} {R : I → I → A → Type}
    [DecidableEq I] (i : I) : ∃ b, IStar.empty? (R := R) i i = some b := by
  unfold IStar.empty?
  cases decEq i i with
  | isTrue h => exact ⟨_, rfl⟩
  | isFalse h => exact absurd rfl h

variable [DecidableEq T.Entry] {stackOf : L → List T.Entry}

/-- A listing with a type has the shape of the type after it, or control does not come to its
end. -/
theorem listingPost_shape_of_wellShaped {ψ₁ ψ₂ : List T.Entry} {ps : List (Point T L)}
    (h : wellShaped stackOf ψ₁ ψ₂ ps = true) :
    listingPost stackOf ps (some ψ₁) = some none ∨
      listingPost stackOf ps (some ψ₁) = some (some ψ₂) := by
  unfold wellShaped at h
  cases hp : listingPost stackOf ps (some ψ₁) with
  | none =>
    rw [hp] at h
    cases h
  | some r =>
    cases r with
    | none => exact .inl rfl
    | some ψ =>
      rw [hp] at h
      dsimp only at h
      split at h
      · next e _ => exact .inr (congrArg (fun t => some (some t)) e)
      · cases h

/-- A listing with a head that has the shape `ψ₂` after it, or no control at its end: the
head has a type, and the tail has the shape `ψ₂` after it, or no control at its end, from the
shape after the head. -/
theorem listingPost_cons_shape {ψ₂ : List T.Entry} {p : Point T L} {ps : List (Point T L)}
    {ψ : Option (List T.Entry)}
    (h : listingPost stackOf (p :: ps) ψ = some none ∨
      listingPost stackOf (p :: ps) ψ = some (some ψ₂)) :
    ∃ ψ', p.post stackOf ψ = some ψ' ∧
      (listingPost stackOf ps ψ' = some none ∨ listingPost stackOf ps ψ' = some (some ψ₂)) := by
  have h : (match p.post stackOf ψ with
      | none => none
      | some ψ' => listingPost stackOf ps ψ') = some none ∨
      (match p.post stackOf ψ with
      | none => none
      | some ψ' => listingPost stackOf ps ψ') = some (some ψ₂) := h
  cases hp : p.post stackOf ψ with
  | none =>
    rw [hp] at h
    rcases h with h | h <;> cases h
  | some ψ' =>
    rw [hp] at h
    exact ⟨ψ', rfl, h⟩

/-- An instruction with a type, before a listing that has the shape `ψ₂` after it or no
control at its end, has a shape after it by `Target.typed?` at the shape of the start of the
listing, and the listing has the shape `ψ₂` after it or no control at its end from that
shape. -/
theorem Target.typed?_of_post {ψ₂ : List T.Entry} {ps : List (Point T L)}
    {r : Option (Option (List T.Entry))} {ψ' : Option (List T.Entry)} (hr : r = some ψ')
    (hps : listingPost stackOf ps ψ' = some none ∨
      listingPost stackOf ps ψ' = some (some ψ₂)) :
    ∃ x, Target.typed? (listingEntry stackOf ψ₂ ps) r = some x ∧
      (listingPost stackOf ps (some x.1) = some none ∨
        listingPost stackOf ps (some x.1) = some (some ψ₂)) := by
  subst hr
  cases ψ' with
  | some ψ => exact ⟨⟨ψ, rfl⟩, rfl, hps⟩
  | none =>
    cases ps with
    | nil => exact ⟨⟨ψ₂, trivial⟩, rfl, .inr rfl⟩
    | cons q ps =>
      cases q with
      | plain _ => rcases hps with h | h <;> cases h
      | jump _ _ => rcases hps with h | h <;> cases h
      | ret _ _ => rcases hps with h | h <;> cases h
      | label ℓ =>
        refine ⟨⟨stackOf ℓ, trivial⟩, rfl, ?_⟩
        have e : listingPost stackOf (.label ℓ :: ps) (some (stackOf ℓ)) =
            listingPost stackOf (.label ℓ :: ps) none := by
          show (match (Point.label ℓ : Point T L).post stackOf (some (stackOf ℓ)) with
            | none => none
            | some ψ' => listingPost stackOf ps ψ') = _
          rw [Point.post_label]
          rfl
        rw [e]
        exact hps

/-- A code point with a type, before a listing that has the shape `ψ₂` after it or no control
at its end, has a typed code point by `Code.ofPoint` at the shape of the start of the listing,
and the listing has the shape `ψ₂` after it or no control at its end from the shape of the
typed code point. -/
theorem Code.ofPoint_of_post {ψ₁ ψ₂ : List T.Entry} {p : Point T L} {ps : List (Point T L)}
    {ψ' : Option (List T.Entry)} (hp : p.post stackOf (some ψ₁) = some ψ')
    (hps : listingPost stackOf ps ψ' = some none ∨
      listingPost stackOf ps ψ' = some (some ψ₂)) :
    ∃ c, Code.ofPoint stackOf (listingEntry stackOf ψ₂ ps) ψ₁ p = some c ∧
      (listingPost stackOf ps (some c.1) = some none ∨
        listingPost stackOf ps (some c.1) = some (some ψ₂)) := by
  cases p with
  | plain o =>
    obtain ⟨x, hx, hxps⟩ := Target.typed?_of_post (r := T.plainPost o ψ₁) hp hps
    refine ⟨⟨x.1, .instr (Import.imports (.plain o x.2 .refl))⟩, ?_, hxps⟩
    show (Target.typed? (listingEntry stackOf ψ₂ ps) (T.plainPost o ψ₁)).map _ = _
    rw [hx]
    rfl
  | jump j ℓ =>
    obtain ⟨x, hx, hxps⟩ := Target.typed?_of_post (r := T.jumpPost j (stackOf ℓ) ψ₁) hp hps
    refine ⟨⟨x.1, .instr (Import.imports (.jump j ℓ x.2 .refl))⟩, ?_, hxps⟩
    show (Target.typed? (listingEntry stackOf ψ₂ ps) (T.jumpPost j (stackOf ℓ) ψ₁)).map _ = _
    rw [hx]
    rfl
  | ret o ℓs =>
    obtain ⟨x, hx, hxps⟩ :=
      Target.typed?_of_post (r := T.retPost o (ℓs.map stackOf) ψ₁) hp hps
    refine ⟨⟨x.1, .instr (Import.imports (.ret o ℓs x.2 .refl))⟩, ?_, hxps⟩
    show (Target.typed? (listingEntry stackOf ψ₂ ps) (T.retPost o (ℓs.map stackOf) ψ₁)).map _
      = _
    rw [hx]
    rfl
  | label ℓ =>
    revert hp
    dsimp only [Point.post, Code.ofPoint]
    cases decEq ψ₁ (stackOf ℓ) with
    | isFalse _ =>
      intro hp
      cases hp
    | isTrue e =>
      intro hp
      cases hp
      subst e
      exact ⟨⟨stackOf ℓ, .label ℓ rfl rfl (Export.exports .refl)⟩, rfl, hps⟩

variable [DecidableEq L]

/-- A listing from the shape `ψ₁` that has the shape `ψ₂` after it or no control at its end,
that binds no label two times and whose return points have no reference two times, has a
typed form after code points with the references `seen`: no import and no export is in its
interface two times, each export is a binder of the listing, each binder in `seen` is an
export, and each import is a reference of the listing that the listing does not bind. -/
theorem Bytecode.ofListingFrom_of_post (ψ₂ : List T.Entry) :
    ∀ (ps : List (Point T L)) (seen : List L) (ψ₁ : List T.Entry),
      (listingPost stackOf ps (some ψ₁) = some none ∨
        listingPost stackOf ps (some ψ₁) = some (some ψ₂)) →
      (binders ps).Nodup → (∀ p ℓs, Point.ret p ℓs ∈ ps → ℓs.Nodup) →
      ∃ r, Bytecode.ofListingFrom stackOf ψ₂ seen ps ψ₁ = some r ∧
        r.1.imp.Nodup ∧ r.1.exp.Nodup ∧ (∀ ℓ ∈ r.1.exp, ℓ ∈ binders ps) ∧
        (∀ ℓ ∈ binders ps, ℓ ∈ seen → ℓ ∈ r.1.exp) ∧
        (∀ ℓ ∈ r.1.imp, ℓ ∈ references ps ∧ ℓ ∉ binders ps)
  | [], seen, ψ₁, hpost, _, _ => by
    have e : ψ₁ = ψ₂ := by
      rcases hpost with h | h
      · cases h
      · cases h
        rfl
    subst e
    obtain ⟨b, hb⟩ := IStar.empty?_self (R := Code T stackOf) (A := Intf L) ψ₁
    refine ⟨⟨⟨[], []⟩, b⟩, ?_, List.nodup_nil, List.nodup_nil, ?_, ?_, ?_⟩
    · show (IStar.empty? ψ₁ ψ₁).map _ = _
      rw [hb]
      rfl
    · intro ℓ hℓ
      cases hℓ
    · intro ℓ hℓ
      cases hℓ
    · intro ℓ hℓ
      cases hℓ
  | p :: ps, seen, ψ₁, hpost, hn, hr => by
    obtain ⟨ψ', hp, hps⟩ := listingPost_cons_shape hpost
    obtain ⟨c, hc, hcps⟩ := Code.ofPoint_of_post hp hps
    rw [binders_cons] at hn
    obtain ⟨_, hnps, hdisj⟩ := List.nodup_append.mp hn
    obtain ⟨b, hb, hbi, hbe, hbsub, hbseen, hbimp⟩ :=
      Bytecode.ofListingFrom_of_post ψ₂ ps (p.intf.imp ++ seen) c.1 hcps hnps
        (fun q ℓs hq => hr q ℓs (List.mem_cons_of_mem _ hq))
    have hpi : p.intf.imp.Nodup :=
      p.intf_imp_nodup (fun q ℓs e => hr q ℓs (e ▸ List.mem_cons_self ..))
    have hd : ∀ x ∈ p.intf.exp, x ∉ b.1.exp := fun x hx hx' => hdisj x hx x (hbsub x hx') rfl
    obtain ⟨σ, hσ, hσ1⟩ :=
      Comp.link_eq_some (fun ℓ => seen.contains ℓ) p.intf b.1 p.intf_exp_nodup hpi hbe hbi hd
    refine ⟨⟨σ.1, .cons c.2 σ.2 b.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (Code.ofPoint stackOf (listingEntry stackOf ψ₂ ps) ψ₁ p).bind _ = _
      rw [hc]
      show (Bytecode.ofListingFrom stackOf ψ₂ (p.intf.imp ++ seen) ps c.1).bind _ = _
      rw [hb]
      show (Comp.link (fun ℓ => seen.contains ℓ) p.intf b.1).map _ = _
      rw [hσ]
      rfl
    · show σ.1.imp.Nodup
      rw [hσ1]
      exact Intf.link_imp_nodup _ _ _ hpi hbi
    · show σ.1.exp.Nodup
      rw [hσ1]
      exact Intf.link_exp_nodup _ _ _ p.intf_exp_nodup hbe hd
    · intro ℓ hℓ
      have hℓ : ℓ ∈ σ.1.exp := hℓ
      rw [hσ1] at hℓ
      rw [binders_cons]
      rcases Intf.mem_link_exp hℓ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hbsub ℓ h)
    · intro ℓ hℓ hs
      show ℓ ∈ σ.1.exp
      rw [hσ1]
      rw [binders_cons] at hℓ
      have hk : seen.contains ℓ = true := List.contains_iff_mem.mpr hs
      rcases List.mem_append.mp hℓ with h | h
      · exact Intf.mem_link_exp_of_keep (.inl h) hk
      · exact Intf.mem_link_exp_of_keep
          (.inr (hbseen ℓ h (List.mem_append_right _ hs))) hk
    · intro ℓ hℓ
      have hℓ : ℓ ∈ σ.1.imp := hℓ
      rw [hσ1] at hℓ
      rw [references_cons, binders_cons]
      rcases Intf.mem_link_imp hℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨List.mem_append_left _ h1, fun hm => ?_⟩
        rw [Point.intf_exp_of_imp h1, List.nil_append] at hm
        exact h2 (hbseen ℓ hm (List.mem_append_left _ h1))
      · obtain ⟨hr1, hr2⟩ := hbimp ℓ h1
        refine ⟨List.mem_append_right _ hr1, fun hm => ?_⟩
        rcases List.mem_append.mp hm with h | h
        · exact h2 h
        · exact hr2 h

/-- A listing with a type, that binds no label two times and whose return points have no
reference two times, has a typed form; each import of its interface is a reference of the
listing that the listing does not bind. -/
theorem Bytecode.ofListing_of_wellShaped {ψ₁ ψ₂ : List T.Entry} {ps : List (Point T L)}
    (hw : wellShaped stackOf ψ₁ ψ₂ ps = true) (hn : (binders ps).Nodup)
    (hr : ∀ p ℓs, Point.ret p ℓs ∈ ps → ℓs.Nodup) :
    ∃ r, Bytecode.ofListing stackOf ψ₁ ψ₂ ps = some r ∧
      ∀ ℓ, ℓ ∈ r.1.imp → ℓ ∈ references ps ∧ ℓ ∉ binders ps := by
  obtain ⟨r, h, _, _, _, _, himp⟩ :=
    Bytecode.ofListingFrom_of_post ψ₂ ps [] ψ₁ (listingPost_shape_of_wellShaped hw) hn hr
  exact ⟨r, h, himp⟩

/-- A listing with a type, that binds no label two times, whose return points have no
reference two times, and that binds each label of its references, has a typed form with no
import. -/
theorem Bytecode.ofListing_closed_of_wellShaped {ψ₁ ψ₂ : List T.Entry}
    {ps : List (Point T L)} (hw : wellShaped stackOf ψ₁ ψ₂ ps = true)
    (hn : (binders ps).Nodup) (hr : ∀ p ℓs, Point.ret p ℓs ∈ ps → ℓs.Nodup)
    (hrefs : ∀ ℓ ∈ references ps, ℓ ∈ binders ps) :
    ∃ K b, Bytecode.ofListing stackOf ψ₁ ψ₂ ps = some ⟨K, b⟩ ∧ K.imp = [] := by
  obtain ⟨⟨K, b⟩, h, himp⟩ := Bytecode.ofListing_of_wellShaped hw hn hr
  exact ⟨K, b, h, eq_nil_of_forall_not_mem
    (fun ℓ hℓ => (himp ℓ hℓ).2 (hrefs ℓ (himp ℓ hℓ).1))⟩

end TypedForm

end Sonatina
