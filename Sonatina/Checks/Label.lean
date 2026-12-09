import Sonatina.LabelLink

/-!
# Checks of the label interfaces

1. Associativity of the composition. Two compositions whose reassociation needs a permutation:
   the imports `[ψ, φ]` of `a` are bound to the exports `[φ, ψ]` of `bc`. The composite `bc`
   and the two compositions of the result, at arbitrary labels, with the instance on `Intf α`
   and the separating conjunction. Two compositions with eight labels, with the composite `bc`
   and the contexts of the two compositions of the result.
2. Equations 3.4 and 3.5 of the reference: the two witnesses of one contraction of imports,
   and no witness for a contraction of exports.
3. Maps and linking: `Intf.map`, `Comp.link` with its interface and with no composition, and
   `Sep.find?`.
4. Data over a composition: `Comp.exports`, `Comp.importsLeft`, and `Comp.importsRight` with
   numbers, the data over the image of a composition, the data over the two compositions of a
   reassociation, and the default datum of an element in no part.
5. Axiom audit of the definitions, the instance, and the types of `Sonatina.Separation`,
   `Sonatina.Label`, and `Sonatina.LabelLink`.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, §3.1 for Equations 3.4 and 3.5.
-/

set_option autoImplicit false

namespace Sonatina.Checks.Label

variable {α β : Type}

/-! ### Steps at the heads of the lists -/

/-- A step of a disjoint separation at the heads of the left part and of the whole. -/
def splitL {xs ys zs : List α} (x : α) (s : Split xs ys zs) : Split (x :: xs) ys (x :: zs) :=
  .cons rfl (.ins .here) .skip .here s

/-- A step of a disjoint separation at the heads of the right part and of the whole. -/
def splitR {xs ys zs : List α} (x : α) (s : Split xs ys zs) : Split xs (x :: ys) (x :: zs) :=
  .cons rfl .skip (.ins .here) .here s

/-- A step of a separation with overlap at the heads of the left part and of the whole. -/
def coverL {xs ys zs : List α} (x : α) (s : Cover xs ys zs) : Cover (x :: xs) ys (x :: zs) :=
  .cons rfl (.ins .here) .skip .here s

/-- A step of a separation with overlap at the heads of the right part and of the whole. -/
def coverR {xs ys zs : List α} (x : α) (s : Cover xs ys zs) : Cover xs (x :: ys) (x :: zs) :=
  .cons rfl .skip (.ins .here) .here s

/-- A step of a separation with overlap at the heads of the two parts and of the whole. -/
def coverB {xs ys zs : List α} (x : α) (s : Cover xs ys zs) :
    Cover (x :: xs) (x :: ys) (x :: zs) :=
  .cons rfl (.ins .here) (.ins .here) .here s

set_option smartUnfolding false

/-! ### 1. Associativity -/

/-- `a • b ≃ ab`: the export `φ` of `b` binds the import `φ` of `a` and stays an export, and
the import `ψ` of `a` stays. -/
def σ₁ (φ ψ : α) : Comp ⟨[], [ψ, φ]⟩ ⟨[φ], []⟩ ⟨[φ], [ψ]⟩ :=
  { b₁ := { imp := .nil, exp := .nil }
    b₂ := { imp := splitL ψ (splitR φ .nil), exp := coverB φ .nil }
    exp := splitR φ .nil
    imp := coverL ψ .nil }

/-- `ab • c ≃ abc`: the export `ψ` of `c` binds the import `ψ` of `ab` and stays an export,
and the export `φ` of `ab` stays. -/
def σ₂ (φ ψ : α) : Comp ⟨[φ], [ψ]⟩ ⟨[ψ], []⟩ ⟨[φ, ψ], []⟩ :=
  { b₁ := { imp := .nil, exp := coverL φ .nil }
    b₂ := { imp := splitR ψ .nil, exp := coverB ψ .nil }
    exp := splitL φ (splitR ψ .nil)
    imp := .nil }

/-- `a • bc ≃ abc` with `bc = ⟨[φ, ψ], []⟩`: each import of `a` is bound to an export of `bc`,
and the two exports stay exports of `abc`. -/
def σ₁₂Outer (φ ψ : α) : Comp ⟨[], [ψ, φ]⟩ ⟨[φ, ψ], []⟩ ⟨[φ, ψ], []⟩ :=
  { b₁ := { imp := .nil, exp := .nil }
    b₂ :=
      { imp := splitR ψ (splitR φ .nil)
        exp := .cons rfl (.ins .here) (.ins (.there .here)) .here (coverB ψ .nil) }
    exp := splitR φ (splitR ψ .nil)
    imp := .nil }

/-- `b • c ≃ bc`: no import is bound, and each export stays. -/
def σ₁₂Inner (φ ψ : α) : Comp ⟨[φ], []⟩ ⟨[ψ], []⟩ ⟨[φ, ψ], []⟩ :=
  { b₁ := { imp := .nil, exp := coverL φ .nil }
    b₂ := { imp := .nil, exp := coverL ψ .nil }
    exp := splitL φ (splitR ψ .nil)
    imp := .nil }

section Two

variable (φ ψ : α)

/-- The composite `bc` of the reassociation of `σ₁` and `σ₂`. -/
example : (Comp.assoc (σ₁ φ ψ) (σ₂ φ ψ)).1 = ⟨[φ, ψ], []⟩ := (rfl : _ = _)

/-- The composition `a • bc ≃ abc` of the reassociation. -/
example : (Comp.assoc (σ₁ φ ψ) (σ₂ φ ψ)).2.1 = σ₁₂Outer φ ψ := (rfl : _ = _)

/-- The composition `b • c ≃ bc` of the reassociation. -/
example : (Comp.assoc (σ₁ φ ψ) (σ₂ φ ψ)).2.2 = σ₁₂Inner φ ψ := (rfl : _ = _)

/-- The associativity of the instance on `Intf α`. -/
example : (PRSA.assoc (A := Intf α) (σ₁ φ ψ) (σ₂ φ ψ)).1 = ⟨[φ, ψ], []⟩ := (rfl : _ = _)

/-- The separating conjunction of three predicates with no content, over `σ₁` and `σ₂`. -/
def star : PRSA.Star (PRSA.Star (fun _ : Intf α => Unit) (fun _ => Unit)) (fun _ => Unit)
    ⟨[φ, ψ], []⟩ :=
  { px := { px := (), sep := σ₁ φ ψ, qx := () }, sep := σ₂ φ ψ, qx := () }

/-- The associativity of the separating conjunction: the right part of the result is `bc`. -/
example : (star φ ψ).assoc.right = ⟨[φ, ψ], []⟩ := (rfl : _ = _)

/-- The commutativity of the separating conjunction exchanges the two parts. -/
example : (star φ ψ).comm.left = ⟨[ψ], []⟩ := (rfl : _ = _)

end Two

/-- `a • b ≃ ab` with six labels: `x₁` is an export of `a` with a reference in `b` that stays
an export, `x₂` is an export of `a`, `x₃` is an export of `b` with its only reference in `a`,
`x₄` is an import of `a`, `x₅` is an export of `b`, and `x₆` is an import of `b`. -/
def six (x₁ x₂ x₃ x₄ x₅ x₆ : α) :
    Comp ⟨[x₁, x₂], [x₃, x₄]⟩ ⟨[x₃, x₅], [x₁, x₆]⟩ ⟨[x₅, x₁, x₂], [x₄, x₆]⟩ :=
  { b₁ := { imp := splitR x₁ (splitL x₆ .nil), exp := coverB x₁ (coverL x₂ .nil) }
    b₂ := { imp := splitR x₃ (splitL x₄ .nil), exp := coverR x₃ (coverL x₅ .nil) }
    exp := splitR x₅ (splitL x₁ (splitL x₂ .nil))
    imp := coverL x₄ (coverR x₆ .nil) }

/-- `ab • c ≃ abc` with seven labels: `x₁` is an export of `ab` with a reference in `c` that
stays an export, `x₂` is an export of `ab`, `x₅` is an export of `ab` with its only reference
in `c`, `x₄` is an export of `c` with its only reference in `ab`, `x₆` is an import of `ab`
and of `c`, `x₇` is an export of `c`, and `x₈` is an import of `c`. -/
def seven (x₁ x₂ x₄ x₅ x₆ x₇ x₈ : α) :
    Comp ⟨[x₅, x₁, x₂], [x₄, x₆]⟩ ⟨[x₄, x₇], [x₁, x₅, x₆, x₈]⟩ ⟨[x₇, x₁, x₂], [x₈, x₆]⟩ :=
  { b₁ :=
      { imp := splitR x₁ (splitR x₅ (splitL x₆ (splitL x₈ .nil)))
        exp := .cons rfl .skip (.ins (.there .here)) .here (coverB x₁ (coverL x₂ .nil)) }
    b₂ := { imp := splitR x₄ (splitL x₆ .nil), exp := coverR x₄ (coverL x₇ .nil) }
    exp := splitR x₇ (splitL x₁ (splitL x₂ .nil))
    imp := .cons rfl (.ins .here) (.ins .here) (.there .here) (coverR x₈ .nil) }

section Eight

variable (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : α)

/-- The reassociation of `six` and `seven`. -/
def eight :
    (bc : Intf α) × Comp ⟨[x₁, x₂], [x₃, x₄]⟩ bc ⟨[x₇, x₁, x₂], [x₈, x₆]⟩ ×
      Comp ⟨[x₃, x₅], [x₁, x₆]⟩ ⟨[x₄, x₇], [x₁, x₅, x₆, x₈]⟩ bc :=
  Comp.assoc (six x₁ x₂ x₃ x₄ x₅ x₆) (seven x₁ x₂ x₄ x₅ x₆ x₇ x₈)

/-- The composite of `b` and `c`: the export `x₅` of `b` has its only use in `c`, and the
imports `x₁` and `x₆` of `b` and of `c` are one import each. -/
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).1 = ⟨[x₃, x₄, x₇], [x₆, x₈, x₁]⟩ := (rfl : _ = _)

/-! In `a • bc ≃ abc`: the exports `x₁` and `x₂` of `a` stay, the export `x₁` binds an import
of `bc`, the exports `x₃` and `x₄` of `bc` bind the two imports of `a`, the export `x₇` of
`bc` stays, and the imports `x₆` and `x₈` of `bc` stay. -/

example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.1.E₁m = [x₁, x₂] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.1.b₁.B = [x₁] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.1.b₂.B = [x₃, x₄] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.1.I₁m = [] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.1.E₂m = [x₇] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.1.I₂m = [x₆, x₈] := (rfl : _ = _)

/-! In `b • c ≃ bc`: the export `x₅` of `b` binds an import of `c`, no export of `c` binds an
import of `b`, the exports `x₃` of `b` and `x₄`, `x₇` of `c` stay, and the imports `x₁`, `x₆`
of `b` and `x₁`, `x₆`, `x₈` of `c` stay. -/

example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.2.b₁.B = [x₅] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.2.b₂.B = [] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.2.E₁m = [x₃] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.2.E₂m = [x₄, x₇] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.2.I₁m = [x₁, x₆] := (rfl : _ = _)
example : (eight x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈).2.2.I₂m = [x₁, x₆, x₈] := (rfl : _ = _)

end Eight

/-! ### 2. Equations 3.4 and 3.5 -/

/-- The witness of Equation 3.4 that contracts the import of the left part with the first
import of the right part. -/
def contractFirst (φ : α) : Comp ⟨[], [φ]⟩ ⟨[], [φ, φ]⟩ ⟨[], [φ, φ]⟩ :=
  { b₁ := { imp := splitL φ (splitL φ .nil), exp := .nil }
    b₂ := { imp := splitL φ .nil, exp := .nil }
    exp := .nil
    imp := coverB φ (coverR φ .nil) }

/-- The witness of Equation 3.4 that contracts the import of the left part with the second
import of the right part. -/
def contractSecond (φ : α) : Comp ⟨[], [φ]⟩ ⟨[], [φ, φ]⟩ ⟨[], [φ, φ]⟩ :=
  { b₁ := { imp := splitL φ (splitL φ .nil), exp := .nil }
    b₂ := { imp := splitL φ .nil, exp := .nil }
    exp := .nil
    imp := coverR φ (coverB φ .nil) }

section Contraction

variable (φ : α) (d a b : β)

/-- The import of the left part has the datum of the first import of the composite. -/
example : (contractFirst φ).importsLeft d [] [a, b] = [a] := (rfl : _ = _)

/-- The import of the left part has the datum of the second import of the composite. -/
example : (contractSecond φ).importsLeft d [] [a, b] = [b] := (rfl : _ = _)

/-- The two imports of the right part have the data of the two imports of the composite, at
the first witness. -/
example : (contractFirst φ).importsRight d [] [a, b] = [a, b] := (rfl : _ = _)

/-- The two imports of the right part have the data of the two imports of the composite, at
the second witness. -/
example : (contractSecond φ).importsRight d [] [a, b] = [a, b] := (rfl : _ = _)

end Contraction

/-- A bag of one element is not a disjoint separation into two copies of itself. -/
theorem split_self (φ : α) (s : Split [φ] [φ] [φ]) : False := by
  cases s with
  | cons k il ir iw s =>
    cases iw with
    | here =>
      cases s with
      | nil =>
        cases il with
        | ins _ => cases ir with | ins _ => exact absurd k (by decide)
      | cons _ _ _ iw' _ => cases iw'
    | there iw' => cases iw'

/-- Equation 3.5 has no witness: two exports are not one export. -/
theorem no_export_contraction (φ : α) (σ : Comp ⟨[φ], []⟩ ⟨[φ], []⟩ ⟨[φ], []⟩) : False :=
  match Sep.ofNil σ.b₁.imp, Sep.ofNil σ.b₂.imp with
  | (_, b₁), (_, b₂) =>
    split_self φ (Split.resp (Cover.idRightInvAt b₁ σ.b₁.exp) (Cover.idRightInvAt b₂ σ.b₂.exp)
      (Perm.refl _) σ.exp)

/-! ### 3. Maps and linking -/

/-- The image of an interface is the pair of the images of its lists. -/
example (f : α → β) (e i : List α) : Intf.map f ⟨e, i⟩ = ⟨e.map f, i.map f⟩ := (rfl : _ = _)

/-- The export `1` of the first part binds an import of the second part and stays, and the
export `3` of the second part binds an import of the first part and does not stay. -/
example : (Comp.link (fun x => x == 1) ⟨[1, 2], [3, 4]⟩ ⟨[3, 5], [1, 6]⟩).map (·.1) =
    some ⟨[1, 2, 5], [4, 6]⟩ := (rfl : _ = _)

/-- No bound export stays. -/
example : (Comp.link (fun _ => false) ⟨[1, 2], [3, 4]⟩ ⟨[3, 5], [1, 6]⟩).map (·.1) =
    some ⟨[2, 5], [4, 6]⟩ := (rfl : _ = _)

/-- Two imports with one name are one import of the composite. -/
example : (Comp.link (fun _ => false) ⟨[], [1]⟩ ⟨[], [1]⟩).map (·.1) = some ⟨[], [1]⟩ :=
  (rfl : _ = _)

/-- Two exports with one name have no composition. -/
example : (Comp.link (fun _ => false) ⟨[1], []⟩ ⟨[1], []⟩).map (·.1) = none := (rfl : _ = _)

/-- Two imports of one part with the name of one export have no composition: an export binds
one import of a composition. -/
example : (Comp.link (fun _ => false) ⟨[1], []⟩ ⟨[], [1, 1]⟩).map (·.1) = none :=
  (rfl : _ = _)

/-- The data over the composition that `Comp.link` gives: the exports of the composite, the
imports of the first part, and the imports of the second part. -/
example :
    (Comp.link (fun x => x == 1) ⟨[1, 2], [3, 4]⟩ ⟨[3, 5], [1, 6]⟩).map (fun r =>
      (r.2.exports 0 [10, 20] [30, 50], r.2.importsLeft 0 [30, 50] [40, 60],
        r.2.importsRight 0 [10, 20] [40, 60])) =
      some ([10, 20, 50], [30, 40], [10, 60]) := (rfl : _ = _)

/-- A separation with overlap that `Sep.find?` gives, with the data over its parts and over
its whole. -/
example : (Sep.find? inSome [1, 2] [2, 3] [3, 2, 1]).map (fun s =>
    (s.left 0 [30, 20, 10], s.right 0 [30, 20, 10], s.join 0 [10, 20] [20, 30])) =
      some ([10, 20], [20, 30], [30, 20, 10]) := (rfl : _ = _)

/-- The same bags have no disjoint separation: `2` is in the two parts. -/
example : (Sep.find? inOne [1, 2] [2, 3] [3, 2, 1]).isSome = false := (rfl : _ = _)

/-! ### 4. Data over a composition -/

/-- The data over the exports `[5, 1, 2]` of the composite. -/
example : (six 1 2 3 4 5 6).exports 0 [10, 20] [30, 50] = [50, 10, 20] := (rfl : _ = _)

/-- The data over the imports `[3, 4]` of the first part: the import `3` has the datum of the
export `3` of the second part, and the import `4` has its datum in the composite. -/
example : (six 1 2 3 4 5 6).importsLeft 0 [30, 50] [40, 60] = [30, 40] := (rfl : _ = _)

/-- The data over the imports `[1, 6]` of the second part: the import `1` has the datum of the
export `1` of the first part, and the import `6` has its datum in the composite. -/
example : (six 1 2 3 4 5 6).importsRight 0 [10, 20] [40, 60] = [10, 60] := (rfl : _ = _)

/-- The data over the image of the composition under a function of the labels. -/
example : ((six 1 2 3 4 5 6).map (· + 100)).exports 0 [10, 20] [30, 50] = [50, 10, 20] :=
  (rfl : _ = _)

/-! The data over the two compositions of the reassociation of `six` and `seven`, with the
datum `10 * x` of the label `x`. -/

/-- The exports `[3, 4, 7]` of `bc`. -/
example : (eight 1 2 3 4 5 6 7 8).2.2.exports 0 [30, 50] [40, 70] = [30, 40, 70] :=
  (rfl : _ = _)

/-- The imports `[3, 4]` of `a`. -/
example : (eight 1 2 3 4 5 6 7 8).2.1.importsLeft 0 [30, 40, 70] [80, 60] = [30, 40] :=
  (rfl : _ = _)

/-- The imports `[6, 8, 1]` of `bc`. -/
example : (eight 1 2 3 4 5 6 7 8).2.1.importsRight 0 [10, 20] [80, 60] = [60, 80, 10] :=
  (rfl : _ = _)

/-- The imports `[1, 5, 6, 8]` of `c`. -/
example : (eight 1 2 3 4 5 6 7 8).2.2.importsRight 0 [30, 50] [60, 80, 10] = [10, 50, 60, 80] :=
  (rfl : _ = _)

/-- Under a condition that admits an element in no part, the element has the default datum
in the data over the whole. -/
example (x : α) (d : β) :
    (Sep.cons (ok := fun _ _ => true) rfl .skip .skip .here .nil : Sep _ [] [] [x]).join d
      [] [] = [d] := (rfl : _ = _)

/-! ### 5. Axiom audit -/

/-- info: 'Sonatina.PRSA' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA

/-- info: 'Sonatina.PRSA.idRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.idRight

/-- info: 'Sonatina.PRSA.idRightInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.idRightInv

/-- info: 'Sonatina.PRSA.assocLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.assocLeft

/-- info: 'Sonatina.PRSA.Emp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.Emp

/-- info: 'Sonatina.PRSA.Star' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.Star

/-- info: 'Sonatina.PRSA.Star.comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.Star.comm

/-- info: 'Sonatina.PRSA.Star.assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.Star.assoc

/-- info: 'Sonatina.PRSA.Star.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PRSA.Star.map

/-- info: 'Sonatina.Ins' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins

/-- info: 'Sonatina.InsIf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf

/-- info: 'Sonatina.Perm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm

/-- info: 'Sonatina.Ins.swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.swap

/-- info: 'Sonatina.Ins.diamond' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.diamond

/-- info: 'Sonatina.InsIf.swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.swap

/-- info: 'Sonatina.InsIf.skipId' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.skipId

/-- info: 'Sonatina.InsIf.ofNil' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.ofNil

/-- info: 'Sonatina.pushIf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pushIf

/-- info: 'Sonatina.InsIf.head' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.head

/-- info: 'Sonatina.InsIf.find' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.find

/-- info: 'Sonatina.Perm.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm.refl

/-- info: 'Sonatina.Perm.ins' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm.ins

/-- info: 'Sonatina.Perm.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm.symm

/-- info: 'Sonatina.Perm.pull' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm.pull

/-- info: 'Sonatina.Perm.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Perm.trans

/-- info: 'Sonatina.InsIf.pull' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.pull

/-- info: 'Sonatina.InsIf.both' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.both

/-- info: 'Sonatina.Sep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep

/-- info: 'Sonatina.inOne' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.inOne

/-- info: 'Sonatina.inSome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.inSome

/-- info: 'Sonatina.Split' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split

/-- info: 'Sonatina.Cover' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover

/-- info: 'Sonatina.Sep.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.link

/-- info: 'Sonatina.Sep.consIf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.consIf

/-- info: 'Sonatina.Sep.swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.swap

/-- info: 'Sonatina.Sep.permW' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.permW

/-- info: 'Sonatina.Sep.permL' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.permL

/-- info: 'Sonatina.Sep.permR' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.permR

/-- info: 'Sonatina.Sep.resp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.resp

/-- info: 'Sonatina.Sep.idLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.idLeft

/-- info: 'Sonatina.Sep.idRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.idRight

/-- info: 'Sonatina.Sep.idLeftInvAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.idLeftInvAt

/-- info: 'Sonatina.Sep.idRightInvAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.idRightInvAt

/-- info: 'Sonatina.Sep.ofNil' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.ofNil

/-- info: 'Sonatina.Sep.splitNil' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.splitNil

/-- info: 'Sonatina.Sep.AtW' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.AtW

/-- info: 'Sonatina.Sep.takeAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.takeAt

/-- info: 'Sonatina.Sep.takeW' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.takeW

/-- info: 'Sonatina.Sep.assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.assoc

/-- info: 'Sonatina.Sep.AtL' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.AtL

/-- info: 'Sonatina.Sep.takeL' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.takeL

/-- info: 'Sonatina.Sep.crossNil' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.crossNil

/-- info: 'Sonatina.Sep.cross' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.cross

/-- info: 'Sonatina.Split.idLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.idLeft

/-- info: 'Sonatina.Split.idRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.idRight

/-- info: 'Sonatina.Split.idLeftInvAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.idLeftInvAt

/-- info: 'Sonatina.Split.idRightInvAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.idRightInvAt

/-- info: 'Sonatina.Split.idLeftInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.idLeftInv

/-- info: 'Sonatina.Split.comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.comm

/-- info: 'Sonatina.Split.assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.assoc

/-- info: 'Sonatina.Split.resp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.resp

/-- info: 'Sonatina.Split.takeIfL' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.takeIfL

/-- info: 'Sonatina.Split.uncross' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.uncross

/-- info: 'Sonatina.Cover.idLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.idLeft

/-- info: 'Sonatina.Cover.idRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.idRight

/-- info: 'Sonatina.Cover.idLeftInvAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.idLeftInvAt

/-- info: 'Sonatina.Cover.idRightInvAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.idRightInvAt

/-- info: 'Sonatina.Cover.idLeftInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.idLeftInv

/-- info: 'Sonatina.Cover.comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.comm

/-- info: 'Sonatina.Cover.assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.assoc

/-- info: 'Sonatina.Cover.resp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.resp

/-- info: 'Sonatina.Split.prsa' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Split.prsa

/-- info: 'Sonatina.Cover.prsa' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cover.prsa

/-- info: 'Sonatina.Intf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf

/-- info: 'Sonatina.Intf.Eqv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.Eqv

/-- info: 'Sonatina.Intf.Eqv.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.Eqv.refl

/-- info: 'Sonatina.Intf.Eqv.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.Eqv.symm

/-- info: 'Sonatina.Intf.Eqv.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.Eqv.trans

/-- info: 'Sonatina.Binds' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Binds

/-- info: 'Sonatina.Comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp

/-- info: 'Sonatina.Comp.idLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.idLeft

/-- info: 'Sonatina.Comp.idLeftInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.idLeftInv

/-- info: 'Sonatina.Comp.comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.comm

/-- info: 'Sonatina.Comp.resp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.resp

/-- info: 'Sonatina.Comp.assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.assoc

/-- info: 'Sonatina.Intf.prsa' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.prsa

/-- info: 'Sonatina.Ins.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.map

/-- info: 'Sonatina.InsIf.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.map

/-- info: 'Sonatina.Sep.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.map

/-- info: 'Sonatina.Intf.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.map

/-- info: 'Sonatina.Binds.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Binds.map

/-- info: 'Sonatina.Comp.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.map

/-- info: 'Sonatina.Ins.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.get

/-- info: 'Sonatina.Ins.drop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.drop

/-- info: 'Sonatina.Ins.put' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.put

/-- info: 'Sonatina.InsIf.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.get

/-- info: 'Sonatina.InsIf.drop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.drop

/-- info: 'Sonatina.InsIf.put' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.put

/-- info: 'Sonatina.Sep.left' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.left

/-- info: 'Sonatina.Sep.right' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.right

/-- info: 'Sonatina.Sep.join' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.join

/-- info: 'Sonatina.Comp.exports' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.exports

/-- info: 'Sonatina.Comp.importsLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.importsLeft

/-- info: 'Sonatina.Comp.importsRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.importsRight

/-- info: 'Sonatina.Comp.Carries' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.Carries

/-- info: 'Sonatina.Ins.find?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ins.find?

/-- info: 'Sonatina.InsIf.first' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.InsIf.first

/-- info: 'Sonatina.Sep.find?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sep.find?

/-- info: 'Sonatina.Binds.bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Binds.bound

/-- info: 'Sonatina.Binds.free' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Binds.free

/-- info: 'Sonatina.Binds.kept' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Binds.kept

/-- info: 'Sonatina.Binds.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Binds.link

/-- info: 'Sonatina.Intf.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Intf.link

/-- info: 'Sonatina.Comp.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Comp.link

end Sonatina.Checks.Label
