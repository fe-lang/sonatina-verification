import Prelude.Separation
import Prelude.Container.Section

/-!
# One interaction over a proof-relevant separation algebra

The command and its responses are predicates. An interaction separates the
command from a continuation that accepts a compatible response. Expanding the
connectives gives an indexed polynomial on families over R. Its direction
records the resource index where the continuation resumes.

A. J. Rouvoet, Correct by Construction Language Implementations, TU Delft, 2021,
pp. 95–96, Fig. 4.8 gives the rule for command trees. The indexed presentation
and the lift over it are derived in docs/notes/resource-polynomials.md.
-/

set_option autoImplicit false
set_option genInjectivity false

universe r c b x y p q v

namespace Prelude.PRSA

/-- A command at a resource determines a predicate on response resources. -/
structure Poly (R : Type r) where
  Cmd : R → Type c
  Resp : {a : R} → Cmd a → R → Type b

namespace Poly

variable {R : Type r} [PRSA R] (P : Poly.{r,c,b} R)

/-- The impure layer of a command tree with continuation results in X. -/
abbrev Step (X : R → Type x) (t : R) :=
  Conj P.Cmd (fun cmd => Wand (P.Resp cmd) X) t

structure Issue (t : R) where
  {sent : R}
  {frame : R}
  cmd : P.Cmd sent
  split : Sep sent frame t

/-- A response must actually combine with the retained frame. -/
structure Reply {t : R} (s : P.Issue t) (u : R) where
  {received : R}
  split : Sep s.frame received u
  value : P.Resp s.cmd received

/-- The ordinary container at one input index. Its positions carry the next index. -/
abbrev signature (t : R) : Container where
  Shape := P.Issue t
  Pos s := (u : R) × P.Reply s u

abbrev Layer (X : R → Type x) (t : R) :=
  (s : P.Issue t) × ((d : (P.signature t).Pos s) → X d.1)

/-- Both compositions and all continuation results are retained without transport. -/
def expose (X : R → Type x) (t : R) : Iso (P.Step X t) (P.Layer X t) where
  to m := ⟨⟨m.px, m.sep⟩, fun d => m.qx d.2.split d.2.value⟩
  inv z := { px := z.1.cmd, sep := z.1.split, qx := fun e y => z.2 ⟨_, e, y⟩ }
  invTo _ := .refl
  toInv _ := .refl

section
variable {X : R → Type x} {Y : R → Type y} {t : R} (g : (u : R) → X u → Y u)

def mapStep (m : P.Step X t) : P.Step Y t :=
  { px := m.px, sep := m.sep, qx := fun e v => g _ (m.qx e v) }

def mapLayer (z : P.Layer X t) : P.Layer Y t :=
  ⟨z.1, fun d => g d.1 (z.2 d)⟩

def natural (m : P.Step X t) :
    (P.expose Y t).to (P.mapStep g m) ≡ P.mapLayer g ((P.expose X t).to m) := .refl
end

/-- The precondition sees the issue split. The postcondition can additionally
inspect the admission, response and resumption split. -/
abbrev Spec := (t : R) → Container.DepPoly.{_,_,p,q} (P.signature t)

variable {P} (S : P.Spec) {X : R → Type x} (Q : (u : R) → X u → Type v) {t : R}

/-- The dependent polynomial lift over a particular interaction. -/
def Check (m : P.Step X t) :=
  let z := (P.expose X t).to m
  (h : (S t).Pre z.1) ×
    ((d : (P.signature t).Pos z.1) → (S t).Post z.1 h d → Q d.1 (z.2 d))

/-- Parameters of the verification left at the continuation's index. -/
structure Pending (X : R → Type x) (t f : R) where
  {a : R}
  cmd : P.Cmd a
  split : Sep a f t
  k : Wand (P.Resp cmd) X f
  pre : (S t).Pre ⟨cmd, split⟩

/-- The same obligation expressed inside the separation logic. -/
def Verify (m : P.Step X t) :=
  (h : (S t).Pre ⟨m.px, m.sep⟩) ×
    DWand (P := Pending S X t) (Q := fun w => P.Resp w.cmd)
      (fun u z =>
        (S t).Post ⟨z.px.cmd, z.px.split⟩ z.px.pre ⟨u, z.sep, z.qx⟩ →
          Q u (z.px.k z.sep z.qx))
      ⟨m.px, m.sep, m.qx, h⟩

def verifyIso (m : P.Step X t) : Iso (Verify S Q m) (Check S Q m) where
  to w := ⟨w.1, fun d => w.2 d.2.split d.2.value⟩
  inv w := ⟨w.1, fun e y => w.2 ⟨_, e, y⟩⟩
  invTo _ := .refl
  toInv _ := .refl

/-- Execute one interaction with a total returning provider. -/
def run (m : P.Step X t) (p : Container.Section (P.signature t)) : (u : R) × X u :=
  let z := (P.expose X t).to m
  let d := p z.1
  ⟨d.1, z.2 d⟩

variable {S Q}

def Check.run {m : P.Step X t} {p : Container.Section (P.signature t)}
    (w : Check S Q m) (ok : Container.Evidence (S t) p) :
    Q (Poly.run m p).1 (Poly.run m p).2 :=
  w.2 _ (ok _ w.1)

end Poly
end Prelude.PRSA
