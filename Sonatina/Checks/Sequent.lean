import Sonatina.Sequent

/-!
# Principal cuts and routing with repeated types

The split witnesses distinguish inputs of the same type.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks

open Prelude Sonatina.Sequent Sonatina.Binding
open scoped Prelude

variable {A : Ty}

namespace Exchange

abbrev Order (A : Ty) := Split [A] [A] [A, A]

def first (A : Ty) : Order A := .left (.right .nil)
def second (A : Ty) : Order A := .right (.left .nil)

def connect (A : Ty) : Split [A, A] [] [A, A] := .left (.left .nil)

def send (s : Order A) : Command [.tensor A A, A, A] :=
  .cut (.pair .var s .var) (connect A) .covar

/-- The first split orders the inputs, the second orders the bound fields. -/
def program (w s : Order A) : Command [.tensor A A, A, A] :=
  .cut (.pair .var w .var) (connect A) (.split (send s))

local infixr:65 " ∗ " => PRSA.Star

private def two (s : Order A) : Sub [A, A] [A, A] :=
  ⟨Producer.var, s, Sub.identity [A]⟩

private def env (s : Order A) : Sub [A, A] [A, A] :=
  let parts : ((Producer A ∗ Producer A) ∗ Sub []) [A, A] :=
    ⟨⟨.var, s, .var⟩, connect A, Sub.identity []⟩
  parts.assoc

-- Share the single-input computation across both splits.
private def one (A : Ty) : Sub.divide (Split.left .nil) (Sub.identity [A]) ≡
    ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ := .refl

private def outer (s : Order A) (d : (Sub [A] ∗ Sub []) [A]) :=
  PRSA.Star.assocLeft (P := Producer A) ⟨.var, s, d⟩

private def inner (s : Order A) (d : (Sub [A] ∗ Sub []) [A]) :=
  (PRSA.Star.assocLeft (P := Producer A) ⟨.var, s, d.comm⟩).comm

private def composed (s r : Order A) (e : env s ≡ two s)
    (cutStep : outer s ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ ≡
      ⟨two s, connect A, Sub.identity []⟩)
    (pairStep : inner s ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ ≡
      ⟨Sub.identity [A], r, Sub.identity [A]⟩) :
    (program s (second A)).reduce ≡ send r :=
  let whole := (Identity.cong (Sub.divide (connect A)) e).trans
    ((Identity.cong (outer s) (one A)).trans cutStep)
  let fields := (Identity.cong (inner s) (one A)).trans pairStep
  let inside := fun d : (Sub [A] ∗ Sub [A]) [A, A] =>
    pair (A := A) (B := A) ⟨Producer.var.subst d.px, d.sep, Producer.var.subst d.qx⟩
  let applyCut := fun d : (Sub [A, A] ∗ Sub []) [A, A] =>
    Command.cut ((Producer.pair .var (second A) .var).subst d.px) d.sep (Consumer.covar.subst d.qx)
  (Identity.cong applyCut whole).trans
    (Identity.cong (fun p => Command.cut p (connect A) (.covar (A := .tensor A A)))
      (Identity.cong inside fields))

def once : (program (first A) (second A)).reduce ≡ send (second A) :=
  composed (first A) (second A) .refl .refl .refl

def twice : (program (second A) (second A)).reduce ≡ send (first A) :=
  composed (second A) (first A) .refl .refl .refl

abbrev Tag := Ty.sum .one .one

private def sample : Env [Tag, Tag] := ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩

def wrongOrder (h : (program (first Tag) (second Tag)).reduce.run sample ≡
    (send (first Tag)).run sample) : Empty :=
  let d := program (first Tag) (second Tag)
  let e : (Sum.inr () : Val Tag) ≡ Sum.inl () :=
    Identity.cong Prod.fst ((d.reduceSound sample).trans h)
  nomatch e.toEq

end Exchange

private def forward (A : Ty) : Command [A, A] := .cut .var (.left .nil) .covar

/-- Activate both sides of a cut, passing the input through μ and μ̃. -/
def activated (A : Ty) : Command [A, A] :=
  .cut (.mu (forward A)) (.left .nil) (.muTilde (forward A))

def activatedRun (x : Val A) : (activated A).run ⟨x, ⟨⟩⟩ ≡ x := .refl

namespace Nested

abbrev Triple (A : Ty) := Ty.tensor A (.tensor A A)

private def sourcePair (A : Ty) : Producer (.tensor A A) [A, A] :=
  .pair (.mu (forward A)) (Exchange.first A) (.mu (forward A))

private def route (A : Ty) : Split [A, A] [A] [A, A, A] := .left (.left (.right .nil))

/-- Split the outer pair into u and v, retaining z. Substitution passes
v under μ and u under μ̃ and a second split. -/
private def receive (A : Ty) : Consumer (.tensor A A) [Triple A, A] :=
  let pairOfVars : Producer (.tensor A A) [A, A] := .pair .var (Exchange.first A) .var
  -- Return (a,(b,u)) in the context a,b,u.
  let finish : Command [Triple A, A, A, A] :=
    .cut (.pair .var (.left (.right (.right .nil))) pairOfVars)
      (.left (.left (.left .nil))) .covar
  -- ⟨(t,z) | split (a,b). finish⟩ in the context t,u,z.
  let body : Command [Triple A, A, A, A] :=
    .cut pairOfVars (.left (.right (.left .nil))) (.split finish)
  .split (.cut (.mu (forward A)) (.right (.left (.right .nil))) (.muTilde body))

def program (A : Ty) : Command [Triple A, A, A, A] :=
  .cut (sourcePair A) (route A) (receive A)

def run (x y z : Val A) : (program A).run ⟨x, y, z, ⟨⟩⟩ ≡ (y, z, x) := .refl

def runReduced (x y z : Val A) : (program A).reduce.run ⟨x, y, z, ⟨⟩⟩ ≡ (y, z, x) :=
  ((program A).reduceSound _).symm.trans (run x y z)

/-- One admission checks the first field, another the last, at the same input. -/
def fields (A : Ty) : Container.DepPoly (interaction (Triple A) [A, A, A]) where
  Pre _ := Bool
  Post ρ first out := if first then out.1 ≡ ρ.2.1 else out.2.2 ≡ ρ.1

-- The producer's contract mentions x and y alone. The consumer must handle
-- every pair satisfying it while retaining z.
private def ordered (A : Ty) : Container.DepPoly (interaction (.tensor A A) [A, A]) where
  Pre _ := Unit
  Post ρ _ xy := xy ≡ (ρ.1, ρ.2.1)

private def accepts (A : Ty) : (receive A).Accepts (route A) (ordered A) (fields A) :=
  fun _ first => ⟨(), fun _ same => by cases same; cases first <;> exact .refl⟩

def verified (A : Ty) : Container.Evidence (fields A) (program A).run :=
  (sourcePair A).verifyCut (route A) (receive A)
    (P := ordered A) (S := fields A) (fun _ _ => .refl) (accepts A)

open Exchange (Tag)

private def eitherOrder : Container.DepPoly (interaction (.tensor Tag Tag) [Tag, Tag]) where
  Pre _ := Unit
  Post ρ _ xy := Sum (xy ≡ (ρ.1, ρ.2.1)) (xy ≡ (ρ.2.1, ρ.1))

/-- The producer also meets this weaker contract. It lets the consumer
receive the tags in reverse order and deliver the wrong first field. -/
def tooWeak : Container.Evidence eitherOrder (sourcePair Tag).run ×
    ((receive Tag).Accepts (route Tag) eitherOrder (fields Tag) → Empty) :=
  ⟨fun _ _ => .inl .refl, fun accept =>
    let ρ : Env [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inl (), ⟨⟩⟩
    let e : (Sum.inl () : Val Tag) ≡ Sum.inr () :=
      (accept ρ true).decode (Sum.inr (), Sum.inl ()) (.inr .refl)
    nomatch e.toEq⟩

def reduced (A : Ty) : Container.Evidence (fields A) (program A).reduce.run :=
  (program A).reduceVerified (verified A)

def checked (x y z : Val A) :
    let out := (program A).reduce.run ⟨x, y, z, ⟨⟩⟩
    (out.1 ≡ y) × (out.2.2 ≡ x) :=
  ⟨reduced A ⟨x, y, z, ⟨⟩⟩ true, reduced A ⟨x, y, z, ⟨⟩⟩ false⟩

end Nested

/-- The chosen consumer receives the entire payload under the original split. -/
def selectArms {B R : Ty} {Γ Δ Θ : Ctx} (p : Producer A Γ) (q : Producer B Γ)
    (w : Split Γ Δ Θ) (l : Consumer A (R :: Δ)) (r : Consumer B (R :: Δ)) :
    ((Command.cut (.inl p) w (.caseSum l r)).reduce ≡ .cut p w l) ×
    ((Command.cut (.inr q) w (.caseSum l r)).reduce ≡ .cut q w r) :=
  ⟨.refl, .refl⟩

/-- Discharging unit leaves both inputs of the surviving command in place. -/
def dropUnit {B R : Ty} (d : Command [R, A, B]) :
    (Command.cut .unit (.right (.right .nil)) (.dropUnit d)).reduce ≡ d :=
  .refl

/-- An unrestricted split of [A, A] can assign the result to the variable.
No cut can induce that routing. Its split acts on the inputs alone. -/
private def misplaced (A : Ty) : PRSA.Star (Producer A) (Consumer A) [A, A] :=
  ⟨.var, .left (.right .nil), .covar⟩

def misplacedCannotBeCut (A : Ty) (w : Split [A] [] [A])
    (h : (misplaced A).sep ≡ Split.right (x := A) w) : Empty :=
  nomatch h.toEq

def retainedHead {Γ Δ Θ : Ctx} (R : Ty) (w : Split Γ Δ Θ) :
    (Split.right (x := R) w).fromRight .here ≡ .here :=
  .refl

end Sonatina.Checks
