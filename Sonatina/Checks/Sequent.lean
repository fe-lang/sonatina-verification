import Sonatina.Sequent.Heap

/-!
# Principal cuts and routing with repeated types

The split witnesses distinguish inputs of the same type.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks

open Prelude Sonatina.Sequent Sonatina.Binding

variable {A : Ty}

namespace Exchange

abbrev Order (A : Ty) := Split [A] [A] [A, A]

def first (A : Ty) : Order A := .left (.right .nil)
def second (A : Ty) : Order A := .right (.left .nil)

def connect (A : Ty) : Split [A, A] [] [A, A] := .left (.left .nil)

def send (s : Order A) : Command .pure [.tensor A A] [A, A] :=
  .cut (.pair .var s .var) (connect A) (.covar .here)

/-- The first split orders the inputs, the second orders the bound fields. -/
def program (w s : Order A) : Command .pure [.tensor A A] [A, A] :=
  .cut (.pair .var w .var) (connect A) (.split (send s))

local infixr:65 " ∗ " => PRSA.Star

private def two (s : Order A) : Sub [A, A] [A, A] :=
  ⟨Producer.var, s, Sub.identity [A]⟩

private def env (s : Order A) : Sub [A, A] [A, A] :=
  let parts : ((Producer A ∗ Producer A) ∗ Sub []) [A, A] :=
    ⟨⟨.var, s, .var⟩, connect A, Sub.identity []⟩
  parts.assoc

-- Share the single-input computation across both splits.
private theorem one (A : Ty) : Sub.divide (Split.left .nil) (Sub.identity [A]) =
    ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ := rfl

private def outer (s : Order A) (d : (Sub [A] ∗ Sub []) [A]) :=
  PRSA.Star.assocLeft (P := Producer A) ⟨.var, s, d⟩

private def inner (s : Order A) (d : (Sub [A] ∗ Sub []) [A]) :=
  (PRSA.Star.assocLeft (P := Producer A) ⟨.var, s, d.comm⟩).comm

private theorem composed (s r : Order A) (e : env s = two s)
    (cutStep : outer s ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ =
      ⟨two s, connect A, Sub.identity []⟩)
    (pairStep : inner s ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ =
      ⟨Sub.identity [A], r, Sub.identity [A]⟩) :
    (program s (second A)).reduce = send r :=
  let whole := (congrArg (Sub.divide (connect A)) e).trans
    ((congrArg (outer s) (one A)).trans cutStep)
  let fields := (congrArg (inner s) (one A)).trans pairStep
  let inside := fun d : (Sub [A] ∗ Sub [A]) [A, A] =>
    pair (A := A) (B := A) ⟨Producer.var.subst d.px, d.sep, Producer.var.subst d.qx⟩
  let k : Consumer .pure (.tensor A A) [.tensor A A] [] := .covar .here
  let applyCut := fun d : (Sub [A, A] ∗ Sub []) [A, A] =>
    Command.cut ((Producer.pair .var (second A) .var).subst d.px) d.sep (k.subst d.qx)
  (congrArg applyCut whole).trans
    (congrArg (fun p => Command.cut p (connect A) k) (congrArg inside fields))

theorem once : (program (first A) (second A)).reduce = send (second A) :=
  composed (first A) (second A) rfl rfl rfl

theorem twice : (program (second A) (second A)).reduce = send (first A) :=
  composed (second A) (first A) rfl rfl rfl

abbrev Tag := Ty.sum .one .one

private def sample : Env [Tag, Tag] := ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩

theorem wrongOrder (h : (program (first Tag) (second Tag)).reduce.run sample =
    (send (first Tag)).run sample) : False :=
  let d := program (first Tag) (second Tag)
  let e : (Sum.inr () : Val Tag) = Sum.inl () :=
    congrArg Prod.fst ((d.reduceSound sample).trans h)
  nomatch e

end Exchange

private def forward (A : Ty) : Command .pure [A] [A] := .cut .var (.left .nil) (.covar .here)

/-- Activate both sides of a cut, passing the input through μ and μ̃. -/
def activated (A : Ty) : Command .pure [A] [A] :=
  .cut (.mu (forward A)) (.left .nil) (.muTilde (forward A))

theorem activatedRun (x : Val A) : (activated A).run ⟨x, ⟨⟩⟩ = x := rfl

namespace Nested

abbrev Triple (A : Ty) := Ty.tensor A (.tensor A A)

private def sourcePair (A : Ty) : Producer (.tensor A A) [A, A] :=
  .pair (.mu (forward A)) (Exchange.first A) (.mu (forward A))

private def route (A : Ty) : Split [A, A] [A] [A, A, A] := .left (.left (.right .nil))

/-- Split the outer pair into u and v, retaining z. Substitution passes
v under μ and u under μ̃ and a second split. -/
private def receive (A : Ty) : Consumer .pure (.tensor A A) [Triple A] [A] :=
  let pairOfVars : Producer (.tensor A A) [A, A] := .pair .var (Exchange.first A) .var
  -- Return (a,(b,u)) in the context a,b,u.
  let finish : Command .pure [Triple A] [A, A, A] :=
    .cut (.pair .var (.left (.right (.right .nil))) pairOfVars)
      (.left (.left (.left .nil))) (.covar .here)
  -- ⟨(t,z) | split (a,b). finish⟩ in the context t,u,z.
  let body : Command .pure [Triple A] [A, A, A] :=
    .cut pairOfVars (.left (.right (.left .nil))) (.split finish)
  .split (.cut (.mu (forward A)) (.right (.left (.right .nil))) (.muTilde body))

def program (A : Ty) : Command .pure [Triple A] [A, A, A] :=
  .cut (sourcePair A) (route A) (receive A)

theorem run (x y z : Val A) : (program A).run ⟨x, y, z, ⟨⟩⟩ = (y, z, x) := rfl

theorem runReduced (x y z : Val A) : (program A).reduce.run ⟨x, y, z, ⟨⟩⟩ = (y, z, x) :=
  ((program A).reduceSound _).symm.trans (run x y z)

/-- One admission checks the first field, another the last, at the same input. -/
def fields (A : Ty) : Container.DepPoly (interaction (Triple A) [A, A, A]) where
  Pre _ := Bool
  Post ρ first out := PLift (if first then out.1 = ρ.2.1 else out.2.2 = ρ.1)

-- The producer's contract mentions x and y alone. The consumer must handle
-- every pair satisfying it while retaining z.
private def ordered (A : Ty) : Container.DepPoly (interaction (.tensor A A) [A, A]) where
  Pre _ := Unit
  Post ρ _ xy := PLift (xy = (ρ.1, ρ.2.1))

private def accepts (A : Ty) : (receive A).Accepts (route A) (ordered A) (fields A) :=
  fun _ first => ⟨(), fun _ same => by cases same.down; cases first <;> exact ⟨rfl⟩⟩

def verified (A : Ty) : Container.Evidence (fields A) (program A).run :=
  (sourcePair A).verifyCut (route A) (receive A)
    (P := ordered A) (S := fields A) (fun _ _ => ⟨rfl⟩) (accepts A)

open Exchange (Tag)

private def eitherOrder : Container.DepPoly (interaction (.tensor Tag Tag) [Tag, Tag]) where
  Pre _ := Unit
  Post ρ _ xy := Sum (PLift (xy = (ρ.1, ρ.2.1))) (PLift (xy = (ρ.2.1, ρ.1)))

/-- The producer also meets this weaker contract. It lets the consumer
receive the tags in reverse order and deliver the wrong first field. -/
def tooWeak : Container.Evidence eitherOrder (sourcePair Tag).run ×
    PLift ((receive Tag).Accepts (route Tag) eitherOrder (fields Tag) → False) :=
  ⟨fun _ _ => .inl ⟨rfl⟩, ⟨fun accept =>
    let ρ : Env [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inl (), ⟨⟩⟩
    let e : (Sum.inl () : Val Tag) = Sum.inr () :=
      ((accept ρ true).decode (Sum.inr (), Sum.inl ()) (.inr ⟨rfl⟩)).down
    nomatch e⟩⟩

def reduced (A : Ty) : Container.Evidence (fields A) (program A).reduce.run :=
  (program A).reduceVerified (verified A)

theorem checked (x y z : Val A) :
    let out := (program A).reduce.run ⟨x, y, z, ⟨⟩⟩
    (out.1 = y) ∧ (out.2.2 = x) :=
  ⟨(reduced A ⟨x, y, z, ⟨⟩⟩ true).down, (reduced A ⟨x, y, z, ⟨⟩⟩ false).down⟩

end Nested

/-- The chosen consumer receives the entire payload under the original split. -/
theorem selectArms {B R : Ty} {Γ Δ Θ : Ctx} (p : Producer A Γ) (q : Producer B Γ)
    (w : Split Γ Δ Θ) (l : Consumer .pure A [R] Δ) (r : Consumer .pure B [R] Δ) :
    ((Command.cut (.inl p) w (.caseSum l r)).reduce = .cut p w l) ∧
    ((Command.cut (.inr q) w (.caseSum l r)).reduce = .cut q w r) :=
  ⟨rfl, rfl⟩

/-- Discharging unit leaves both inputs of the surviving command in place. -/
theorem dropUnit {B R : Ty} (d : Command .pure [R] [A, B]) :
    (Command.cut .unit (.right (.right .nil)) (.drop d)).reduce = d :=
  rfl

/-- Even when the payload type occurs several times, the cut delivers
to the exact occurrence selected by the covariable. -/
theorem cutRetainsExit {D : Ctx} (i : Elem A D) (x : Val A) :
    (Command.cut .var (.left .nil) (.covar i) : Command .pure D [A]).eval ⟨x, ⟨⟩⟩ =
      (⟨i, x⟩ : ExitVal D) := rfl

namespace Join

open Exchange (Tag)

/-- Both arms forward the same payload. The right arm targets the second
outer exit, skipping the local handler and the first outer exit. -/
private def body : Command .eff [Tag, Tag, Tag] [Tag, Tag] :=
  .perform (.store 0) .unit (.right (.right .nil)) (.drop
    (.perform .publish .unit (.right (.right .nil)) (.drop
      (.cut .var (.left (.right .nil)) (.caseSum
        (.drop (.cut .var (.left .nil) (.covar .here)))
        (.drop (.cut .var (.left .nil) (.covar (.there (.there .here))))))))))

/-- Store the received payload and publish the input retained by the join. -/
private def handler : Command .eff [Tag, Tag] [Tag, Tag] :=
  .perform (.store 0) .var (.left (.right .nil)) (.drop
    (.perform .publish .var (.left .nil) (.drop (.cut (.inl .unit) .nil (.covar .here)))))

def program : Command .eff [Tag, Tag] [Tag, Tag, Tag] :=
  .join body (.left (.left (.right .nil))) (.muTilde handler)

theorem handles (c : Cell) (x y : Val Tag) :
    let h : Heap Nat Cell := PMap.single 0 c
    Heap.machine.run (program.lower ⟨Sum.inl (), x, y, ⟨⟩⟩) h =
      .inr ((⟨.here, Sum.inl ()⟩, [⟨.one, ()⟩, ⟨Tag, y⟩]), (h.set 0 ⟨.one, ()⟩).set 0 ⟨Tag, x⟩) :=
  rfl

theorem bypasses (c : Cell) (x y : Val Tag) :
    let h : Heap Nat Cell := PMap.single 0 c
    Heap.machine.run (program.lower ⟨Sum.inr (), x, y, ⟨⟩⟩) h =
      .inr ((⟨.there .here, x⟩, [⟨.one, ()⟩]), h.set 0 ⟨.one, ()⟩) :=
  rfl

end Join

end Sonatina.Checks
