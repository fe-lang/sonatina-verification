import Sonatina.Sequent.Heap

/-!
# Principal cuts and routing with repeated types

The split witnesses distinguish inputs of the same type.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks

open Prelude Sonatina.Sequent Sonatina.Binding

variable {A : Ty Structural.Base}

namespace Exchange

abbrev Order (A : Ty Structural.Base) := Split [A] [A] [A, A]

def first (A : Ty Structural.Base) : Order A := .left (.right .nil)
def second (A : Ty Structural.Base) : Order A := .right (.left .nil)

def connect (A : Ty Structural.Base) : Split [A, A] [] [A, A] := .left (.left .nil)

def send (s : Order A) : Command Structural .pure [.tensor A A] [A, A] :=
  .cut (.pair .var s .var) (connect A) (.covar .here)

/-- The first split orders the inputs, the second orders the bound fields. -/
def program (w s : Order A) : Command Structural .pure [.tensor A A] [A, A] :=
  .cut (.pair .var w .var) (connect A) (.split (send s))

local infixr:65 " ∗ " => PRSA.Star

private def two (s : Order A) : Sub Structural [A, A] [A, A] :=
  ⟨Producer.var, s, Sub.identity [A]⟩

private def env (s : Order A) : Sub Structural [A, A] [A, A] :=
  let parts : ((Producer Structural A ∗ Producer Structural A) ∗ Sub Structural []) [A, A] :=
    ⟨⟨.var, s, .var⟩, connect A, Sub.identity []⟩
  parts.assoc

-- Share the single-input computation across both splits.
private theorem one (A : Ty Structural.Base) : Sub.divide (Split.left .nil) (Sub.identity (L := Structural) [A]) =
    ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ := rfl

private def outer (s : Order A) (d : (Sub Structural [A] ∗ Sub Structural []) [A]) :=
  PRSA.Star.assocLeft (P := Producer Structural A) ⟨.var, s, d⟩

private def inner (s : Order A) (d : (Sub Structural [A] ∗ Sub Structural []) [A]) :=
  (PRSA.Star.assocLeft (P := Producer Structural A) ⟨.var, s, d.comm⟩).comm

private theorem composed (s r : Order A) (e : env s = two s)
    (cutStep : outer s ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ =
      ⟨two s, connect A, Sub.identity []⟩)
    (pairStep : inner s ⟨Sub.identity [A], .left .nil, Sub.identity []⟩ =
      ⟨Sub.identity [A], r, Sub.identity [A]⟩) :
    (program s (second A)).reduce = send r :=
  let whole := (congrArg (Sub.divide (connect A)) e).trans
    ((congrArg (outer s) (one A)).trans cutStep)
  let fields := (congrArg (inner s) (one A)).trans pairStep
  let inside := fun d : (Sub Structural [A] ∗ Sub Structural [A]) [A, A] =>
    pair (A := A) (B := A) ⟨Producer.var.subst d.px, d.sep, Producer.var.subst d.qx⟩
  let k : Consumer Structural .pure (.tensor A A) [.tensor A A] [] := .covar .here
  let applyCut := fun d : (Sub Structural [A, A] ∗ Sub Structural []) [A, A] =>
    Command.cut ((Producer.pair .var (second A) .var).subst d.px) d.sep (k.subst d.qx)
  (congrArg applyCut whole).trans
    (congrArg (fun p => Command.cut p (connect A) k) (congrArg inside fields))

theorem once : (program (first A) (second A)).reduce = send (second A) :=
  composed (first A) (second A) rfl rfl rfl

theorem twice : (program (second A) (second A)).reduce = send (first A) :=
  composed (second A) (first A) rfl rfl rfl

abbrev Tag : Ty Structural.Base := .sum .one .one

private def sample : Env Structural [Tag, Tag] := ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩

theorem wrongOrder (h : (program (first Tag) (second Tag)).reduce.run sample =
    (send (first Tag)).run sample) : False :=
  let d := program (first Tag) (second Tag)
  let e : (Sum.inr () : Val Structural Tag) = Sum.inl () :=
    congrArg Prod.fst ((d.reduceSound sample).trans h)
  nomatch e

end Exchange

private def forward (A : Ty Structural.Base) : Command Structural .pure [A] [A] :=
  .cut .var (.left .nil) (.covar .here)

/-- Activate both sides of a cut, passing the input through μ and μ̃. -/
def activated (A : Ty Structural.Base) : Command Structural .pure [A] [A] :=
  .cut (.mu (forward A)) (.left .nil) (.muTilde (forward A))

theorem activatedRun (x : Val Structural A) : (activated A).run ⟨x, ⟨⟩⟩ = x := rfl

namespace Nested

abbrev Triple (A : Ty Structural.Base) := Ty.tensor A (.tensor A A)

private def sourcePair (A : Ty Structural.Base) : Producer Structural (.tensor A A) [A, A] :=
  .pair (.mu (forward A)) (Exchange.first A) (.mu (forward A))

private def route (A : Ty Structural.Base) : Split [A, A] [A] [A, A, A] := .left (.left (.right .nil))

/-- Split the outer pair into u and v, retaining z. Substitution passes
v under μ and u under μ̃ and a second split. -/
private def receive (A : Ty Structural.Base) : Consumer Structural .pure (.tensor A A) [Triple A] [A] :=
  let pairOfVars : Producer Structural (.tensor A A) [A, A] := .pair .var (Exchange.first A) .var
  -- Return (a,(b,u)) in the context a,b,u.
  let finish : Command Structural .pure [Triple A] [A, A, A] :=
    .cut (.pair .var (.left (.right (.right .nil))) pairOfVars)
      (.left (.left (.left .nil))) (.covar .here)
  -- ⟨(t,z) | split (a,b). finish⟩ in the context t,u,z.
  let body : Command Structural .pure [Triple A] [A, A, A] :=
    .cut pairOfVars (.left (.right (.left .nil))) (.split finish)
  .split (.cut (.mu (forward A)) (.right (.left (.right .nil))) (.muTilde body))

def program (A : Ty Structural.Base) : Command Structural .pure [Triple A] [A, A, A] :=
  .cut (sourcePair A) (route A) (receive A)

theorem run (x y z : Val Structural A) : (program A).run ⟨x, y, z, ⟨⟩⟩ = (y, z, x) := rfl

theorem runReduced (x y z : Val Structural A) : (program A).reduce.run ⟨x, y, z, ⟨⟩⟩ = (y, z, x) :=
  ((program A).reduceSound _).symm.trans (run x y z)

/-- One admission checks the first field, another the last, at the same input. -/
def fields (A : Ty Structural.Base) : Container.DepPoly (interaction Structural (Triple A) [A, A, A]) where
  Pre _ := Bool
  Post ρ first out := PLift (if first then out.1 = ρ.2.1 else out.2.2 = ρ.1)

-- The producer's contract mentions x and y alone. The consumer must handle
-- every pair satisfying it while retaining z.
private def ordered (A : Ty Structural.Base) : Container.DepPoly (interaction Structural (.tensor A A) [A, A]) where
  Pre _ := Unit
  Post ρ _ xy := PLift (xy = (ρ.1, ρ.2.1))

private def accepts (A : Ty Structural.Base) : (receive A).Accepts (route A) (ordered A) (fields A) :=
  fun _ first => ⟨(), fun _ same => by cases same.down; cases first <;> exact ⟨rfl⟩⟩

def verified (A : Ty Structural.Base) : Container.Evidence (fields A) (program A).run :=
  (sourcePair A).verifyCut (route A) (receive A)
    (P := ordered A) (S := fields A) (fun _ _ => ⟨rfl⟩) (accepts A)

open Exchange (Tag)

private def eitherOrder : Container.DepPoly (interaction Structural (.tensor Tag Tag) [Tag, Tag]) where
  Pre _ := Unit
  Post ρ _ xy := Sum (PLift (xy = (ρ.1, ρ.2.1))) (PLift (xy = (ρ.2.1, ρ.1)))

/-- The producer also meets this weaker contract. It lets the consumer
receive the tags in reverse order and deliver the wrong first field. -/
def tooWeak : Container.Evidence eitherOrder (sourcePair Tag).run ×
    PLift ((receive Tag).Accepts (route Tag) eitherOrder (fields Tag) → False) :=
  ⟨fun _ _ => .inl ⟨rfl⟩, ⟨fun accept =>
    let ρ : Env Structural [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inl (), ⟨⟩⟩
    let e : (Sum.inl () : Val Structural Tag) = Sum.inr () :=
      ((accept ρ true).decode (Sum.inr (), Sum.inl ()) (.inr ⟨rfl⟩)).down
    nomatch e⟩⟩

def reduced (A : Ty Structural.Base) : Container.Evidence (fields A) (program A).reduce.run :=
  (program A).reduceVerified (verified A)

theorem checked (x y z : Val Structural A) :
    let out := (program A).reduce.run ⟨x, y, z, ⟨⟩⟩
    (out.1 = y) ∧ (out.2.2 = x) :=
  ⟨(reduced A ⟨x, y, z, ⟨⟩⟩ true).down, (reduced A ⟨x, y, z, ⟨⟩⟩ false).down⟩

end Nested

/-- The chosen consumer receives the entire payload under the original split. -/
theorem selectArms {B R : Ty Structural.Base} {Γ Δ Θ : Ctx Structural.Base}
    (p : Producer Structural A Γ) (q : Producer Structural B Γ) (w : Split Γ Δ Θ)
    (l : Consumer Structural .pure A [R] Δ) (r : Consumer Structural .pure B [R] Δ) :
    ((Command.cut (.inl p) w (.caseSum l r)).reduce = .cut p w l) ∧
    ((Command.cut (.inr q) w (.caseSum l r)).reduce = .cut q w r) :=
  ⟨rfl, rfl⟩

/-- Discharging unit leaves both inputs of the surviving command in place. -/
theorem dropUnit {B R : Ty Structural.Base} (d : Command Structural .pure [R] [A, B]) :
    (Command.cut .unit (.right (.right .nil)) (.drop d)).reduce = d :=
  rfl

/-- Even when the payload type occurs several times, the cut delivers
to the exact occurrence selected by the covariable. -/
theorem cutRetainsExit {D : Ctx Structural.Base} (i : Elem A D) (x : Val Structural A) :
    (Command.cut .var (.left .nil) (.covar i) : Command Structural .pure D [A]).eval ⟨x, ⟨⟩⟩ =
      (⟨i, x⟩ : ExitVal Structural D) := rfl

/-- After substituting an arbitrary computation, publish one copy and
return the other. The request tree contains exactly one publication. -/
theorem dupComputed {X Y : Ty Unit} (p : Producer HeapSig Y [X]) (ρ : Env HeapSig [X]) :
    let d : Command HeapSig .eff [Y] [Y] :=
      .cut .var (.left .nil) (.dup
        (.perform HeapOp.publish .var (.left (.right .nil))
          (.drop (.cut .var (.left .nil) (.covar .here)))))
    let s : Sub HeapSig [Y] [X] := ⟨p, .left .nil, Sub.identity []⟩
    let v := p.run ρ
    Container.Free.Agreement ((d.subst s).eval ρ)
      (.request ⟨HeapOp.publish (A := Y), v⟩ (fun _ => .pure ⟨.here, v⟩)) := by
  intro d s v
  exact Container.Free.Agreement.symm (d.evalSubst s ρ)

namespace Join

private abbrev Tag : Ty HeapSig.Base := .sum .one .one

/-- Both arms forward the same payload. The right arm targets the second
outer exit, skipping the local handler and the first outer exit. -/
private def body : Command HeapSig .eff [Tag, Tag, Tag] [Key, Tag, Tag] :=
  .perform HeapOp.store (.pair .var (.left .nil) .unit) (.left (.right (.right .nil))) (.drop
    (.perform HeapOp.publish .unit (.right (.right .nil)) (.drop
      (.cut .var (.left (.right .nil)) (.caseSum
        (.drop (.cut .var (.left .nil) (.covar .here)))
        (.drop (.cut .var (.left .nil) (.covar (.there (.there .here))))))))))

/-- Store the received payload and publish the input retained by the join. -/
private def handler : Command HeapSig .eff [Tag, Tag] [Tag, Key, Tag] :=
  .perform HeapOp.store (.pair .var (.right (.left .nil)) .var) (.left (.left (.right .nil))) (.drop
    (.perform HeapOp.publish .var (.left .nil) (.drop (.cut (.inl .unit) .nil (.covar .here)))))

/-- Both stores use the same runtime key. The join retains one copy for the handler. -/
def program : Command HeapSig .eff [Tag, Tag] [Key, Tag, Tag, Tag] :=
  .cut .var (.left (.right (.right (.right .nil)))) (.dup
    (.join body (.left (.right (.left (.left (.right .nil))))) (.muTilde handler)))

theorem handles {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (x y : Val HeapSig Tag) :
    Heap.machine.run (program.lower ⟨k, Sum.inl (), x, y, ⟨⟩⟩) h =
      .inr ((⟨.here, Sum.inl ()⟩, [⟨.one, ()⟩, ⟨Tag, y⟩]), (h.set k ⟨.one, ()⟩).set k ⟨Tag, x⟩) := by
  let out : ExitVal HeapSig [Tag, Tag] × List Cell :=
    (⟨.here, Sum.inl ()⟩, [⟨.one, ()⟩, ⟨Tag, y⟩])
  let next := h.set k ⟨.one, ()⟩
  change Heap.afterStore (fun _ => .request (.store k ⟨Tag, x⟩) fun _ => .pure out) (h k) next = _
  rw [owns]
  change Heap.afterStore (fun _ => .pure out) (next k) (next.set k ⟨Tag, x⟩) = _
  rw [show next k = some ⟨.one, ()⟩ from PMap.set_same h k _]
  rfl

theorem bypasses {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (x y : Val HeapSig Tag) :
    Heap.machine.run (program.lower ⟨k, Sum.inr (), x, y, ⟨⟩⟩) h =
      .inr ((⟨.there .here, x⟩, [⟨.one, ()⟩]), h.set k ⟨.one, ()⟩) := by
  let out : ExitVal HeapSig [Tag, Tag] × List Cell := (⟨.there .here, x⟩, [⟨.one, ()⟩])
  change Heap.afterStore (fun _ => .pure out) (h k) (h.set k ⟨.one, ()⟩) = _
  rw [owns]
  rfl

/-- Publish once and jump straight to the second handler. -/
private def jump : Command HeapSig .eff [Tag, Tag, Tag] [Tag] :=
  .perform HeapOp.publish .unit (.right .nil)
    (.drop (.cut .var (.left .nil) (.covar (.there .here))))

private def save : Consumer HeapSig .eff Tag [Tag] [Key] :=
  .muTilde (.perform HeapOp.store (.pair .var (.right (.left .nil)) .var) (.left (.left .nil))
    (.drop (.cut (.inr .unit) .nil (.covar .here))))

def nested : Command HeapSig .eff [Tag] [Key, Tag, Key, Tag] :=
  .join (.join jump (.right (.left (.right .nil))) (.muTilde handler))
    (.left (.left (.right (.left .nil)))) save

/-- The first and last inputs belong to the skipped handler. The second
handler must receive the middle key even though both keys have type Key. -/
def packed : Command HeapSig .eff [Tag] [Key, Tag, Key, Tag] :=
  .join (jump.route Route.pack) (.right (.left (.right (.right .nil))))
    ((Consumer.muTilde handler).cascade (.left (.right (.left .nil))) save)

theorem reassociate (ρ : Env HeapSig [Key, Tag, Key, Tag]) :
    Agree HeapSig .eff (nested.eval ρ) (packed.eval ρ) :=
  jump.joinAssoc (.right (.left (.right .nil))) (.muTilde handler)
    (.left (.left (.right (.left .nil)))) save ρ

/-- Only the live key needs to exist. Executing the skipped handler would
trap on an absent key or append its retained tag to the publication log. -/
theorem directJump {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (unused : Nat) (x y : Val HeapSig Tag) :
    let ρ : Env HeapSig [Key, Tag, Key, Tag] := ⟨unused, x, k, y, ⟨⟩⟩
    let out : ExitVal HeapSig [Tag] × List Cell := (⟨.here, Sum.inr ()⟩, [⟨.one, ()⟩])
    Heap.machine.run (nested.lower ρ) h = .inr (out, h.set k ⟨Tag, x⟩) ∧
      Heap.machine.run (packed.lower ρ) h = .inr (out, h.set k ⟨Tag, x⟩) := by
  intro ρ out
  have run : Heap.afterStore (fun _ => .pure out) (h k) (h.set k ⟨Tag, x⟩) =
      .inr (out, h.set k ⟨Tag, x⟩) := by rw [owns]; rfl
  exact ⟨run, run⟩

end Join

end Sonatina.Checks
