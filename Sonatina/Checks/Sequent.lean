import Sonatina.Sequent.Heap

/-!
# Principal cuts and routing with repeated types

The cover witnesses distinguish inputs of the same type.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks

open Prelude Sonatina.Sequent Sonatina.Binding

variable {A : Ty Structural.Base}

namespace Exchange

abbrev Order (A : Ty Structural.Base) := Cover [A] [A] [A, A]

def first (A : Ty Structural.Base) : Order A := .left (.right .nil)
def second (A : Ty Structural.Base) : Order A := .right (.left .nil)

def connect (A : Ty Structural.Base) : Cover [A, A] [] [A, A] := .left (.left .nil)

def send (s : Order A) : Command Structural [.tensor A A] [A, A] :=
  .cut (.pair .var s .var) (connect A) (.covar .here)

/-- The first cover orders the inputs, the second orders the bound fields. -/
def program (w s : Order A) : Command Structural [.tensor A A] [A, A] :=
  .cut (.pair .var w .var) (connect A) (.split (send s))

local infixr:65 " ∗ " => PRSA.Star

private def two (s : Order A) : Sub Structural [A, A] [A, A] :=
  ⟨Producer.var, s, Sub.identity [A]⟩

private def env (s : Order A) : Sub Structural [A, A] [A, A] :=
  let parts : ((Producer Structural A ∗ Producer Structural A) ∗ Sub Structural []) [A, A] :=
    ⟨⟨.var, s, .var⟩, connect A, Sub.identity []⟩
  parts.assoc

-- Share the single-input computation across both splits.
private theorem one (A : Ty Structural.Base) : Sub.divide (Cover.left .nil) (Sub.identity (L := Structural) [A]) =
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
    (program s (second A)).reduce = .full (send r) :=
  let whole := (congrArg (Sub.divide (connect A)) e).trans
    ((congrArg (outer s) (one A)).trans cutStep)
  let fields := (congrArg (inner s) (one A)).trans pairStep
  let inside := fun d : (Sub Structural [A] ∗ Sub Structural [A]) [A, A] =>
    pair (A := A) (B := A) ⟨Producer.var.subst d.px, d.sep, Producer.var.subst d.qx⟩
  let k : Consumer Structural (.tensor A A) [.tensor A A] [] := .covar .here
  let applyCut := fun d : (Sub Structural [A, A] ∗ Sub Structural []) [A, A] =>
    Command.cut ((Producer.pair .var (second A) .var).subst d.px) d.sep (k.subst d.qx)
  congrArg Thinned.full ((congrArg applyCut whole).trans
    (congrArg (fun p => Command.cut p (connect A) k) (congrArg inside fields)))

theorem once : (program (first A) (second A)).reduce = .full (send (second A)) :=
  composed (first A) (second A) rfl rfl rfl

theorem twice : (program (second A) (second A)).reduce = .full (send (first A)) :=
  composed (second A) (first A) rfl rfl rfl

abbrev Tag : Ty Structural.Base := .sum .one .one

private def sample : Env Structural.valBase [Tag, Tag] := ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩

theorem wrongOrder (h : Structural.run (program (first Tag) (second Tag)).reduce.term sample =
    Structural.run (send (first Tag)) sample) : False :=
  let d := program (first Tag) (second Tag)
  let e : (Sum.inr () : Val Structural.valBase Tag) = Sum.inl () :=
    congrArg Prod.fst ((congrArg ExitVal.get (d.reduceSound Structural.model sample)).trans h)
  nomatch e

end Exchange

private def forward (A : Ty Structural.Base) : Command Structural [A] [A] :=
  .cut .var (.left .nil) (.covar .here)

/-- Bind the first command’s exit and activate its receiving command. -/
def activated (A : Ty Structural.Base) : Command Structural [A] [A] :=
  .join ((forward A).route (Route.head A [A])) (.left .nil) (.muTilde (forward A))

theorem activatedRun (x : Val Structural.valBase A) : Structural.run (activated A) ⟨x, ⟨⟩⟩ = x := rfl

namespace Nested

abbrev Triple (A : Ty Structural.Base) := Ty.tensor A (.tensor A A)

private def sourcePair (A : Ty Structural.Base) : Producer Structural (.tensor A A) [A, A] :=
  .pair .var (Exchange.first A) .var

private def route (A : Ty Structural.Base) : Cover [A, A] [A] [A, A, A] := .left (.left (.right .nil))

/-- Split the outer pair into u and v, retaining z. Substitution passes
v through a join and u under μ̃ and a second split. -/
private def receive (A : Ty Structural.Base) : Consumer Structural (.tensor A A) [Triple A] [A] :=
  let pairOfVars : Producer Structural (.tensor A A) [A, A] := .pair .var (Exchange.first A) .var
  -- Return (a,(b,u)) in the context a,b,u.
  let finish : Command Structural [Triple A] [A, A, A] :=
    .cut (.pair .var (.left (.right (.right .nil))) pairOfVars)
      (.left (.left (.left .nil))) (.covar .here)
  -- ⟨(t,z) | split (a,b). finish⟩ in the context t,u,z.
  let body : Command Structural [Triple A] [A, A, A] :=
    .cut pairOfVars (.left (.right (.left .nil))) (.split finish)
  .split (.join ((forward A).route (Route.head A [Triple A])) (.right (.left (.right .nil))) (.muTilde body))

def program (A : Ty Structural.Base) : Command Structural [Triple A] [A, A, A] :=
  .cut (sourcePair A) (route A) (receive A)

theorem run (x y z : Val Structural.valBase A) : Structural.run (program A) ⟨x, y, z, ⟨⟩⟩ = (y, z, x) := rfl

theorem runReduced (x y z : Val Structural.valBase A) : Structural.run (program A).reduce.term ⟨x, y, z, ⟨⟩⟩ = (y, z, x) :=
  (congrArg ExitVal.get ((program A).reduceSound Structural.model ⟨x, y, z, ⟨⟩⟩)).symm.trans (run x y z)

/-- One admission checks the first field, another the last, at the same input. -/
def fields (A : Ty Structural.Base) : Container.DepPoly (interaction Structural.valBase [Triple A] [A, A, A]) where
  Pre _ := Bool
  Post ρ first out := PLift (if first then out.get.1 = ρ.2.1 else out.get.2.2 = ρ.1)

-- The producer's contract mentions x and y alone. The consumer must handle
-- every pair satisfying it while retaining z.
private def ordered (A : Ty Structural.Base) : Container.DepPoly (valueInteraction Structural.valBase (.tensor A A) [A, A]) where
  Pre _ := Unit
  Post ρ _ xy := PLift (xy = (ρ.1, ρ.2.1))

private def accepts (A : Ty Structural.Base) :
    (receive A).Accepts Structural.valBase Structural.pureOp ((receive A).pureOf Structural.noEff)
      (route A) (ordered A) (fields A) :=
  fun _ first => ⟨(), fun _ same => by cases same.down; cases first <;> exact ⟨rfl⟩⟩

def verified (A : Ty Structural.Base) : Container.Evidence (fields A)
    (fun ρ => Command.runPure (L := Structural) Structural.valBase Structural.pureOp
      (program A) ((program A).pureOf Structural.noEff) ρ) :=
  Producer.verifyCut (L := Structural) (D := [Triple A]) Structural.valBase Structural.pureOp
    (sourcePair A) (route A) (receive A)
    ((receive A).pureOf Structural.noEff)
    (P := ordered A) (S := fields A) (fun _ _ => ⟨rfl⟩) (accepts A)

open Exchange (Tag)

private def eitherOrder : Container.DepPoly (valueInteraction Structural.valBase (.tensor Tag Tag) [Tag, Tag]) where
  Pre _ := Unit
  Post ρ _ xy := Sum (PLift (xy = (ρ.1, ρ.2.1))) (PLift (xy = (ρ.2.1, ρ.1)))

/-- The producer also meets this weaker contract. It lets the consumer
receive the tags in reverse order and deliver the wrong first field. -/
def tooWeak : Container.Evidence eitherOrder ((sourcePair Tag).evalVal Structural.valBase Structural.pureOp) ×
    PLift ((receive Tag).Accepts Structural.valBase Structural.pureOp
      ((receive Tag).pureOf Structural.noEff) (route Tag) eitherOrder (fields Tag) → False) :=
  ⟨fun _ _ => .inl ⟨rfl⟩, ⟨fun accept =>
    let ρ : Env Structural.valBase [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inl (), ⟨⟩⟩
    let e : (Sum.inl () : Val Structural.valBase Tag) = Sum.inr () :=
      ((accept ρ true).decode (Sum.inr (), Sum.inl ()) (.inr ⟨rfl⟩)).down
    nomatch e⟩⟩

def reduced (A : Ty Structural.Base) : Container.Evidence (fields A)
    (fun ρ => Command.runPure (L := Structural) Structural.valBase Structural.pureOp
      (program A).reduce.term ((program A).reduce.term.pureOf Structural.noEff) ρ) :=
  Command.reduceVerified (L := Structural) (S := fields A) Structural.valBase Structural.pureOp
    (program A) ((program A).pureOf Structural.noEff)
    ((program A).reduce.term.pureOf Structural.noEff) (verified A)

theorem checked (x y z : Val Structural.valBase A) :
    let out := Structural.run (program A).reduce.term ⟨x, y, z, ⟨⟩⟩
    (out.1 = y) ∧ (out.2.2 = x) :=
  ⟨(reduced A ⟨x, y, z, ⟨⟩⟩ true).down, (reduced A ⟨x, y, z, ⟨⟩⟩ false).down⟩

end Nested

/-- Select the arm and release its sibling's private occurrence, even
when both have exactly the same type. -/
theorem selectArms (A : Ty Structural.Base) :
    let l : Consumer Structural .one [A] [A] := .drop (forward A)
    let c : Consumer Structural (.sum .one .one) [A] [A, A] := .caseSum l (.left (.right .nil)) l
    let d : Command Structural [A] [A] := .cut .unit (.right .nil) l
    (Command.cut (.inl .unit) (.right (.right .nil)) c).reduce =
      ⟨[A], .keep (.skip .nil), d⟩ ∧
    (Command.cut (.inr .unit) (.right (.right .nil)) c).reduce =
      ⟨[A], .skip (.keep .nil), d⟩ :=
  ⟨rfl, rfl⟩

/-- Only the left arm shares its input with the handler. The right
arm reads the second occurrence and the handler still receives the first. -/
theorem distributeHandler (ρ : Env Structural.valBase [Exchange.Tag, A, A]) :
    let arm : Consumer Structural .one [A, A.tensor A] [A] :=
      .drop (.cut .var (.left .nil) (.covar .here))
    let k := Consumer.muTilde (Exchange.send (Exchange.first A))
    let d := Command.cut (.var (A := Exchange.Tag)) (.left (.right (.right .nil)))
      (.caseSum arm (.left (.right .nil)) arm)
    Structural.run (.join d (.left (.both (.left .nil))) k) ρ =
      Structural.run (.cut .var (.left (.right (.right .nil)))
        (.caseSum (arm.follow (.both .nil) k) (.both (.right .nil))
          (arm.follow (.right (.left .nil)) k))) ρ := by
  intro arm k d
  exact congrArg ExitVal.get (Command.joinCase Structural.model (.var (A := Exchange.Tag))
    (.left (.right (.right .nil))) arm (.left (.right .nil)) arm
    (.left (.both (.left .nil))) k ρ)

/-- Discarding a pair releases its private input but preserves the
occurrence shared with the body, even at the same type. -/
theorem dropShared (A : Ty Structural.Base) :
    let p := Producer.pair (L := Structural) .var (Exchange.first A) .var
    (Command.cut p (.left (.both .nil)) (.drop (forward A))).reduce =
      ⟨[A], .skip (.keep .nil), forward A⟩ := rfl

/-- Discharging unit leaves both inputs of the surviving command in place. -/
theorem dropUnit {B R : Ty Structural.Base} (d : Command Structural [R] [A, B]) :
    (Command.cut .unit (.right (.right .nil)) (.drop d)).reduce = .full d :=
  rfl

/-- Even when the payload type occurs several times, the cut delivers
to the exact occurrence selected by the covariable. -/
theorem cutRetainsExit {D : Ctx Structural.Base} (i : Elem A D) (x : Val Structural.valBase A) :
    (Command.cut .var (.left .nil) (.covar i) : Command Structural D [A]).eval Structural.model.toModel ⟨x, ⟨⟩⟩ =
      ExitVal.inject i x := rfl

/-- After substituting an arbitrary computation, publish one copy and
return the other. The request tree contains exactly one publication. -/
theorem sharedComputed {X Y : Ty Unit} (p : Producer HeapSig Y [X]) (ρ : Env HeapVal [X]) :
    let d : Command HeapSig [Y] [Y] :=
      .cut .var (.left .nil) (.muTilde
        (.perform HeapEff.publish .var (.both .nil)
          (.drop (.cut .var (.left .nil) (.covar .here)))))
    let s : Sub HeapSig [Y] [X] := ⟨p, .left .nil, Sub.identity []⟩
    let v := p.eval HeapModel.toModel ρ
    Container.Free.Agreement ((d.subst s).eval HeapModel.toModel ρ)
      (.request ⟨HeapEff.publish (A := Y), v⟩ (fun _ => .pure (Sum.inl v))) := by
  intro d s v
  exact Container.Free.Agreement.symm (d.evalSubst HeapModel s ρ)

namespace Join

private abbrev Tag : Ty HeapSig.Base := .sum .one .one

/-- Both arms forward the same payload. The right arm targets the second
outer exit, skipping the local handler and the first outer exit. -/
private def body : Command HeapSig [Tag, Tag, Tag] [Key, Tag, Tag] :=
  .perform HeapEff.store (.pair .var (.left .nil) .unit) (.left (.right (.right .nil))) (.drop
    (.perform HeapEff.publish .unit (.right (.right .nil)) (.drop
      (.cut .var (.left (.right .nil)) (.caseSum
        (.drop (.cut .var (.left .nil) (.covar .here)))
        (.diag _) (.drop (.cut .var (.left .nil) (.covar (.there (.there .here))))))))))

/-- Store the received payload and publish the input retained by the join. -/
private def handler : Command HeapSig [Tag, Tag] [Tag, Key, Tag] :=
  .perform HeapEff.store (.pair .var (.right (.left .nil)) .var) (.left (.left (.right .nil))) (.drop
    (.perform HeapEff.publish .var (.left .nil) (.drop (.cut (.inl .unit) .nil (.covar .here)))))

/-- Both stores use the same runtime key. The join shares this occurrence with the handler. -/
def program : Command HeapSig [Tag, Tag] [Key, Tag, Tag, Tag] :=
  .join body (.both (.left (.left (.right .nil)))) (.muTilde handler)

theorem handles {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (x y : Val HeapVal Tag) :
    Heap.machine.run (program.lower ⟨k, Sum.inl (), x, y, ⟨⟩⟩) h =
      .inr ((Sum.inl (Sum.inl ()), [⟨.one, ()⟩, ⟨Tag, y⟩]), (h.set k ⟨.one, ()⟩).set k ⟨Tag, x⟩) := by
  let out : ExitVal HeapVal [Tag, Tag] × List Cell :=
    (Sum.inl (Sum.inl ()), [⟨.one, ()⟩, ⟨Tag, y⟩])
  let next := h.set k ⟨.one, ()⟩
  change Heap.afterStore (fun _ => .request (.store k ⟨Tag, x⟩) fun _ => .pure out) (h k) next = _
  rw [owns]
  change Heap.afterStore (fun _ => .pure out) (next k) (next.set k ⟨Tag, x⟩) = _
  rw [show next k = some ⟨.one, ()⟩ from PMap.set_same h k _]
  rfl

theorem bypasses {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (x y : Val HeapVal Tag) :
    Heap.machine.run (program.lower ⟨k, Sum.inr (), x, y, ⟨⟩⟩) h =
      .inr ((Sum.inr (Sum.inl x), [⟨.one, ()⟩]), h.set k ⟨.one, ()⟩) := by
  let out : ExitVal HeapVal [Tag, Tag] × List Cell := (Sum.inr (Sum.inl x), [⟨.one, ()⟩])
  change Heap.afterStore (fun _ => .pure out) (h k) (h.set k ⟨.one, ()⟩) = _
  rw [owns]
  rfl

/-- Publish once and jump straight to the second handler. -/
private def jump : Command HeapSig [Tag, Tag, Tag] [Tag] :=
  .perform HeapEff.publish .unit (.right .nil)
    (.drop (.cut .var (.left .nil) (.covar (.there .here))))

private def save : Consumer HeapSig Tag [Tag] [Key] :=
  .muTilde (.perform HeapEff.store (.pair .var (.right (.left .nil)) .var) (.left (.left .nil))
    (.drop (.cut (.inr .unit) .nil (.covar .here))))

def nested : Command HeapSig [Tag] [Key, Tag, Key, Tag] :=
  .join (.join jump (.right (.left (.right .nil))) (.muTilde handler))
    (.left (.left (.right (.left .nil)))) save

/-- The first and last inputs belong to the skipped handler. The second
handler must receive the middle key even though both keys have type Key. -/
def packed : Command HeapSig [Tag] [Key, Tag, Key, Tag] :=
  .join (jump.route Route.pack) (.right (.left (.right (.right .nil))))
    ((Consumer.muTilde handler).cascade (.left (.right (.left .nil))) save)

theorem reassociate (ρ : Env HeapVal [Key, Tag, Key, Tag]) :
    HeapModel.Rel (nested.eval HeapModel.toModel ρ) (packed.eval HeapModel.toModel ρ) :=
  jump.joinAssoc HeapModel (.right (.left (.right .nil))) (.muTilde handler)
    (.left (.left (.right (.left .nil)))) save ρ

/-- Only the live key needs to exist. Executing the skipped handler would
trap on an absent key or append its retained tag to the publication log. -/
theorem directJump {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (unused : Nat) (x y : Val HeapVal Tag) :
    let ρ : Env HeapVal [Key, Tag, Key, Tag] := ⟨unused, x, k, y, ⟨⟩⟩
    let out : ExitVal HeapVal [Tag] × List Cell := (Sum.inl (Sum.inr ()), [⟨.one, ()⟩])
    Heap.machine.run (nested.lower ρ) h = .inr (out, h.set k ⟨Tag, x⟩) ∧
      Heap.machine.run (packed.lower ρ) h = .inr (out, h.set k ⟨Tag, x⟩) := by
  intro ρ out
  have run : Heap.afterStore (fun _ => .pure out) (h k) (h.set k ⟨Tag, x⟩) =
      .inr (out, h.set k ⟨Tag, x⟩) := by rw [owns]; rfl
  have same : Heap.machine.run (nested.lower ρ) h = Heap.machine.run (packed.lower ρ) h :=
    Container.Machine.runCongr (Command.lowerAgreement (reassociate ρ)) (fun _ => rfl) h
  exact ⟨run, same.symm.trans run⟩

end Join

end Sonatina.Checks

namespace Sonatina.Checks
open Prelude Sonatina.Binding Sonatina.Sequent

namespace Sharing56

/- Alan C. Lawrence, Optimizing Compilation with the Value State Dependence Graph
(UCAM-CL-TR-705, 2007), Fig. 5.6. The symbols need no algebraic laws. -/
variable {L : Sig} {T : Ty L.Base} (f g g' h : L.Pure T T)

private abbrev Flag (L : Sig) : Ty L.Base := .sum .one .one

private def full : Consumer L .one [T] [T] :=
  .drop (.cut (.prim f (.prim g (.prim h .var))) (.left .nil) (.covar .here))

def unshared : Command L [T] [T, Flag L] :=
  .cut .var (.right (.left .nil)) (.caseSum (full f g h) (.diag _) (full f g' h))

private def arm : Consumer L .one [T, T] [T] :=
  .drop (.cut (.prim g .var) (.left .nil) (.covar .here))

private def finish : Consumer L T [T] [] :=
  .muTilde (.cut (.prim f .var) (.left .nil) (.covar .here))

/-- One evaluation of h feeds the case. Both arms resume at the same f. -/
def shared : Command L [T] [T, Flag L] :=
  .join (.cut (.prim h .var) (.left (.right .nil))
    (.muTilde (.cut .var (.right (.left .nil)) (.caseSum (arm g) (.diag _) (arm g')))))
    (.left (.left .nil)) (finish f)

private def middle : Consumer L .one [T, T] [T] :=
  (arm g).sinkPure (.prim h .var) (.left .nil)

theorem figure56 (M : LawfulModel L) (ρ : Env M.ValBase [T, Flag L]) :
    M.Rel ((unshared f g g' h).eval M.toModel ρ) ((shared f g g' h).eval M.toModel ρ) := by
  have tail := Command.factorJoin M (.var (A := Flag L)) (.right (.left .nil))
    (middle g h) (middle g' h) (.left .nil) (finish f) ρ
  refine M.trans ?_ (M.trans tail ?_)
  · rcases ρ with ⟨x, (flag | flag), _⟩
    · exact Command.tailPeel M f (.prim g (.prim h .var)) (.left .nil)
        (.covar (.here (xs := []))) ⟨x, ⟨⟩⟩
    · exact Command.tailPeel M f (.prim g' (.prim h .var)) (.left .nil)
        (.covar (.here (xs := []))) ⟨x, ⟨⟩⟩
  · exact M.bindCongr (M.symm (Command.cutCase M (.prim h .var) (.left (.right .nil))
      .var (.left .nil) (arm g) (arm g') ρ)) (fun _ => M.refl _)

end Sharing56

namespace Regions

private abbrev Word : Ty Unit := .base ()

private inductive Exchange : Ty Unit → Ty Unit → Type where
  | left : Exchange Word Word
  | right : Exchange Word Word

private inductive Arithmetic : Ty Unit → Ty Unit → Type where
  | succ : Arithmetic Word Word
  | twice : Arithmetic Word Word

private abbrev L : Sig := ⟨Unit, Arithmetic, Exchange⟩
private abbrev State := Nat × Nat
private abbrev V : Unit → Type := fun _ => Nat

private def exchange {A B : Ty Unit} {X : Type} (op : Exchange A B) :
    Val V A → (Val V B → State → X × State) → State → X × State :=
  match op with
  | .left => fun x k s => k s.1 (x, s.2)
  | .right => fun x k s => k s.2 (s.1, x)

private def M : LawfulModel L where
  ValBase := V
  pureOp op := by
    cases op
    · exact Nat.succ
    · exact fun n : Nat => n + n
  Comp X := State → X × State
  ret x s := (x, s)
  bind x k s := k (x s).1 (x s).2
  effOp := exchange
  Rel x y := ∀ s, x s = y s
  refl _ _ := rfl
  symm h s := (h s).symm
  trans h i s := (h s).trans (i s)
  bindCongr h i s := by dsimp only; rw [h s]; exact i _ _
  retBind _ _ _ := rfl
  bindRet _ _ := rfl
  bindAssoc _ _ _ _ := rfl
  effOpCongr op _ _ _ h s := by cases op <;> exact h _ _
  effOpBind op _ _ _ _ := by cases op <;> rfl

/-- The two paths compute different answers on positive inputs. -/
theorem arithmetic (x : Nat) (s : State) :
    let d := Sharing56.shared (L := L) (T := Word)
      Arithmetic.succ Arithmetic.succ Arithmetic.twice Arithmetic.succ
    d.eval M.toModel ⟨x, .inl ⟨⟩, ⟨⟩⟩ s = (.inl (x + 3), s) ∧
    d.eval M.toModel ⟨x, .inr ⟨⟩, ⟨⟩⟩ s = (.inl ((x + 1) + (x + 1) + 1), s) :=
  let h := Sharing56.figure56 (L := L) (T := Word)
    Arithmetic.succ Arithmetic.succ Arithmetic.twice Arithmetic.succ M
  ⟨(h ⟨x, .inl ⟨⟩, ⟨⟩⟩ s).symm, (h ⟨x, .inr ⟨⟩, ⟨⟩⟩ s).symm⟩

private theorem disjoint (x y : Nat) : M.Commutes Exchange.left x Exchange.right y :=
  fun _ _ => rfl

/-- Two writes to the same location are distinguishable even if both
returned values are ignored. -/
theorem alias : ¬ M.Commutes Exchange.left (0 : Nat) Exchange.left (1 : Nat) := by
  intro h
  have bad := h (fun _ _ => M.ret ()) ((0, 0) : State)
  exact Nat.noConfusion (congrArg (fun z => z.2.1) bad)

/-- Swapping disjoint cells still changes the first request in the free model. -/
theorem traceOrder (x y : Nat) :
    ¬ (LawfulModel.free L V M.pureOp).Commutes Exchange.left x Exchange.right y := by
  intro comm
  let tag : Request L V → Bool
    | ⟨Exchange.left, _⟩ => false
    | ⟨Exchange.right, _⟩ => true
  have h := comm (X := Unit) (fun _ _ => .pure ())
  have same := Container.Free.Agreement.reqShape (C := Eff L V) h
  exact Bool.noConfusion (congrArg tag same)

private abbrev Pair := Word.tensor Word
private abbrev Tag := Word.sum Word
private abbrev Exits := [Pair, Pair, Pair, Pair]

private def fields (i : Elem Pair Exits) : Consumer L Word Exits [Word] :=
  .muTilde (.cut (.pair .var (.right (.left .nil)) .var) (.left (.left .nil)) (.covar i))

private def byRow : Command L Exits [Tag, Tag] :=
  .cut .var (.left (.right .nil)) (.caseSum
    (.muTilde (.cut .var (.right (.left .nil)) (.caseSum
      (fields .here) (.diag _) (fields (.there .here)))))
    (.diag _) (.muTilde (.cut .var (.right (.left .nil)) (.caseSum
      (fields (.there (.there .here))) (.diag _) (fields (.there (.there (.there .here))))))))

private def byColumn : Command L Exits [Tag, Tag] :=
  .cut .var (.right (.left .nil)) (.caseSum
    (.muTilde (.cut .var (.right (.left .nil)) (.caseSum
      (fields .here).turn (.diag _) (fields (.there (.there .here))).turn)))
    (.diag _) (.muTilde (.cut .var (.right (.left .nil)) (.caseSum
      (fields (.there .here)).turn (.diag _) (fields (.there (.there (.there .here)))).turn))))

/-- Four distinct exits distinguish both decisions. Each returns the row
payload first, including when the column is tested first. -/
theorem gamma (x y : Nat ⊕ Nat) (s : State) :
    byRow.eval M.toModel ⟨x, y, ⟨⟩⟩ s = byColumn.eval M.toModel ⟨x, y, ⟨⟩⟩ s :=
  Command.caseComm M .var (.left (.right .nil)) .var (.left .nil)
    (fields .here) (fields (.there .here)) (fields (.there (.there .here)))
    (fields (.there (.there (.there .here)))) ⟨x, y, ⟨⟩⟩ s

private def row (l r : Consumer L Word Exits [Word]) : Consumer L Word Exits [Tag] :=
  .muTilde (.cut .var (.right (.left .nil)) (.caseSum l (.both .nil) r))

/-- Both discriminants may read the same input. -/
theorem sameTest (x : Nat ⊕ Nat) (s : State) :
    let a := fields .here
    let b := fields (.there .here)
    (Command.cut .var (.both .nil) (.caseSum (row a b) (.both .nil) (row a b))).eval
      M.toModel ⟨x, ⟨⟩⟩ s =
    (Command.cut .var (.both .nil) (.caseSum (row a.turn a.turn) (.both .nil)
      (row b.turn b.turn))).eval M.toModel ⟨x, ⟨⟩⟩ s := by
  intro a b
  exact Command.caseComm M .var (.both .nil) .var (.left .nil)
    a b a b ⟨x, ⟨⟩⟩ s

private def keep : Command L [Word] [Word] := .cut .var (.left .nil) (.covar .here)

private def changeLeft : Command L [Word] [Word] :=
  .perform Exchange.left .var (.left .nil) (.covar .here)

private def incr : Producer L Word [Word] := .prim Arithmetic.succ .var

theorem discard (x y : Nat) (s : State) :
    (Command.cut incr (.left (.right .nil)) (.drop keep)).eval M.toModel ⟨x, y, ⟨⟩⟩ s =
      (.inl y, s) :=
  Command.cutDrop M incr (.left (.right .nil)) keep ⟨x, y, ⟨⟩⟩ s

/-- Entering the handler would overwrite the left region. -/
theorem bypass (x y : Nat) (s : State) :
    (Command.join (.cut .var (.left .nil) (.covar (.there .here))) (.left (.right .nil))
      (.drop (A := Word) changeLeft)).eval M.toModel ⟨x, y, ⟨⟩⟩ s = (.inl x, s) :=
  Command.joinBypass M .var .here (.left .nil) (.left (.right .nil))
    (.drop (A := Word) changeLeft) ⟨x, y, ⟨⟩⟩ s

theorem peel (x : Nat) (s : State) :
    (changeLeft.subst ⟨incr, .left .nil, Sub.identity (L := L) []⟩).eval M.toModel ⟨x, ⟨⟩⟩ s =
      (.inl s.1, x + 1, s.2) :=
  Command.anfPeel M incr (.left .nil) changeLeft ⟨x, ⟨⟩⟩ s

private def results : Command L [Pair] [Word, Word] :=
  .cut (.pair .var (.right (.left .nil)) .var) (.left (.left .nil)) (.covar .here)

private def reordered : Command L [Pair] [Word, Word] :=
  .perform Exchange.right .var (.right (.left .nil)) (.muTilde
    (.perform Exchange.left .var (.right (.left .nil))
      (.muTilde (results.subst (Sub.swapTop (L := L) Word Word [])))))

/-- Issue the right exchange first, return the two old values left to
right, and install both new values in the correct regions. -/
theorem schedule (x y : Nat) (s : State) :
    reordered.eval M.toModel ⟨x, y, ⟨⟩⟩ s = (.inl s, x, y) :=
  Eq.symm (Command.performComm M Exchange.left .var (.left (.right .nil))
    Exchange.right .var (.left .nil) results ⟨x, y, ⟨⟩⟩ (disjoint x y) s)

private def bindLeft (p : Producer L Word [Word]) : Command L [Word, Word] [Word] :=
  .cut p (.left .nil) (.muTilde (.perform Exchange.left .var (.left .nil)
    (.covar (.there .here))))

private def unpack (p : Producer L Word [Word]) : Command L [Pair] [Word, Word] :=
  .cut (.pair p (.left (.right .nil)) .var) (.left (.left .nil)) (.split results)

/-- The principal strategy retains primitive trees at both binders. -/
theorem guarded :
    (bindLeft incr).reduce = .full (bindLeft incr) ∧ (unpack incr).reduce = .full (unpack incr) ∧
    (bindLeft .var).reduce = .full (.perform Exchange.left .var (.left .nil) (.covar (.there .here))) ∧
    (unpack .var).reduce = .full results := ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit substitution would copy the successor into both fields.
Guarded reduction retains the cut so that it executes only once. -/
theorem sharedCost :
    let p : Producer L Pair [Word] := .pair .var (.both .nil) .var
    let t : Sub L [Word] [Word] := ⟨incr, .left .nil, Sub.identity []⟩
    let d : Command L [Pair] [Word] :=
      .cut incr (.left .nil) (.muTilde (.cut p (.left .nil) (.covar .here)))
    t.primCount = 1 ∧ p.substCost t = 2 ∧ (p.subst t).primCount = 2 ∧ d.reduce = .full d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A computed expression can be pure without being a structural value.
Pairing two such expressions increases pressure by one abstract slot. -/
theorem pressure :
    let p := Producer.pair incr (.left (.right .nil)) incr
    p.stackDepth = 2 ∧ p.primCount = 2 ∧ p.isVal = false ∧
    @decide _ (unpack incr).decidePure = true ∧ @decide _ (bindLeft incr).decidePure = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- One primitive feeds both an exchange and the second exit. -/
private def storeAndReturn : Command L [Word, Word] [Word] :=
  .cut .var (.left .nil) (.muTilde
    (.perform Exchange.left .var (.both .nil)
      (.drop (.cut .var (.left .nil) (.covar (.there .here))))))

theorem substitutePrimitive (x : Nat) (s : State) :
    let sub : Sub L [Word] [Word] := ⟨incr, .left .nil, Sub.identity []⟩
    let d := storeAndReturn.subst sub
    d.eval M.toModel ⟨x, ⟨⟩⟩ s = (.inr (.inl (x + 1)), x + 1, s.2) := by
  intro sub _
  exact (storeAndReturn.evalSubst M sub ⟨x, ⟨⟩⟩ s).symm

theorem reduceEffect (x : Nat) (s : State) :
    (bindLeft .var).reduce.term.eval M.toModel ⟨x, ⟨⟩⟩ s = (.inr (.inl s.1), x, s.2) :=
  ((bindLeft .var).reduceSound M ⟨x, ⟨⟩⟩ s).symm

/-- Fold the unquotiented request tree into state passing. -/
theorem fold (x y : Nat) (s : State) :
    M.fold (reordered.eval (Model.free L V M.pureOp) ⟨x, y, ⟨⟩⟩) s = (.inl s, x, y) :=
  (reordered.evalFold M ⟨x, y, ⟨⟩⟩ s).trans (schedule x y s)

end Regions

end Sonatina.Checks

namespace Sonatina.Checks.IndexedJoin
open Sonatina.Sequent Sonatina.Binding Prelude

/- Each reply adds a fresh occurrence to the retained context. The
second issue must use the index reached by the first reply. -/
private abbrev K : Ty Unit := .base ()
private inductive Tick : Ty Unit → Ty Unit → Type where
  | tick : Tick K K
private abbrev L : Sig := ⟨Unit, fun _ _ => Empty, Tick⟩
private abbrev V : Unit → Type := fun _ => Nat
private abbrev R := Ctx Unit

private def P : PRSA.Poly R where
  Pre _ := Nat
  Post _ _ _ := Nat

private def issue : {A B : Ty Unit} → Tick A B → Val V A → (t : R) → P.Free (fun _ => Val V B) t
  | _, _, .tick, x, t => .impure x (PRSA.idLeft t) (fun _ y => .pure y)

private def provider : Container.Section (Container.sigma P.signature) :=
  fun ⟨_, s⟩ =>
    ⟨Ty.one :: s.frame, { received := [Ty.one], split := Cover.right (Cover.allRight s.frame).flip,
                          value := Nat.succ s.cmd }⟩

private def m := LawfulModel.ofPRSA P L V (fun op => nomatch op) issue

private def d : Command L [K] [K] :=
  .join (.perform Tick.tick .var (.left .nil) (.covar .here)) (.left .nil)
    (.muTilde (.perform Tick.tick .var (.left .nil) (.covar .here)))

theorem actual (x : Nat) (t : R) :
    (d.eval m.toModel ⟨x, ⟨⟩⟩ t).run provider = ⟨.one :: .one :: t, Sum.inl (x + 2)⟩ := rfl

theorem folds (x : Nat) (t : R) :
    (m.fold (d.eval (Model.free L V m.pureOp) ⟨x, ⟨⟩⟩) t).run provider =
    ⟨.one :: .one :: t, Sum.inl (x + 2)⟩ :=
  ((d.evalFold m ⟨x, ⟨⟩⟩ t).run (Homotopy.refl provider)).trans (actual x t)

end Sonatina.Checks.IndexedJoin
