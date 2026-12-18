import Sonatina.Checks.LoopFrame
import Sonatina.Sequent.Heap
import Sonatina.Checks.Iteration

/-!
# Principal cuts and routing with repeated types

The cover witnesses distinguish inputs of the same type.
-/

set_option autoImplicit false
namespace Sonatina.Checks

open Prelude Sonatina.Sequent Sonatina.Binding

variable {A : Ty Structural.Base}

namespace Exchange

abbrev Order (A : Ty Structural.Base) := Cover [A] [A] [A, A]

def first (A : Ty Structural.Base) : Order A := .left (.right .nil)
def second (A : Ty Structural.Base) : Order A := .right (.left .nil)

def connect (A : Ty Structural.Base) : Cover [A, A] [] [A, A] := .left (.left .nil)

def send (s : Order A) : Command Structural [A, A] [.tensor A A] :=
  .cut (.pair .var s .var) (connect A) .covar

/-- The first cover orders the inputs, the second orders the bound fields. -/
def program (w s : Order A) : Command Structural [A, A] [.tensor A A] :=
  .cut (.pair .var w .var) (connect A) (.splitBoth (send s))

/-- Two active images can select either occurrence of the same type. -/
private def input (i j : Thin [A] [A,A]) : HSub Structural [A,A] [A,A] :=
  ⟨[], [A,A], .right (.right .nil), .skip (.skip .nil), ⟨⟨_, i, .var⟩, ⟨_, j, .var⟩, ⟨⟩⟩⟩

private theorem exchangeImages (i j : Thin [A] [A,A]) :
    hsubC (send (second A)) (input i j) =
      let v := j.coprod i
      let a := v.2.1.coprod (.skip (.skip .nil))
      ⟨_, a.2.1, .cut (.pair .var v.2.2 .var) a.2.2 .covar⟩ := by
  simp only [send, input, connect, second, hsubC, hsubP, hsubK, HSub.guard, HSub.passive?,
    HSub.restrict, HSub.var, Cover.thinLeft, Cover.thinRight, Thin.comp, Thin.select,
    Split.right, Split.nil, Cover.left, Cover.right, Cover.nil, restrictSplit]
  rfl

theorem once : (program (first A) (second A)).reduce = .full (send (second A)) :=
  congrArg BiThinned.ofInputs <| (exchangeImages (.keep (.skip .nil)) (.skip (.keep .nil))).trans rfl

theorem twice : (program (second A) (second A)).reduce = .full (send (first A)) :=
  congrArg BiThinned.ofInputs <| (exchangeImages (.skip (.keep .nil)) (.keep (.skip .nil))).trans rfl

abbrev Tag : Ty Structural.Base := .sum .one .one

/-- Reordering exits keeps each projection a bare covariable. -/
theorem permuteBranches :
    let k : Consumer Structural Tag [] [.one,.one] :=
      .caseSum .covar .nil (first _) .covar
    k.permute .nil .swap = .caseSum .covar .nil (second _) .covar := (rfl)

theorem permutePair :
    (send (first A)).permuteInputs .swap = send (second A) := (rfl)

private def sample : Env Structural.valBase [Tag, Tag] := ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩

theorem wrongOrder (h : Structural.run (program (first Tag) (second Tag)).reduce.term trivial sample =
    Structural.run (send (first Tag)) trivial sample) : False :=
  let e : (Sum.inr () : Val Structural.valBase Tag) = Sum.inl () := congrArg Prod.fst h
  nomatch e

end Exchange

private def forward (A : Ty Structural.Base) : Command Structural [A] [A] :=
  .cut .var (.left .nil) .covar

/-- Bind the first command’s exit and activate its receiving command. -/
def activated (A : Ty Structural.Base) : Command Structural [A] [A] :=
  .join (forward A) (.left .nil) (.right .nil) (.muTilde (forward A))

theorem activatedRun (x : Val Structural.valBase A) : Structural.run (activated A) ⟨trivial, trivial⟩ ⟨x, ⟨⟩⟩ = x := rfl

namespace Nested

abbrev Triple (A : Ty Structural.Base) := Ty.tensor A (.tensor A A)

private def sourcePair (A : Ty Structural.Base) : Producer Structural (.tensor A A) [A, A] :=
  .pair .var (Exchange.first A) .var

private def route (A : Ty Structural.Base) : Cover [A, A] [A] [A, A, A] := .left (.left (.right .nil))

/-- Split the outer pair into u and v, retaining z. Substitution passes
v through a join and u under μ̃ and a second split. -/
private def receive (A : Ty Structural.Base) : Consumer Structural (.tensor A A) [A] [Triple A] :=
  let pairOfVars : Producer Structural (.tensor A A) [A, A] := .pair .var (Exchange.first A) .var
  -- Return (a,(b,u)) in the context a,b,u.
  let finish : Command Structural [A, A, A] [Triple A] :=
    .cut (.pair .var (.left (.right (.right .nil))) pairOfVars)
      (.left (.left (.left .nil))) .covar
  -- ⟨(t,z) | split (a,b). finish⟩ in the context t,u,z.
  let body : Command Structural [A, A, A] [Triple A] :=
    .cut pairOfVars (.left (.right (.left .nil))) (.splitBoth finish)
  .splitBoth (.join (forward A) (.right (.left (.right .nil))) (.right .nil) (.muTilde body))

def program (A : Ty Structural.Base) : Command Structural [A, A, A] [Triple A] :=
  .cut (sourcePair A) (route A) (receive A)

theorem run (x y z : Val Structural.valBase A) : Structural.run (program A) ⟨trivial, trivial⟩ ⟨x, y, z, ⟨⟩⟩ = (y, z, x) := rfl

private def result (A : Ty Structural.Base) :=
  (program A).runReduced Structural.valBase Structural.pureOp ⟨trivial, trivial⟩

theorem runReduced (x y z : Val Structural.valBase A) :
    (result A ⟨x, y, z, ⟨⟩⟩).get = (y, z, x) := by
  let ρ : Env Structural.valBase [A,A,A] := ⟨x,y,z,⟨⟩⟩
  have e := (program A).reduceRunPure Structural.valBase Structural.pureOp
    ⟨trivial,trivial⟩ ρ
  exact (congrArg ExitVal.get e).symm.trans (run x y z)

/-- One admission checks the first field, another the last, at the same input. -/
def fields (A : Ty Structural.Base) : Container.DepPoly (interaction Structural.valBase [A, A, A] [Triple A]) where
  Pre _ := Bool
  Post ρ first out := PLift (if first then out.get.1 = ρ.2.1 else out.get.2.2 = ρ.1)

-- The producer's contract mentions x and y alone. The consumer must handle
-- every pair satisfying it while retaining z.
private def ordered (A : Ty Structural.Base) : Container.DepPoly (valueInteraction Structural.valBase (.tensor A A) [A, A]) where
  Pre _ := Unit
  Post ρ _ xy := PLift (xy = (ρ.1, ρ.2.1))

private def accepts (A : Ty Structural.Base) :
    (receive A).Accepts Structural.valBase Structural.pureOp ((receive A).straightOf Structural.noEff ⟨trivial, trivial⟩)
      (route A) (ordered A) (fields A) :=
  fun _ first => ⟨(), fun _ same => by cases same.down; cases first <;> exact ⟨rfl⟩⟩

def verified (A : Ty Structural.Base) : Container.Evidence (fields A)
    (fun ρ => Command.runPure (L := Structural) Structural.valBase Structural.pureOp
      (program A) ((program A).straightOf Structural.noEff ⟨trivial, trivial⟩) ρ) :=
  Producer.verifyCut (L := Structural) (Δ := [Triple A]) Structural.valBase Structural.pureOp
    (sourcePair A) (route A) (receive A)
    ((receive A).straightOf Structural.noEff ⟨trivial, trivial⟩)
    (P := ordered A) (S := fields A) (fun _ _ => ⟨rfl⟩) (accepts A)

open Exchange (Tag)

private def eitherOrder : Container.DepPoly (valueInteraction Structural.valBase (.tensor Tag Tag) [Tag, Tag]) where
  Pre _ := Unit
  Post ρ _ xy := Sum (PLift (xy = (ρ.1, ρ.2.1))) (PLift (xy = (ρ.2.1, ρ.1)))

/-- The producer also meets this weaker contract. It lets the consumer
receive the tags in reverse order and deliver the wrong first field. -/
def tooWeak : Container.Evidence eitherOrder ((sourcePair Tag).evalVal Structural.valBase Structural.pureOp) ×
    PLift ((receive Tag).Accepts Structural.valBase Structural.pureOp
      ((receive Tag).straightOf Structural.noEff ⟨trivial, trivial⟩) (route Tag) eitherOrder (fields Tag) → False) :=
  ⟨fun _ _ => .inl ⟨rfl⟩, ⟨fun accept =>
    let ρ : Env Structural.valBase [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inl (), ⟨⟩⟩
    let e : (Sum.inl () : Val Structural.valBase Tag) = Sum.inr () :=
      ((accept ρ true).decode (Sum.inr (), Sum.inl ()) (.inr ⟨rfl⟩)).down
    nomatch e⟩⟩

def reduced (A : Ty Structural.Base) : Container.Evidence (fields A) (result A) :=
  Command.reduceVerified (L := Structural) (S := fields A) Structural.valBase Structural.pureOp
    (program A) ((program A).straightOf Structural.noEff ⟨trivial, trivial⟩)
    (verified A)

def endpoints (f : Container.Section (interaction Structural.valBase [A, A, A] [Triple A]))
    (x y z : Val Structural.valBase A) : Prop :=
  let out := (f ⟨x, y, z, ⟨⟩⟩).get
  (out.1 = y) ∧ (out.2.2 = x)

private theorem bothFields {f : Container.Section (interaction Structural.valBase [A, A, A] [Triple A])}
    (h : Container.Evidence (fields A) f) (x y z : Val Structural.valBase A) :
    endpoints (A := A) f x y z :=
  ⟨(h ⟨x, y, z, ⟨⟩⟩ true).down, (h ⟨x, y, z, ⟨⟩⟩ false).down⟩

theorem checked (x y z : Val Structural.valBase A) :
    endpoints (A := A) (result A) x y z :=
  bothFields (A := A) (f := result A) (reduced A) x y z

end Nested

/-- Select the arm and release its sibling's private occurrence, even
when both have exactly the same type. -/
theorem selectArms (A : Ty Structural.Base) :
    let l : Consumer Structural .one [A] [A] := .drop (forward A)
    let c : Consumer Structural (.sum .one .one) [A, A] [A] := .caseSum l (.left (.right .nil)) (.both .nil) l
    let d : Command Structural [A] [A] := .cut .unit (.right .nil) l
    (Command.cut (.inl .unit) (.right (.right .nil)) c).reduce =
      ⟨[A], .keep (.skip .nil), [A], .keep .nil, d⟩ ∧
    (Command.cut (.inr .unit) (.right (.right .nil)) c).reduce =
      ⟨[A], .skip (.keep .nil), [A], .keep .nil, d⟩ :=
  ⟨rfl, rfl⟩

/-- Only the left arm shares its input with the handler. The right
arm reads the second occurrence and the handler still receives the first. -/
theorem distributeHandler (ρ : Env Structural.valBase [Exchange.Tag, A, A]) :
    let arm : Consumer Structural .one [A] [A] :=
      .drop (.cut .var (.left .nil) .covar)
    let k := Consumer.muTilde (Exchange.send (Exchange.first A))
    let d := Command.cut (.var (A := Exchange.Tag)) (.left (.right (.right .nil)))
      (.caseSum arm (.left (.right .nil)) (.both .nil) arm)
    Structural.run (.join d (.left (.both (.left .nil))) (.right .nil) k) ⟨⟨trivial, trivial⟩, trivial⟩ ρ =
      Structural.run (.cut .var (.left (.right (.right .nil)))
        (.caseSum (arm.followWith (.right .nil) (.both .nil) k) (.both (.right .nil)) (.both .nil)
          (arm.followWith (.right .nil) (.right (.left .nil)) k))) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ρ := by
  intro arm k d
  apply congrArg ExitVal.get
  refine Command.runPureEq (L := Structural) (Γ := [Exchange.Tag, A, A]) Structural.valBase Structural.pureOp _ _ ρ ?_
  exact Command.joinCase (LawfulElgotModel.observe Structural Structural.valBase Structural.pureOp) (.var (A := Exchange.Tag))
    (.left (.right (.right .nil))) ⟨arm, .left (.right .nil), .nil, arm⟩ (.left (.both (.left .nil)))
    (.right .nil) k ρ

/-- Discarding a pair releases its private input but preserves the
occurrence shared with the body, even at the same type. -/
theorem dropShared (A : Ty Structural.Base) :
    let p := Producer.pair (L := Structural) .var (Exchange.first A) .var
    (Command.cut p (.left (.both .nil)) (.drop (forward A))).reduce =
      ⟨[A], .skip (.keep .nil), [A], .keep .nil, forward A⟩ := rfl

/-- Discharging unit leaves both inputs of the surviving command in place. -/
theorem dropUnit {B R : Ty Structural.Base} (d : Command Structural [A, B] [R]) :
    (Command.cut .unit (.right (.right .nil)) (.drop d)).reduce = .full d :=
  rfl

/-- Even when the payload type occurs several times, the cut delivers
to the exact occurrence selected by the covariable. -/
theorem cutRetainsExit {Δ : Ctx Structural.Base} (t : Thin [A] Δ) (x : Val Structural.valBase A) :
    (forward A).evalAcyclicIn Structural.model.toModel t trivial ⟨x, ⟨⟩⟩ =
      ExitVal.inject (t.embed .here) x :=
  Thin.injectExit_here t x

/-- After substituting an arbitrary computation, publish one copy and
return the other. The request tree contains exactly one publication. -/
theorem sharedComputed {X Y : Ty Unit} (p : Producer HeapSig Y [X]) (ρ : Env HeapVal [X]) :
    let d : Command HeapSig [Y] [Y] :=
      .cut .var (.left .nil) (.muTilde
        (.perform HeapEff.publish .var (.both .nil)
          (.drop (.cut .var (.left .nil) .covar))))
    let s : HSub HeapSig [Y] [X] := .ofCut p (.left .nil)
    let v := p.eval HeapModel.toModel ρ
    Container.Free.Agreement ((hsubC d s).term.evalAcyclic HeapModel.toModel trivial ρ)
      (.request ⟨HeapEff.publish (A := Y), v⟩ (fun _ => .pure (Sum.inl v))) := by
  intro d s v
  exact .refl _

namespace Join

private abbrev Tag : Ty HeapSig.Base := .sum .one .one

/-- Both arms forward the same payload. The right arm targets the second
outer exit, skipping the local handler and the first outer exit. -/
private def body : Command HeapSig [Key, Tag, Tag] [Tag, Tag] :=
  .perform HeapEff.store (.pair .var (.left .nil) .unit) (.left (.right (.right .nil))) (.drop
    (.perform HeapEff.publish .unit (.right (.right .nil)) (.drop
      (.cut .var (.left (.right .nil)) (.caseSum
        (.drop (.cut .var (.left .nil) .covar))
        (.diag _) (.left (.right .nil)) (.drop (.cut .var (.left .nil) .covar)))))))

/-- Store the received payload and publish the input retained by the join. -/
private def handler : Command HeapSig [Tag, Key, Tag] [Tag] :=
  .perform HeapEff.store (.pair .var (.right (.left .nil)) .var) (.left (.left (.right .nil))) (.drop
    (.perform HeapEff.publish .var (.left .nil) (.drop (.cut (.inl .unit) .nil .covar))))

/-- Both stores use the same runtime key. The join shares this occurrence with the handler. -/
def program : Command HeapSig [Key, Tag, Tag, Tag] [Tag, Tag] :=
  .join body (.both (.left (.left (.right .nil)))) (.right (.left .nil)) (.muTilde handler)

theorem handles {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (x y : Val HeapVal Tag) :
    Heap.machine.run (program.lower ⟨⟨trivial, trivial⟩, trivial⟩ ⟨k, Sum.inl (), x, y, ⟨⟩⟩) h =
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
    Heap.machine.run (program.lower ⟨⟨trivial, trivial⟩, trivial⟩ ⟨k, Sum.inr (), x, y, ⟨⟩⟩) h =
      .inr ((Sum.inr (Sum.inl x), [⟨.one, ()⟩]), h.set k ⟨.one, ()⟩) := by
  let out : ExitVal HeapVal [Tag, Tag] × List Cell := (Sum.inr (Sum.inl x), [⟨.one, ()⟩])
  change Heap.afterStore (fun _ => .pure out) (h k) (h.set k ⟨.one, ()⟩) = _
  rw [owns]
  rfl

-- Multiple reachable occurrences with the same payload type. The supplied
-- discriminant determines which handler receives the request.
private def choose {Δ E F Γ} (flag : Producer HeapSig Tag [])
    (l : Command HeapSig Γ Δ) (v : Cover Δ E F) (r : Command HeapSig Γ E) :
    Command HeapSig Γ F :=
  .cut flag (.allRight Γ) (.caseSum (.drop l) (.diag _) v (.drop r))

/-- Publish once and jump straight to the second handler. -/
private def jump : Command HeapSig [Tag] [Tag, Tag, Tag] :=
  let send : Command HeapSig [Tag] [Tag] := .cut .var (.left .nil) .covar
  .perform HeapEff.publish .unit (.right .nil)
    (.drop (choose (.inr .unit) send (.left (.right (.right .nil)))
      (choose (.inl .unit) send (.left (.right .nil)) send)))

private def forwardTag : Consumer HeapSig Tag [Key, Tag] [Tag, Tag] :=
  .muTilde (choose (.inl .unit) handler (.left (.right .nil)) handler)

private def save : Consumer HeapSig Tag [Key] [Tag] :=
  .muTilde (.perform HeapEff.store (.pair .var (.right (.left .nil)) .var) (.left (.left .nil))
    (.drop (.cut (.inr .unit) .nil .covar)))

/-- Jumping to the local label sends the payload to the store and
leaves the address in the handler's support. -/
theorem resume (M : LawfulElgotModel HeapSig) (ρ : Env M.ValBase [Key, Tag]) :
    let payload : Command HeapSig [Tag] [Tag] := .cut .var (.left .nil) .covar
    M.Rel ((Command.join payload (.right (.left .nil)) (.right .nil) save).eval M.toElgotModel ρ)
      ((Command.cut .var (.right (.left .nil)) save).eval M.toElgotModel ρ) :=
  Command.joinBeta M .var (.left .nil) (.right (.left .nil)) save ρ

def nested : Command HeapSig [Key, Tag, Key, Tag] [Tag] :=
  .join (.join jump (.right (.left (.right .nil))) (.diag _) forwardTag)
    (.left (.left (.right (.left .nil)))) (.diag _) save

/-- The first and last inputs belong to the skipped handler. The second
handler must receive the middle key even though both keys have type Key. -/
def packed : Command HeapSig [Key, Tag, Key, Tag] [Tag] :=
  .join (jump.route Route.pack) (.right (.left (.right (.right .nil)))) (.diag _)
    (forwardTag.cascade (.left (.right (.left .nil))) save)

theorem reassociate (M : LawfulElgotModel HeapSig) (ρ : Env M.ValBase [Key, Tag, Key, Tag]) :
    M.Rel (nested.eval M.toElgotModel ρ) (packed.eval M.toElgotModel ρ) :=
  jump.joinAssoc M (.right (.left (.right .nil))) forwardTag
    (.left (.left (.right (.left .nil)))) save ρ

/-- Only the live key needs to exist. Executing the skipped handler would
trap on an absent key or append its retained tag to the publication log. -/
theorem directJump {h : Heap Nat Cell} {k : Nat} {c : Cell} (owns : h k = some c)
    (unused : Nat) (x y : Val HeapVal Tag) :
    let ρ : Env HeapVal [Key, Tag, Key, Tag] := ⟨unused, x, k, y, ⟨⟩⟩
    let out : ExitVal HeapVal [Tag] × List Cell := (Sum.inl (Sum.inr ()), [⟨.one, ()⟩])
    Heap.machine.run (nested.lower ⟨⟨⟨trivial,trivial,trivial⟩, trivial, trivial⟩, trivial⟩ ρ) h = .inr (out, h.set k ⟨Tag, x⟩) ∧
      Heap.machine.run (packed.lower ⟨⟨trivial,trivial,trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩ ρ) h = .inr (out, h.set k ⟨Tag, x⟩) := by
  intro ρ out
  have run : Heap.afterStore (fun _ => .pure out) (h k) (h.set k ⟨Tag, x⟩) =
      .inr (out, h.set k ⟨Tag, x⟩) := by rw [owns]; rfl
  exact ⟨run, run⟩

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
  .drop (.cut (.prim f (.prim g (.prim h .var))) (.left .nil) .covar)

def unshared : Command L [T, Flag L] [T] :=
  .cut .var (.right (.left .nil)) (.caseSum (full f g h) (.diag _) (.both .nil) (full f g' h))

private def arm : Consumer L .one [T] [T] :=
  .drop (.cut (.prim g .var) (.left .nil) .covar)

private def finish : Consumer L T [] [T] :=
  .muTilde (.cut (.prim f .var) (.left .nil) .covar)

/-- One evaluation of h feeds the case. Both arms resume at the same f. -/
def shared : Command L [T, Flag L] [T] :=
  .join (.cut (.prim h .var) (.left (.right .nil))
    (.muTilde (.cut .var (.right (.left .nil)) (.caseSum (arm g) (.diag _) (.both .nil) (arm g')))))
    (.left (.left .nil)) (.right .nil) (finish f)

private def middle : Consumer L .one [T] [T] :=
  (arm g).sinkPure (.prim h .var) (.left .nil)

theorem figure56 (M : LawfulElgotModel L) (ρ : Env M.ValBase [T, Flag L]) :
    M.Rel ((unshared f g g' h).eval M.toElgotModel ρ) ((shared f g g' h).eval M.toElgotModel ρ) := by
  have tail := Command.factorJoin M (.var (A := Flag L)) (.right (.left .nil))
    ⟨middle g h, .diag _, .nil, middle g' h⟩ (.left (.left .nil)) (.right .nil) (finish f) ρ
  refine M.trans ?_ (M.trans tail ?_)
  · rcases ρ with ⟨x, (flag | flag), _⟩
    · exact Command.tailPeel M f (.prim g (.prim h .var)) (.left .nil)
        .covar ⟨x, ⟨⟩⟩
    · exact Command.tailPeel M f (.prim g' (.prim h .var)) (.left .nil)
        .covar ⟨x, ⟨⟩⟩
  · have core := Command.cutCase M (.prim h .var) (.left (.right .nil))
      .var (.left .nil) (arm g) (.both .nil) .nil (arm g') ρ
    refine M.bindCongr ?_ (fun _ => M.refl _)
    refine M.trans (Command.evalThin M _ _ _) (M.trans ?_ (M.symm (Command.evalThin M _ _ _)))
    exact M.bindCongr (M.symm core) (fun _ => M.refl _)

end Sharing56

namespace CaseSupport

private abbrev Tag (L : Sig) : Ty L.Base := .sum .one .one
variable {L : Sig} (M : LawfulElgotModel L) (ρ : Env M.ValBase [Tag L, Tag L])

private def useTag : Consumer L .one [Tag L] [Tag L] :=
  .drop (.cut .var (.left .nil) .covar)

private def constant : Consumer L .one [] [Tag L] :=
  .drop (.cut (.inl .unit) .nil .covar)

/-- The first input is live only when the second selects the left arm. -/
theorem leftOnly :
    let l := useTag (L := L)
    M.Rel ((Command.cut .var (.left (.right .nil)) (.muTilde
      (.cut .var (.right (.left .nil)) (.caseSum l (.left .nil) (.both .nil) constant)))).eval M.toElgotModel ρ)
      ((Command.cut .var (.right (.left .nil))
        (.caseSum (l.sinkPure .var (.left .nil)) (.left .nil) (.both .nil) constant)).eval M.toElgotModel ρ) :=
  Command.cutCaseLeft M .var (.left (.right .nil)) .var (.left .nil) useTag (.both .nil) .nil constant ρ

/-- Mirroring the test transfers that same occurrence only to the right arm. -/
theorem rightOnly :
    let r := useTag (L := L)
    M.Rel ((Command.cut .var (.left (.right .nil)) (.muTilde
      (.cut .var (.right (.left .nil)) (.caseSum constant (.right .nil) (.both .nil) r)))).eval M.toElgotModel ρ)
      ((Command.cut .var (.right (.left .nil))
        (.caseSum constant (.right .nil) (.both .nil) (r.sinkPure .var (.left .nil)))).eval M.toElgotModel ρ) :=
  Command.cutCaseRight M .var (.left (.right .nil)) .var (.left .nil) constant (.both .nil) .nil useTag ρ

/-- The left arm shares an input with the handler. The right arm uses it
only through the handler. Factoring recovers the right arm's empty support. -/
theorem factor :
    let l := useTag (L := L)
    let r := constant (L := L)
    let k : Consumer L (Tag L) [Tag L] [.tensor (Tag L) (Tag L)] :=
      .muTilde (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) .covar)
    M.Rel ((Command.cut .var (.right (.left .nil)) (.caseSum
      (l.followWith (.right .nil) (.both .nil) k) (.both .nil) (.both .nil) (r.followWith (.right .nil) (.right .nil) k))).eval M.toElgotModel ρ)
      ((Command.join (.cut .var (.right (.left .nil)) (.caseSum l (.left .nil) (.both .nil) r))
        (.both (.left .nil)) (.right .nil) k).eval M.toElgotModel ρ) := by
  intro l r k
  exact Command.factorJoin M .var (.right (.left .nil)) ⟨l, .left .nil, .nil, r⟩ (.both (.left .nil)) (.right .nil) k ρ

end CaseSupport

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
    d.evalAcyclic M.toModel ⟨⟨trivial, trivial⟩, trivial⟩ ⟨x, .inl ⟨⟩, ⟨⟩⟩ s = (.inl (x + 3), s) ∧
    d.evalAcyclic M.toModel ⟨⟨trivial, trivial⟩, trivial⟩ ⟨x, .inr ⟨⟩, ⟨⟩⟩ s = (.inl ((x + 1) + (x + 1) + 1), s) :=
  ⟨rfl, rfl⟩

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
  let tag : Request L.Base L.Eff V → Bool
    | ⟨Exchange.left, _⟩ => false
    | ⟨Exchange.right, _⟩ => true
  have h := comm (X := Unit) (fun _ _ => .pure ())
  have same := Container.Free.Agreement.reqShape (C := Eff L.Base L.Eff V) h
  exact Bool.noConfusion (congrArg tag same)

private abbrev Pair := Word.tensor Word
private abbrev Tag := Word.sum Word
private abbrev Exits := [Pair, Pair, Pair, Pair]

private def fields : Consumer L Word [Word] [Pair] :=
  .muTilde (.cut (.pair .var (.right (.left .nil)) .var) (.left (.left .nil)) .covar)

private def row (a : Consumer L Word [Word] [Pair]) : Consumer L Word [Tag] [Pair,Pair] :=
  .muTilde (.cut .var (.right (.left .nil)) (.caseSum a (.both .nil) (.left (.right .nil)) a))

private def byRow : Command L [Tag, Tag] Exits :=
  .cut .var (.left (.right .nil)) (.caseSum (row fields)
    (.diag _) (.left (.left (.right (.right .nil)))) (row fields))

private def byColumn : Command L [Tag, Tag] Exits :=
  .cut .var (.right (.left .nil)) (.caseSum (row fields.turn)
    (.diag _) (.left (.right (.left (.right .nil)))) (row fields.turn))

/-- Four distinct exits distinguish both decisions. Each returns the row
payload first, including when the column is tested first. -/
theorem gamma (x y : Nat ⊕ Nat) (s : State) :
    byRow.evalAcyclic M.toModel ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨x, y, ⟨⟩⟩ s = byColumn.evalAcyclic M.toModel ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨x, y, ⟨⟩⟩ s :=
  by cases x <;> cases y <;> rfl

/-- Both discriminants may read the same input. The same second occurrence
is returned whichever of the two outer arms ran. -/
theorem sameTest (x : Nat ⊕ Nat) (s : State) :
    let other := Consumer.muTilde (Command.cut .var (.right (.left .nil))
      (.caseSum fields.turn (.both .nil) (.both .nil) fields.turn))
    (Command.cut .var (.both .nil) (.caseSum (row fields) (.both .nil) (.diag _)
      (row fields))).evalAcyclic M.toModel
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨x, ⟨⟩⟩ s =
    (Command.cut .var (.both .nil) (.caseSum other (.both .nil) (.left (.right .nil))
      other)).evalAcyclic M.toModel ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨x, ⟨⟩⟩ s := by
  cases x <;> rfl

private def keep : Command L [Word] [Word] := .cut .var (.left .nil) .covar

private def changeLeft : Command L [Word] [Word] :=
  .perform Exchange.left .var (.left .nil) .covar

private def incr : Producer L Word [Word] := .prim Arithmetic.succ .var

theorem discard (x y : Nat) (s : State) :
    (Command.cut incr (.left (.right .nil)) (.drop keep)).evalAcyclic M.toModel trivial ⟨x, y, ⟨⟩⟩ s =
      (.inl y, s) :=
  rfl

private def skipHandler : Frontend.TCmd L [Word, Word] [Word] :=
  Frontend.join (Frontend.cut (Frontend.var .here) (Frontend.covar (.there .here)))
    (Frontend.drop (A := Word) ⟨_, .skip (.keep .nil), _, .id _, changeLeft⟩)

/-- Entering the handler would overwrite the left region. -/
theorem bypass (x y : Nat) (s : State) :
    skipHandler.term.evalAcyclic M.toModel trivial
      (skipHandler.thinΓ.select (F := Val V) ⟨x, y, ⟨⟩⟩) s = (.inl x, s) := rfl

theorem peel (x : Nat) (s : State) :
    (hsubC changeLeft (.ofCut incr (.left .nil))).term.evalAcyclic M.toModel trivial ⟨x, ⟨⟩⟩ s =
      (.inl s.1, x + 1, s.2) :=
  rfl

private def results : Command L [Word, Word] [Pair] :=
  .cut (.pair .var (.right (.left .nil)) .var) (.left (.left .nil)) .covar

private def reordered : Command L [Word, Word] [Pair] :=
  Command.swapPerform (L := L) Exchange.left .var Exchange.right .var
    (.left (.right .nil)) (.left .nil) (.both results)

/-- Issue the right exchange first, return the two old values left to
right, and install both new values in the correct regions. -/
theorem schedule (x y : Nat) (s : State) :
    reordered.evalAcyclic M.toModel trivial ⟨x, y, ⟨⟩⟩ s = (.inl s, x, y) :=
  rfl

private def machine : Container.Machine (Eff L.Base L.Eff V) State Unit := by
  rintro ⟨⟨op,x⟩,s⟩
  cases op
  · exact .inr (s.1,x,s.2)
  · exact .inr (s.2,s.1,x)

private def orderedEffects : Command L [Word, Word] [Pair] :=
  .perform Exchange.left .var (.left (.right .nil)) (.muTilde
    (.perform Exchange.right .var (.right (.left .nil)) (.muTilde results)))

/-- Instantiate the schedule law with the same two live, independent regions. -/
theorem swapRegions (x y : Nat) :
    let N := LawfulElgotModel.rel (L := L) (V := V) machine (@M.pureOp)
    N.Rel (orderedEffects.eval N.toElgotModel ⟨x, y, ⟨⟩⟩)
      (reordered.eval N.toElgotModel ⟨x, y, ⟨⟩⟩) :=
  Command.performComm (LawfulElgotModel.rel (L := L) (V := V) machine (@M.pureOp)) Exchange.left .var (.left (.right .nil))
    Exchange.right .var (.left .nil) (.both results) ⟨x, y, ⟨⟩⟩ (fun _ _ _ => Iff.rfl)

/-- Losing the second reply leaves a drop, with no fresh input or weakening. -/
theorem retainFirst (x y : Nat) :
    let N := LawfulElgotModel.rel (L := L) (V := V) machine (@M.pureOp)
    N.Rel ((Command.perform (L := L) Exchange.left .var (.left (.right .nil)) (.muTilde
        (.perform Exchange.right .var (.right (.left .nil)) (.drop keep)))).eval
      N.toElgotModel ⟨x, y, ⟨⟩⟩)
      ((Command.perform (L := L) Exchange.right .var (.right (.left .nil)) (.drop
        (.perform Exchange.left .var (.left .nil) (.muTilde keep)))).eval
      N.toElgotModel ⟨x, y, ⟨⟩⟩) :=
  Command.performComm (LawfulElgotModel.rel (L := L) (V := V) machine (@M.pureOp)) Exchange.left .var
    (.left (.right .nil)) Exchange.right .var (.left .nil) (.first keep)
    ⟨x, y, ⟨⟩⟩ (fun _ _ _ => Iff.rfl)

private def bindLeft (p : Producer L Word [Word]) : Command L [Word] [Word] :=
  .cut p (.left .nil) (.muTilde (.perform Exchange.left .var (.left .nil)
    .covar))

private def unpack (p : Producer L Word [Word]) : Command L [Word, Word] [Pair] :=
  .cut (.pair p (.left (.right .nil)) .var) (.left (.left .nil)) (.splitBoth results)

/-- The principal strategy retains primitive trees at both binders. -/
theorem guarded :
    (bindLeft incr).reduce = .full (bindLeft incr) ∧ (unpack incr).reduce = .full (unpack incr) ∧
    (bindLeft .var).reduce = .full (.perform Exchange.left .var (.left .nil) .covar) ∧
    (unpack .var).reduce = .full results := ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit substitution would copy the successor into both fields.
Guarded reduction retains the cut so that it executes only once. -/
theorem sharedCost :
    let p : Producer L Pair [Word] := .pair .var (.both .nil) .var
    let t : HSub L [Word] [Word] := .ofCut incr (.left .nil)
    let d : Command L [Word] [Pair] :=
      .cut incr (.left .nil) (.muTilde (.cut p (.left .nil) .covar))
    incr.primCount = 1 ∧ p.substCost t = 2 ∧ (hsubP p t).term.primCount = 2 ∧ d.reduce = .full d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A computed expression can be pure without being a structural value.
Pairing two such expressions increases pressure by one abstract slot. -/
theorem pressure :
    let p := Producer.pair incr (.left (.right .nil)) incr
    p.stackDepth = 2 ∧ p.primCount = 2 ∧ p.isVal = false ∧
    @decide _ (unpack incr).decidePure = true ∧ @decide _ (bindLeft incr).decidePure = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- One primitive feeds both an exchange and the second exit. -/
private def storeAndReturn : Command L [Word] [Word] :=
  .cut .var (.left .nil) (.muTilde
    (.perform Exchange.left .var (.both .nil)
      (.drop (.cut .var (.left .nil) .covar))))

theorem substitutePrimitive (x : Nat) (s : State) :
    let sub : HSub L [Word] [Word] := .ofCut incr (.left .nil)
    let d := (hsubC storeAndReturn sub).term
    d.evalAcyclicIn M.toModel (.skip (x := Word) (.keep .nil)) trivial ⟨x, ⟨⟩⟩ s = (.inr (.inl (x + 1)), x + 1, s.2) := by
  rfl

theorem reduceEffect (x : Nat) (s : State) :
    (bindLeft .var).reduce.term.evalAcyclicIn M.toModel (.skip (x := Word) (.keep .nil)) trivial ⟨x, ⟨⟩⟩ s = (.inr (.inl s.1), x, s.2) :=
  rfl

/-- Fold the unquotiented request tree into state passing. -/
theorem fold (x y : Nat) (s : State) :
    M.fold (reordered.evalAcyclic (Model.free L V M.pureOp) trivial ⟨x, y, ⟨⟩⟩) s = (.inl s, x, y) :=
  (reordered.evalFold M trivial ⟨x, y, ⟨⟩⟩ s).trans (schedule x y s)

end Regions

end Sonatina.Checks
