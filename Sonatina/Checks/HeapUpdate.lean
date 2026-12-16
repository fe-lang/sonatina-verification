import Sonatina.Analysis.OwnedUpdate

/-! Link permission, execution and dependent evidence for an owned tag. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.HeapUpdate

open Prelude PRSA PRSA.Poly
open Container.FixedProvider (actual along)
open PRSA.Poly.Retain (keeps)
open Sonatina.Sequent Sonatina.Sequent.OwnedUpdate

private abbrev bit : Ty Unit := Ty.sum .one .one
private def tag : Val HeapVal bit → Bool
  | .inl _ => false
  | .inr _ => true

private def negate : Transform bit :=
  ⟨.cut .var (.left .nil) (.caseSum
    (.drop (.cut (.inr .unit) .nil (.covar .here)))
    .nil
    (.drop (.cut (.inl .unit) .nil (.covar .here)))), ⟨trivial, trivial⟩⟩

private def flip : Val HeapVal bit → Val HeapVal bit
  | .inl _ => .inr ()
  | .inr _ => .inl ()

private theorem flipped (x : Val HeapVal bit) : negate.apply x = flip x := by
  cases x <;> rfl

private def sent (x : Val HeapVal bit) : Heap Nat Cell := PMap.single 0 ⟨bit, x⟩
private def kept (b : Cell) : Heap Nat Cell := PMap.single 1 b
private def whole (x : Val HeapVal bit) (b : Cell) := (kept b).set 0 ⟨bit, x⟩
private def split (x : Val HeapVal bit) (b : Cell) : Sep (sent x) (kept b) (whole x b) :=
  PMap.singleSep (A := fun _ : Nat => Cell) 0 ⟨bit, x⟩ (kept b) rfl

private def issue (x : Val HeapVal bit) (b : Cell) : (update bit).Issue (whole x b) :=
  { cmd := ⟨0, x, Heap.PointsTo.single 0 (⟨bit, x⟩ : Cell)⟩, split := split x b }

private abbrev Grant (_ : Nat) := Bool
private def fixed (i : Nat) : Dec (Grant i) := .yes false

/-- The sent value is hidden when choosing the executable grant. -/
theorem noVisiblePolicy (d : (i : Nat) → Dec (Grant i)) (b : Cell)
    (ok : ∀ x, compile d negate (issue x b).cmd.1 = some (tag x, body negate 0)) : False :=
  let same := Option.some.inj ((ok (.inl ())).symm.trans (ok (.inr ())))
  nomatch congrArg Prod.fst same

theorem denied : compile (Grant := fun _ => Empty) (fun _ => .no id) negate 0 = none := rfl

/-- The proof uses the provider's answer as its admission. -/
private def anticipates (p : Container.Section (Container.sigma (update bit).signature))
    (x : Val HeapVal bit) (b : Cell) :
    Container.FreeDep (along (spec Grant negate (kept b)) p) (fun _ => Unit)
      (Free.call (issue x b)).toFree :=
  .request ⟨tag (p ⟨_, issue x b⟩).2.value.1, _, idLeft _⟩ fun _ _ => .pure ()

private theorem beforeLink (p : Container.Section (Container.sigma (update bit).signature))
    (x : Val HeapVal bit) (b : Cell) :
    (Container.FreeDep.mapSpec (useDecision fixed negate (kept b) p)
      _ (anticipates p x b)).parts.1.1 = false :=
  let yes := atRequest (Grant := Grant) (D := fun _ _ => Unit) fixed negate (anticipates p x b)
  (congrArg Prod.fst (Option.some.inj yes)).symm

/-- Distinct providers, sent values and frames still give the same visible grant. -/
theorem ignoreTag (p q : Container.Section (Container.sigma (update bit).signature))
    (x y : Val HeapVal bit) (b c : Cell) :
    (Container.FreeDep.mapSpec (useDecision fixed negate (kept b) p)
      _ (anticipates p x b)).parts.1.1 =
    (Container.FreeDep.mapSpec (useDecision fixed negate (kept c) q)
      _ (anticipates q y c)).parts.1.1 :=
  (beforeLink p x b).trans (beforeLink q y c).symm

theorem vary (x y : Val HeapVal bit) (b c : Cell) :
    (compile fixed negate (issue x b).cmd.1 =
      compile fixed negate (issue y c).cmd.1) ∧
    (Heap.machine.run (emit negate (issue x b).cmd.1) (whole y c) =
      .inr (returned (flip y), (whole y c).set 0 ⟨bit, flip y⟩)) := by
  refine ⟨?_, ?_⟩
  · exact sameCode fixed (fun _ g => g) negate (issue x b) (issue y c) rfl
  · rw [← flipped]
    exact execution negate (issue y c)

/-- Compare the actual request tree, since the final heap cannot detect
a second load of the just-stored tag. -/
theorem singleLoad (i : Nat) :
    Container.Free.Agreement (emit negate i)
      (.request (.load i) fun c =>
        match Cell.read bit c with
        | .inl x => .request (.store i ⟨bit, flip x⟩) fun _ => .pure (returned (flip x))
        | .inr _ => .pure (Sum.inl (Sum.inr ()), [])) := by
  refine Container.Free.Agreement.request (C := Heap.container Nat Cell) (.load i) fun c => ?_
  cases h : Cell.read bit c with
  | inl x =>
    cases x <;> exact .request _ (fun _ => .pure rfl)
  | inr u => exact .pure rfl

/-- A present cell of another type returns a mismatch without a write. -/
theorem mismatch (b : Cell) :
    let t := (kept b).set 0 ⟨.one, ()⟩
    Heap.machine.run (emit negate 0) t =
      .inr ((Sum.inl (Sum.inr ()), []), t) := rfl

theorem missingKey (b : Cell) : Heap.machine.run (emit negate 0) (kept b) = .inl () :=
  missing negate rfl

structure Receipt (x : Val HeapVal bit) (b : Cell) (u : Heap Nat Cell)
    (d : (update bit).Reply (issue x b) u) where
  valEq : d.value.1 = flip x
  frameEq : u 1 = some b
  ticket : Nat

private def caller (x : Val HeapVal bit) (b : Cell) (old : Bool)
    (record : Bool → Val HeapVal bit → Nat) :
    Free.Verified (keeps (kept b) (contract Grant negate).framed)
      (Receipt x b) (Free.call (issue x b)) :=
  .request ⟨old, _, idLeft _⟩ fun d post =>
    let vacant : d.2.received 1 = none := d.2.value.2.free (fun h => nomatch h)
    .pure ⟨post.down.trans (flipped x), Heap.frameCell (comm d.2.split) vacant,
      record old d.2.value.1⟩

/-- The emitted grant is always false. The caller's receipt may still
depend on the original admission as well as the returned tag. -/
theorem recorded (x : Val HeapVal bit) (b : Cell) (old : Bool)
    (record : Bool → Val HeapVal bit → Nat) :
    compile fixed negate (issue x b).cmd.1 = some (false, body negate 0) ∧
    ((lower fixed negate (caller x b old record)).run
        (actual (Heap.outside (kept b)) Heap.machine)).evidence.ticket =
      record old (flip x) :=
  ⟨(runLower fixed negate (caller x b old record)).1,
    (congrArg (fun z => z.evidence.ticket) (runLower fixed negate (caller x b old record)).2).trans
      (congrArg (record old) (flipped x))⟩

private def peek : Command HeapSig [.sum bit .one] [] :=
  .perform (HeapEff.load .one) (.key 1) .nil (.drop (body negate 0))

/-- Reading and discarding the protected cell gives the right final result
on the whole heap but fails on the sent fragment. -/
theorem hiddenRead (x : Val HeapVal bit) (b : Cell) :
    (Heap.machine.run (peek.lower ⟨⟩) (whole x b) =
      Heap.machine.run (emit negate 0) (whole x b)) ∧
    (Heap.machine.run (peek.lower ⟨⟩) (sent x) = .inl ()) ∧
    (Container.FreeDep (Heap.outside (kept b)) (Result negate (issue x b) (Receipt x b))
      ((peek.lower ⟨⟩).thread (whole x b)) → False) :=
  ⟨rfl, rfl, fun bad => nomatch bad.parts.1.down⟩

private def skipStore : Command HeapSig [.sum bit .one] [] :=
  .perform (HeapEff.load bit) (.key 0) .nil
    (.caseSum
      (.muTilde (.join (negate.val.route (Route.head (L := HeapSig) bit _)) (.left .nil)
        (.muTilde (.cut (.inl .var) (.left .nil) (.covar .here)))))
      .nil
      (.muTilde (.cut (.inr .var) (.left .nil) (.covar .here))))

/-- A permitted load gives the expected return. Omitting the store
leaves a stale heap, refuting the output equation. -/
theorem droppedStore (x : Val HeapVal bit) (b : Cell) :
    let code := skipStore.lower ⟨⟩
    Heap.machine.run code (whole x b) = .inr (returned (flip x), whole x b) ∧
    Nonempty (Container.FreeDep (Heap.outside (kept b)) (fun _ => Unit) (code.thread (whole x b))) ∧
    (Container.FreeDep (Heap.outside (kept b)) (Result negate (issue x b) (Receipt x b))
      (code.thread (whole x b)) → False) := by
  intro code
  have correct : Heap.machine.run code (whole x b) = .inr (returned (flip x), whole x b) := by
    cases x <;> rfl
  have sentOK : Heap.machine.run code (sent x) = .inr (returned (flip x), sent x) := by
    cases x <;> rfl
  refine ⟨correct, ⟨Heap.avoids code (split x b) sentOK⟩, fun bad => ?_⟩
  have final := (bad.run (actual (Heap.outside (kept b)) Heap.machine)).outEq
  have pair := Sum.inr.inj (correct.symm.trans final)
  have cells := congrArg (fun y => y.2 0) pair
  cases x <;> exact nomatch cells

end Sonatina.Checks.HeapUpdate
