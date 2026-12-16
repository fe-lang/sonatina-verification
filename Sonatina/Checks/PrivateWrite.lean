import Sonatina.Analysis.PrivateWrite

/-! Runtime operands, observable successors and retained cells. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.PrivateWrite
open Prelude Container Sequent Sequent.PrivateWrite

private abbrev bit := Ty.sum .one .one
private abbrev exits := [Ty.one, Ty.one]
private abbrev args := [bit, bit]
private def low : Producer bit [] := .inl .unit
private def high : Producer bit [] := .inr .unit
private def old : Cell := ⟨bit, Sum.inl ()⟩
private def held : Cell := ⟨.one, ()⟩

private def entry {Γ : Ctx} (ρ : Env Γ) : Input Γ :=
  let frame : Mem := PMap.single 1 held
  { env := ρ, sent := PMap.single 0 old, frame, whole := frame.set 0 old
    split := PMap.singleSep (A := fun _ : Nat => Cell) 0 old frame rfl }

private abbrev Snapshot (D : Ctx) :=
  Unit ⊕ ((ExitVal D × List Cell) × Option Cell × Option Cell)

private def view {D : Ctx} : Out D → Snapshot D
  | .inl _ => .inl ()
  | .inr (a, t) => .inr (a, t 0, t 1)

private theorem ext {D : Ctx} : Extensional (view (D := D)) := by
  intro v s t e
  change Sum.inr (v, s 0, s 1) = (Sum.inr (v, t 0, t 1) : Snapshot D)
  rw [e 0, e 1]

private def result (v : Val bit) : Snapshot exits :=
  .inr ((⟨.here, ()⟩, []), some ⟨bit, v⟩, some held)

private def runtime : Program exits (entry (Γ := args)) :=
  ⟨.perform (.store 0) .var (.left (.right .nil))
    (.drop (.perform (.store 0) .var (.left .nil) (.covar .here))), by
      intro ρ h
      cases h⟩

private def dispose : Command .eff exits args :=
  .cut .var (.left (.right .nil)) (.drop (.perform (.store 0) .var (.left .nil) (.covar .here)))

private def pool := alternatives entry view ext runtime

set_option backward.match.sparseCases false in
/-- Count stores at the two instruction positions that differ in these tests. -/
private def writes {Γ : Ctx} : Command .eff exits Γ → Nat
  | .perform (.store _) _ _ (.drop (.perform (.store _) _ _ _)) => 2
  | .cut _ _ (.drop (.perform (.store _) _ _ _)) => 1
  | _ => 0

private def select (cost : Command .eff exits args → Nat) :=
  Candidate.choose (fun c => cost c.val) pool

theorem eliminates : (select writes).winner.term.val = dispose ∧
    (select (fun _ => 0)).winner.term.val = runtime.val := ⟨rfl, rfl⟩

theorem selected (cost : Command .eff exits args → Nat) (ρ : Env args) :
    view (Heap.machine.run ((select cost).winner.term.val.lower ρ) (entry ρ).whole) =
      result ρ.2.1 :=
  ((select cost).winner.correct ρ).symm

def selectedFrame (cost : Command .eff exits args → Nat) (ρ : Env args) :=
  rejoin (select cost).winner.term ρ

theorem nonempty (ρ : Env args) : (entry ρ).frame 1 = some held := rfl

private def Receipt (ρ : Env args) (r : Snapshot exits) := {n : Nat // r = result ρ.2.1 ∧ 0 < n}

private theorem tag {ρ : Env args} {r s : Snapshot exits} (x : Receipt ρ r) (e : r = s) :
    (Eq.rec (motive := fun z _ => Receipt ρ z) x e).val = x.val := by
  cases e
  rfl

/-- The caller supplies the data. The receipt's type pins down both the
runtime second operand and the nonempty retained cell. -/
theorem recorded (cost : Command .eff exits args → Nat) (ρ : Env args) (n : Nat) :
    ((verifySelected cost pool ρ (Receipt ρ) ⟨n+1, rfl, Nat.zero_lt_succ n⟩).run
      (FixedProvider.actual (Heap.outside (entry ρ).frame) Heap.machine)).val = n+1 := by
  rw [runSelected]
  exact tag _ _

private def closed : Program exits (entry (Γ := [])) :=
  ⟨.perform (.store 0) high .nil (.drop (.perform (.store 0) low .nil (.covar .here))),
    by intro ρ h; cases h⟩

theorem constants :
    let others := alternatives entry view ext closed
    (Candidate.choose (fun c => writes c.val) others).winner.term.val =
      .cut high .nil (.drop (.perform (.store 0) low .nil (.covar .here))) := rfl

private def both (_ : Env []) : Input [] :=
  let t := (entry (Γ := []) ⟨⟩).whole
  ⟨⟨⟩, t, PRSA.unit, t, PRSA.idRight t⟩

theorem differentKeys :
    let cmd : Command .eff exits [] :=
      .perform (.store 0) high .nil (.drop (.perform (.store 1) low .nil (.covar .here)))
    alternatives both view ext ⟨cmd, by intro i h; cases h⟩ = [] := rfl

private def writeThen {D : Ctx} (k : Command .eff D []) : Command .eff D [] :=
  .perform (.store 0) high .nil (.drop k)

private def overwriteLow : Command .eff exits [] :=
  .perform (.store 0) low .nil (.covar .here)

private def readBack : Command .eff [.sum bit .one] [] :=
  .perform (.load bit 0) .unit .nil (.muTilde
    (.perform (.store 0) low (.right .nil) (.drop (.cut .var (.left .nil) (.covar .here)))))

private def publish : Command .eff exits [] :=
  .perform (.load bit 0) .unit .nil (.muTilde
    (.perform .publish .var (.left .nil) (.drop overwriteLow)))

/-- The overwrite sits in the skipped handler. -/
private def halt : Command .eff exits [] :=
  .join (.cut .unit .nil (.covar (.there (.there .here)))) .nil
    (.drop (A := .one) overwriteLow)

private def distinguish {D : Ctx} (tail : Command .eff D []) : Prop :=
  ¬ Need view 0 ⟨bit, Sum.inr ()⟩ (tail.lower ⟨⟩) (entry (Γ := []) ⟨⟩).whole

private def rejected {D : Ctx} (tail : Command .eff D [])
    (safe : Safe entry (writeThen tail)) : Prop :=
  alternatives entry view ext ⟨writeThen tail, safe⟩ = []

theorem readReturned : distinguish readBack ∧ rejected readBack (by intro ρ h; cases h) :=
  ⟨(fun h => by cases h), rfl⟩

theorem publication : distinguish publish ∧ rejected publish (by intro ρ h; cases h) :=
  ⟨(fun h => by cases h), rfl⟩

theorem earlyExit : distinguish halt ∧ rejected halt (by intro ρ h; cases h) :=
  ⟨(fun h => by cases h), rfl⟩

private def snoop : Command .eff exits [] :=
  writeThen (.perform (.load .one 1) .unit .nil (.drop overwriteLow))

private def restore : Command .eff exits [] :=
  writeThen (.perform (.store 1) high .nil
    (.drop (.perform (.store 1) .unit .nil (.drop overwriteLow))))

private def forbidden (d : Command .eff exits []) : Prop :=
  view (Heap.machine.run (d.lower ⟨⟩) (entry (Γ := []) ⟨⟩).whole) = result (Sum.inl ()) ∧
  ¬ Safe entry d ∧
  (FreeDep (Heap.outside (entry (Γ := []) ⟨⟩).frame) (fun _ => Unit)
    ((d.lower ⟨⟩).thread (entry (Γ := []) ⟨⟩).whole) → False)

/-- A hidden read and a temporary mutation both pass the final observation.
Neither can enter the candidate pool, even as its original. -/
theorem retained : forbidden snoop ∧ forbidden restore := by
  constructor
  · refine ⟨rfl, fun h => h ⟨⟩ rfl, fun proof => ?_⟩
    exact nomatch (proof.parts.2 _ ⟨rfl⟩).parts.1.down
  · refine ⟨rfl, fun h => h ⟨⟩ rfl, fun proof => ?_⟩
    exact nomatch (proof.parts.2 _ ⟨rfl⟩).parts.1.down

end Sonatina.Checks.PrivateWrite
