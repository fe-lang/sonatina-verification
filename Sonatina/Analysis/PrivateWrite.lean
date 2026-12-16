import Sonatina.Sequent.Heap
import Sonatina.Core.Choice

/-!
# Removing an overwritten private store

Test the actual continuation with and without the first update. The automatic
rule discharges this test for adjacent writes to the same key. Each candidate
also has to run on the sent heap alone, even if its caller ignores the heap.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent.PrivateWrite
open Prelude Prelude.Container Sonatina.Binding
open FixedProvider (withResult actual runWithResult)

universe u v o
abbrev Mem := Heap Nat Cell
abbrev Out (D : Ctx) := Unit ⊕ ((ExitVal D × List Cell) × Mem)

variable {D Γ Ξ Θ : Ctx} {A : Ty} {O : Type o} {I : Type u}

/-- A family of these inputs can vary the operands and both parts of the heap. -/
structure Input (Γ : Ctx) where
  env : Env Γ
  sent : Mem
  frame : Mem
  whole : Mem
  split : PRSA.Sep sent frame whole

def Safe (input : I → Input Γ) (d : Command .eff D Γ) : Prop :=
  ∀ i, Heap.machine.run (d.lower (input i).env) (input i).sent ≠ .inl ()

abbrev Program (D : Ctx) (input : I → Input Γ) :=
  {d : Command .eff D Γ // Safe input d}

def tests (input : I → Input Γ) (observe : Out D → O) :
    Contextual.Tests (Program D input) O where
  Test := I
  observe i p := observe (Heap.machine.run (p.val.lower (input i).env) (input i).whole)

/-- Observations may inspect every exit, publication and heap lookup. -/
def Extensional (observe : Out D → O) : Prop :=
  ∀ v (s t : Mem), (∀ j, s j = t j) → observe (.inr (v, s)) = observe (.inr (v, t))

private theorem congrRun {observe : Out D → O} (ext : Extensional observe)
    (x : Free (Heap.container Nat Cell) (ExitVal D × List Cell)) (s t : Mem)
    (e : ∀ j, s j = t j) :
    observe (Heap.machine.run x s) = observe (Heap.machine.run x t) := by
  induction x generalizing s t with
  | pure v => exact ext v s t e
  | request op k ih =>
    cases op with
    | load j =>
      change observe (Heap.afterLoad k (s j) s) = observe (Heap.afterLoad k (t j) t)
      rw [e j]
      cases t j with
      | none => rfl
      | some v => exact ih v s t e
    | store j v =>
      change observe (Heap.afterStore k (s j) (s.set j v)) =
        observe (Heap.afterStore k (t j) (t.set j v))
      rw [e j]
      cases t j with
      | none => rfl
      | some _ =>
        apply ih ⟨⟩
        intro i
        by_cases h : i = j
        · cases h
          exact (PMap.set_same s j v).trans (PMap.set_same t j v).symm
        · exact (PMap.set_other s h v).trans ((e i).trans (PMap.set_other t h v).symm)

/-- Pull the observer back through the store's actual successor. A missing
key on the source path must be compared with running the successor directly. -/
def Need (observe : Out D → O) (key : Nat) (v : Cell)
    (tail : Free (Heap.container Nat Cell) (ExitVal D × List Cell)) (t : Mem) : Prop :=
  observe (Heap.afterStore (fun _ => tail) (t key) (t.set key v)) =
    observe (Heap.machine.run tail t)

theorem exactNeed (observe : Out D → O) (key : Nat) (p : Producer A Γ)
    (w : Split Γ Ξ Θ) (d : Command .eff D Ξ) (ρ : Env Θ) (t : Mem) :
    let r := w.partition ρ
    Need observe key ⟨A, p.run r.1⟩ (d.lower r.2) t ↔
      observe (Heap.machine.run (Command.lower (.perform (.store key) p w (.drop d)) ρ) t) =
      observe (Heap.machine.run (Command.lower (.cut p w (.drop d)) ρ) t) :=
  by
    dsimp only [Command.lower, Command.eval, Consumer.eval]
    rw [lowerRequests]
    exact Iff.rfl

/-- The second write supplies the same heap, pointwise, to any continuation.
If the key is absent, both first accesses trap. -/
theorem overwrite {observe : Out D → O} (ext : Extensional observe)
    (key : Nat) (v v' : Cell)
    (k : PUnit → Free (Heap.container Nat Cell) (ExitVal D × List Cell)) (t : Mem) :
    Need observe key v (.request (.store key v') k) t := by
  unfold Need
  cases h : t key with
  | none =>
    change observe (.inl ()) = observe (Heap.afterStore k (t key) (t.set key v'))
    rw [h]
    rfl
  | some _ =>
    change observe (Heap.afterStore k (t.set key v key) ((t.set key v).set key v')) =
      observe (Heap.afterStore k (t key) (t.set key v'))
    rw [PMap.set_same, h]
    apply congrRun ext (k ⟨⟩)
    intro i
    by_cases he : i = key
    · cases he
      exact (PMap.set_same (t.set key v) key v').trans (PMap.set_same t key v').symm
    · exact (PMap.set_other (t.set key v) he v').trans
        ((PMap.set_other t he v).trans (PMap.set_other t he v').symm)

private theorem adjacent {observe : Out D → O} (ext : Extensional observe)
    {B : Ty} {Λ Ω : Ctx} (key : Nat) (p : Producer A Γ) (w : Split Γ Ξ Θ)
    (q : Producer B Λ) (z : Split Λ Ω Ξ) (c : Consumer .eff .one D Ω) (ρ : Env Θ) (t : Mem) :
    let tail := Command.perform (.store key) q z c
    observe (Heap.machine.run (Command.lower (.perform (.store key) p w (.drop tail)) ρ) t) =
      observe (Heap.machine.run (Command.lower (.cut p w (.drop tail)) ρ) t) := by
  apply (exactNeed observe key p w _ ρ t).mp
  dsimp only [Command.lower, Command.eval]
  rw [lowerRequests]
  exact overwrite ext _ _ _ _ _

private theorem preserveSafe {x y : Out D} (e : x.isLeft = y.isLeft)
    (ok : x ≠ .inl ()) : y ≠ .inl () := by
  intro bad
  cases bad
  cases x with
  | inl => exact ok rfl
  | inr => cases e

variable {input : I → Input Θ} {observe : Out D → O}

set_option backward.match.sparseCases false in
/-- Recognize two adjacent stores at the root. Keep the first producer and
its split in a cut, disposing of its output explicitly. -/
def alternatives (input : I → Input Θ) (observe : Out D → O) (ext : Extensional observe) :
    (p : Program D input) → List (Candidate (tests input observe) p)
  | ⟨.perform (.store key) p w (.drop tail@(.perform (.store j) q z c)), ok⟩ =>
    if same : key = j then by
      cases same
      have safe : Safe input (.cut p w (.drop tail)) := by
        subst tail
        intro i
        exact preserveSafe (adjacent (observe := Sum.isLeft) (fun _ _ _ _ => rfl)
          key p w q z c (input i).env (input i).sent) (ok i)
      exact [⟨⟨.cut p w (.drop tail), safe⟩,
        by subst tail; exact fun i => adjacent ext key p w q z c (input i).env (input i).whole⟩]
    else []
  | _ => []

variable {p : Program D input}

/-- The exact same caller frame is present on return. -/
def rejoin (p : Program D input) (i : I) :
    let x := input i
    let code := p.val.lower x.env
    (r : {r // Heap.machine.run code x.sent = .inr r}) ×
      LocalStep x.frame r.val (Heap.machine.run code x.whole) := by
  let x := input i
  let code := p.val.lower x.env
  have h := Heap.machineLocal.run code x.split
  cases e : Heap.machine.run code x.sent with
  | inl u => exact (p.property i e).elim
  | inr r =>
    rw [e] at h
    exact ⟨⟨r, e⟩, h.down⟩

/-- Check every intermediate load and store, including those whose result
is dropped. -/
@[inline] def access (p : Program D input) (i : I) :
    FreeDep (FixedProvider.along (Heap.outside (input i).frame) Heap.machine)
      (fun _ => Unit) ((p.val.lower (input i).env).thread (input i).whole) :=
  Heap.avoids _ (input i).split (rejoin p i).1.property

variable (cost : Command .eff D Θ → Nat) (pool : List (Candidate (tests input observe) p))
  (i : I) (Q : O → Type v) (receipt : Q ((tests input observe).observe i p))

/-- Install the transported receipt at the end of the winner's own access proof. -/
def verifySelected :
    let x := input i
    let winner := (Candidate.choose (fun c => cost c.val) pool).winner
    FreeDep (FixedProvider.along (Heap.outside x.frame) Heap.machine) (fun r => Q (observe r))
      ((winner.term.val.lower x.env).thread x.whole) :=
  let winner := (Candidate.choose (fun c => cost c.val) pool).winner
  withResult (S := Heap.outside (input i).frame) (Q := fun r => Q (observe r))
    Heap.machine _ (access winner.term i)
    (by exact Eq.rec (motive := fun v _ => Q v) receipt (winner.correct i))

theorem runSelected :
    (verifySelected cost pool i Q receipt).run (actual (Heap.outside (input i).frame) Heap.machine) =
      Eq.rec (motive := fun v _ => Q v) receipt
        ((Candidate.choose (fun c => cost c.val) pool).winner.correct i) := by
  unfold verifySelected
  exact runWithResult (S := Heap.outside (input i).frame) (Q := fun r => Q (observe r))
    Heap.machine _ _ _

end Sonatina.Sequent.PrivateWrite
