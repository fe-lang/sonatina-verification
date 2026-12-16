import Sonatina.Sequent.Heap

/-!
# Lowering an owned-cell update

The update takes a visible key and a pure command with one input and one exit.
The owned cell, retained frame and source reply belong to its proof.
`useDecision` covers a single owned-cell update whose postcondition ignores
which grant admitted the call. Lowering multiple calls or changing an
admission on which the postcondition depends remains open.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent.OwnedUpdate

open Prelude PRSA PRSA.Poly
open Container.FixedProvider (along actual withResult runWithResult)
open PRSA.Poly.Retain (keeps)

universe u w
variable {A : Ty Unit} {t t' F : Heap Nat Cell} {i : Nat}

/-- The payload computation may branch. Its purity guarantees that only
the load and store introduced by this lowering can touch the heap. -/
abbrev Transform (A : Ty Unit) := { f : Command HeapSig [A] [A] // f.isPure }

def Transform.apply (f : Transform A) (x : Val HeapVal A) : Val HeapVal A :=
  (f.val.runPure HeapVal HeapPure.eval f.property ⟨x, ⟨⟩⟩).get

/-- A call sends one typed cell and gets the same key back. -/
abbrev update (A : Ty Unit) : Poly (Heap Nat Cell) where
  Pre p := (i : Nat) × (x : Val HeapVal A) × Heap.PointsTo i ⟨A, x⟩ p
  Post _ cmd p := (y : Val HeapVal A) × Heap.PointsTo cmd.1 ⟨A, y⟩ p

/-- The admission is indexed by the visible key. The update consumes
the value read at runtime. -/
def contract (Grant : Nat → Type u) (f : Transform A) : (update A).Contract :=
  fun _ => { Pre := fun cmd => Grant cmd.1
             Post := fun cmd _ d => PLift (d.2.1 = f.apply cmd.2.1) }

private theorem free {p r : Heap Nat Cell} {x : Cell}
    (σ : Sep p r t) (h : p i = some x) : r i = none :=
  PMap.frameFree (σ i) fun e => nomatch e.symm.trans h

/-- The source provider changes the sent cell and rejoins the original frame. -/
def provider (f : Transform A) : Container.Section (Container.sigma (update A).signature) :=
  fun ⟨t, s⟩ =>
    let i := s.cmd.1
    let y := f.apply s.cmd.2.1
    let own := s.cmd.2.2
    ⟨t.set i ⟨A, y⟩, { received := s.sent.set i ⟨A, y⟩
                       split := comm (PMap.setSep s.split i ⟨A, y⟩ (free s.split own.cell))
                       value := ⟨y, own.set ⟨A, y⟩⟩ }⟩

abbrev spec (Grant : Nat → Type u) (f : Transform A) (F : Heap Nat Cell) :=
  Container.DepPoly.sigma (keeps F (contract Grant f).framed)

def conforms (Grant : Nat → Type u) (f : Transform A) (F : Heap Nat Cell) :
    Container.Evidence (spec Grant f F) (provider f) :=
  fun _ _ => ⟨rfl⟩

variable {Grant : Nat → Type u} (d : (i : Nat) → Dec (Grant i))

private def granted {G : Type u} : (check : Dec G) → G → {g // check = .yes g}
  | .yes g, _ => ⟨g, rfl⟩
  | .no no, old => (no old).elim

/-- At each reached issue, only the key determines the executable grant.
The source contract's `Post` ignores the grant. After specialization,
`along` asks for the fixed provider's exact reply under either admission,
so the existing split and continuation can be reused. -/
def useDecision (f : Transform A) (F : Heap Nat Cell)
    (p : Container.Section (Container.sigma (update A).signature)) :
    let S := along (spec Grant f F) p
    S.Map S :=
  fun q h => ⟨⟨(granted (d q.2.cmd.1) h.1).val, h.2⟩, fun _ eq => eq⟩

variable {p : Container.Section (Container.sigma (update A).signature)}
  {s : (update A).Issue t} {D : (u : Heap Nat Cell) → (update A).Reply s u → Type w}

/-- Rechecking a fixed path preserves its actual result witness, including
data computed from the admission in the original proof. -/
theorem runDecision (f : Transform A)
    (h : Container.FreeDep (along (spec Grant f F) p)
      (fun z => D z.1 z.2) (Free.call s).toFree) :
    let e := actual (spec Grant f F) p
    (Container.FreeDep.mapSpec (useDecision d f F p) _ h).run e = h.run e :=
  Container.FreeDep.runMapSpec (useDecision d f F p) (actual (spec Grant f F) p) _ h

private def receive (f : Transform A) (key : Nat) :
    Consumer HeapSig (.sum A .one) [.sum A .one] [] :=
  .caseSum
    (.muTilde (.join (f.val.route (Route.head (L := HeapSig) A _)) (.left .nil)
      (.dup (.perform HeapEff.store (.pair (.key key) (.right .nil) .var) (.left (.right .nil))
        (.drop (.cut (.inl .var) (.left .nil) (.covar .here)))))))
    (.muTilde (.cut (.inr .var) (.left .nil) (.covar .here)))

/-- Load the owned cell once. On success, duplicate the pure result for
the store and the return. The mismatch arm needs neither a store nor a copy. -/
def body (f : Transform A) (key : Nat) : Command HeapSig [.sum A .one] [] :=
  .perform (HeapEff.load A) (.key key) .nil (receive f key)

/-- Admission and emitted command depend only on the visible key and
transform. A negative decision emits no command. -/
def compile (f : Transform A) (key : Nat) :
    Option (Grant key × Command HeapSig [.sum A .one] []) :=
  match d key with
  | .yes permit => some (permit, body f key)
  | .no _ => none

/-- Every admitted path uses the compiler's decision, even when the
given verification consulted the provider to choose its own admission. -/
theorem atRequest (f : Transform A)
    (h : Container.FreeDep (along (spec Grant f F) p)
      (fun z => D z.1 z.2) (Free.call s).toFree) :
    let checked := Container.FreeDep.mapSpec (useDecision d f F p) _ h
    compile d f s.cmd.1 = some (checked.parts.1.1, body f s.cmd.1) := by
  unfold compile
  rw [(granted (d s.cmd.1) h.parts.1.1).property]
  rfl

/-- The visible action includes refusal, the grant and the emitted program.
Only the key varies for a given policy and transform. -/
theorem sameCode {B : Type w} (project : (i : Nat) → Grant i → B)
    (f : Transform A) (s : (update A).Issue t) (s' : (update A).Issue t')
    (key : s.cmd.1 = s'.cmd.1) :
    let action := fun i => (compile d f i).map (fun z => (project i z.1, z.2))
    action s.cmd.1 = action s'.cmd.1 :=
  congrArg (fun i => (compile d f i).map (fun z => (project i z.1, z.2))) key

abbrev Output (A : Ty Unit) := ExitVal HeapVal [.sum A .one] × List Cell

def returned (x : Val HeapVal A) : Output A := (Sum.inl (Sum.inl x), [])

def emit (f : Transform A) (key : Nat) := (body f key).lower ⟨⟩

private theorem agreePure {C : Container} {X : Type} {t : Container.Free C X} {x : X}
    (h : Container.Free.Agreement t (.pure x)) : t = .pure x := by
  cases h with | pure e => exact congrArg _ e

/-- On the successful load arm the transformed value resumes the store
handler. No effect or jump around the handler can precede the store. -/
private theorem resumeStore (f : Transform A) (x : Val HeapVal A) :
    (f.val.route (Route.head (L := HeapSig) A [.sum A .one])).eval HeapModel.toModel ⟨x, ⟨⟩⟩ =
      Container.Free.pure (C := Eff HeapSig HeapVal) (Sum.inl (f.apply x)) := by
  let ρ : Env HeapVal [A] := ⟨x, ⟨⟩⟩
  let r : Route HeapSig [A] [A, .sum A .one] := Route.head (L := HeapSig) A _
  have head : ∀ z : ExitVal HeapVal [A], r.send HeapModel.toModel z = Sum.inl z.get := by
    intro z
    cases z with
    | inl _ => rfl
    | inr impossible => nomatch impossible
  have route := f.val.evalRoute HeapModel r ρ
  rw [agreePure (f.val.evalRunPure HeapModel f.property ρ)] at route
  exact (agreePure route).trans (congrArg _ (head _))

private theorem runAt (f : Transform A) {x : Val HeapVal A} (h : t i = some ⟨A, x⟩) :
    let y := f.apply x
    Heap.machine.run (emit f i) t = .inr (returned y, t.set i ⟨A, y⟩) := by
  let y := f.apply x
  let next : Heap Nat Cell := t.set i ⟨A, y⟩
  change Heap.afterLoad
    (fun c => lowerRequests ((receive f i).eval HeapModel.toModel ⟨⟩ (Cell.read A c)) []) (t i) t = _
  rw [h]
  change Heap.machine.run
    (lowerRequests ((receive f i).eval HeapModel.toModel ⟨⟩ (Cell.read A ⟨A, x⟩)) []) t = _
  rw [Cell.read_same]
  dsimp only [receive, Consumer.eval, Command.eval, Binding.Split.partition, Sum.elim]
  rw [resumeStore]
  change Heap.afterStore (fun _ => .pure (returned y)) (t i) next = _
  rw [h]
  rfl

theorem missing (f : Transform A) (h : t i = none) :
    Heap.machine.run (emit f i) t = .inl () :=
  congrArg (fun c => Heap.afterLoad
    (fun x => lowerRequests ((receive f i).eval HeapModel.toModel ⟨⟩ (Cell.read A x)) []) c t) h

theorem execution (f : Transform A) (s : (update A).Issue t) :
    let z := (Free.call s).run (provider f)
    Heap.machine.run (emit f s.cmd.1) t = .inr (returned z.2.value.1, z.1) :=
  let own := s.cmd.2.2.cell
  runAt f ((Heap.frameCell (comm s.split) (free s.split own)).trans own)

/-- The machine observation fixes the whole heap, return occurrence, value
and publication log. The receipt stays indexed by the source reply and split. -/
structure Result (f : Transform A) (s : (update A).Issue t)
    (D : (u : Heap Nat Cell) → (update A).Reply s u → Type w)
    (out : Unit ⊕ (Output A × Heap Nat Cell)) where
  outEq : let z := (Free.call s).run (provider f); out = .inr (returned z.2.value.1, z.1)
  evidence : let z := (Free.call s).run (provider f); D z.1 z.2

def link (f : Transform A)
    (h : Free.Verified (keeps F (contract Grant f).framed) D (Free.call s)) :=
  Container.FreeDep.mapSpec (Container.FixedProvider.specialize (conforms Grant f F)) _ h

/-- The sent fragment suffices for the actual path. Protect the fixed
frame at every access and carry the caller's exact evidence. -/
def lower (f : Transform A)
    (h : Free.Verified (keeps F (contract Grant f).framed) D (Free.call s)) :
    Container.FreeDep (Heap.outside F) (Result f s D) ((emit f s.cmd.1).thread t) :=
  let checked := Container.FreeDep.mapSpec (useDecision d f F (provider f)) _ (link f h)
  let access := Heap.protects s checked.parts.1.2 (emit f s.cmd.1) (runAt f s.cmd.2.2.cell)
  withResult (S := Heap.outside F) Heap.machine _ access
    ⟨execution f s, checked.run (actual (spec Grant f F) (provider f))⟩

theorem runLower (f : Transform A)
    (h : Free.Verified (keeps F (contract Grant f).framed) D (Free.call s)) :
    let checked := Container.FreeDep.mapSpec (useDecision d f F (provider f)) _ (link f h)
    compile d f s.cmd.1 = some (checked.parts.1.1, body f s.cmd.1) ∧
    (lower d f h).run (actual (Heap.outside F) Heap.machine) =
      ⟨execution f s, h.run (conforms Grant f F)⟩ := by
  refine ⟨atRequest d f (link f h), ?_⟩
  unfold lower
  rw [runWithResult]
  exact congrArg (fun z => Result.mk (f := f) (s := s) (D := D) (execution f s) z)
    ((runDecision d f (link f h)).trans
      (Container.FixedProvider.runSpecialize (conforms Grant f F) _ h))

end Sonatina.Sequent.OwnedUpdate
