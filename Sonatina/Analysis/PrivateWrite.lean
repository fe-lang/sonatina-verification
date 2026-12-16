import Sonatina.Sequent.Heap
import Sonatina.Core.Choice

/-!
# Removing an overwritten private store

Factor a leading store, including one under a local join. Compare the
actual continuation on the two heap states and require that the new path
also succeeds without the caller frame. Disjoint reads followed by a
same-address overwrite give a sufficient criterion.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent.PrivateWrite
open Prelude Prelude.Container Sonatina.Binding
open FixedProvider (withResult actual runWithResult)

universe u v o
abbrev Mem := Heap Nat Cell
abbrev Out (D : Ctx Unit) := Unit ⊕ ((ExitVal HeapSig D × List Cell) × Mem)

variable {D Γ Ξ Θ : Ctx Unit} {A : Ty Unit} {O : Type o} {I : Type u}

/-- A family of these inputs can vary the operands and both parts of the heap. -/
structure Input (Γ : Ctx Unit) where
  env : Env HeapSig Γ
  sent : Mem
  frame : Mem
  whole : Mem
  split : PRSA.Sep sent frame whole

def Safe (input : I → Input Γ) (d : Command HeapSig .eff D Γ) : Prop :=
  ∀ i, Heap.machine.run (d.lower (input i).env) (input i).sent ≠ .inl ()

abbrev Program (D : Ctx Unit) (input : I → Input Γ) :=
  {d : Command HeapSig .eff D Γ // Safe input d}

def tests (input : I → Input Γ) (observe : Out D → O) :
    Contextual.Tests (Program D input) O where
  Test := I
  observe i p := observe (Heap.machine.run (p.val.lower (input i).env) (input i).whole)

/-- Observations may inspect every exit, publication and heap lookup. -/
def Extensional (observe : Out D → O) : Prop :=
  ∀ v (s t : Mem), (∀ j, s j = t j) → observe (.inr (v, s)) = observe (.inr (v, t))

private theorem congrRun {observe : Out D → O} (ext : Extensional observe)
    (x : Free (Heap.container Nat Cell) (ExitVal HeapSig D × List Cell)) (s t : Mem)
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
    (tail : Free (Heap.container Nat Cell) (ExitVal HeapSig D × List Cell)) (t : Mem) : Prop :=
  observe (Heap.afterStore (fun _ => tail) (t key) (t.set key v)) =
    observe (Heap.machine.run tail t)

/-- The second write supplies the same heap, pointwise, to any continuation.
If the key is absent, both first accesses trap. -/
theorem overwrite {observe : Out D → O} (ext : Extensional observe)
    (key : Nat) (v v' : Cell)
    (k : PUnit → Free (Heap.container Nat Cell) (ExitVal HeapSig D × List Cell)) (t : Mem) :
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


abbrev Tail (D : Ctx Unit) := Free (Heap.container Nat Cell) (ExitVal HeapSig D × List Cell)

/-- Follow the relevant reply to each load. Keys may depend on earlier
replies. An absent load traps on both paths. -/
def Overwrites (key : Nat) : Tail D → Mem → Prop
  | .pure _, _ => False
  | .request (.store j _) _, _ => key = j
  | .request (.load j) k, t =>
    key ≠ j ∧ ∀ x, t j = some x → Overwrites key (k x) t

theorem throughLoads {observe : Out D → O} (ext : Extensional observe)
    (key : Nat) (v : Cell) (tail : Tail D) (t : Mem) (h : Overwrites key tail t) :
    Need observe key v tail t := by
  induction tail with
  | pure => exact False.elim h
  | request op k ih =>
    cases op with
    | store j x =>
      change key = j at h
      cases h
      exact overwrite ext key v x k t
    | load j =>
      rw [Overwrites] at h
      unfold Need
      have other := PMap.set_other t (Ne.symm h.1) v
      cases a : t key with
      | none =>
        change observe (.inl ()) = observe (Heap.afterLoad k (t j) t)
        cases b : t j with
        | none => rfl
        | some x =>
          have next := ih x (h.2 x b)
          unfold Need at next
          rw [a] at next
          exact next
      | some _ =>
        change observe (Heap.afterLoad k (t.set key v j) (t.set key v)) =
          observe (Heap.afterLoad k (t j) t)
        rw [other]
        cases b : t j with
        | none => rfl
        | some x =>
          have next := ih x (h.2 x b)
          unfold Need at next
          rw [a] at next
          exact next

private theorem preserveSafe {x y : Out D} (e : x.isLeft = y.isLeft)
    (ok : x ≠ .inl ()) : y ≠ .inl () := by
  intro bad
  cases bad
  cases x with
  | inl => exact ok rfl
  | inr => cases e

set_option backward.match.sparseCases false in
/-- Draining a unit reply needs no variable when the continuation drops it. -/
private def unitCut : Consumer HeapSig .eff .one D Γ → Command HeapSig .eff D Γ
  | .drop d => d
  | k => .cut .unit (Split.allRight Γ) k

private theorem unitEval (k : Consumer HeapSig .eff .one D Γ) (ρ : Env HeapSig Γ) :
    (unitCut k).eval ρ = k.eval ρ () := by
  cases k with
  | drop => rfl
  | covar | muTilde | dup =>
    dsimp only [unitCut, Command.eval]
    rw [Split.partitionAllRight]
    rfl

/-- The hole accepts a rule for the focused store with its original operands,
occurrence split and unit continuation. -/
abbrev StoreRule :=
  {A : Ty Unit} → {Γ Ξ Θ D : Ctx Unit} → Producer HeapSig (.tensor Key A) Γ →
    Split Γ Ξ Θ → Consumer HeapSig .eff .one D Ξ → Command HeapSig .eff D Θ

def write : StoreRule := fun p w k => .perform HeapOp.store p w k

def skip : StoreRule := fun p w k => .cut p w (.drop (unitCut k))

/-- The first store has a runtime payload. Deleting it leaves the exact
residual request tree, including all enclosing handlers. -/
structure Site (d : Command HeapSig .eff D Γ) where
  plug : StoreRule → Command HeapSig .eff D Γ
  rebuild : plug write = d
  operands : Env HeapSig Γ → Nat × Cell
  starts : ∀ ρ, let x := operands ρ
    d.eval ρ = Free.request (C := Eff HeapSig)
      ⟨HeapOp.store (A := x.2.1), (x.1, x.2.2)⟩ (fun _ => (plug skip).eval ρ)

variable {d : Command HeapSig .eff D Γ}

def Site.replacement (s : Site d) := s.plug skip

def Site.factor (s : Site d) : Hole.Factor s.plug d := ⟨write, s.rebuild⟩

private def root (p : Producer HeapSig (.tensor Key A) Γ) (w : Split Γ Ξ Θ)
    (k : Consumer HeapSig .eff .one D Ξ) :
    Site (.perform HeapOp.store p w k) where
  plug := fun rule => rule p w k
  rebuild := rfl
  operands ρ := let v := p.run (w.partition ρ).1; (v.1, ⟨A, v.2⟩)
  starts ρ := by
    dsimp only [skip, Command.eval, Consumer.eval]
    rw [unitEval]
    rfl

private def underJoin {body : Command HeapSig .eff (A :: D) Γ}
    (w : Split Γ Ξ Θ) (k : Consumer HeapSig .eff A D Ξ) (s : Site body) :
    Site (.join body w k) where
  plug := fun rule => .join (s.plug rule) w k
  rebuild := congrArg (fun child => Command.join child w k) s.rebuild
  operands ρ := s.operands (w.partition ρ).1
  starts ρ := by
    dsimp only [Command.eval]
    rw [s.starts]
    rfl

/-- A reused address can feed both stores through a single open input. -/
private def underDup {body : Command HeapSig .eff D (A :: A :: Ξ)}
    (p : Producer HeapSig A Γ) (w : Split Γ Ξ Θ) (s : Site body) :
    Site (.cut p w (.dup body)) where
  plug := fun rule => .cut p w (.dup (s.plug rule))
  rebuild := congrArg (fun child => Command.cut p w (.dup child)) s.rebuild
  operands ρ :=
    let r := w.partition ρ
    let v := p.run r.1
    s.operands ⟨v, v, r.2⟩
  starts ρ :=
    let r := w.partition ρ
    let v := p.run r.1
    s.starts ⟨v, v, r.2⟩

-- Vary the mode during structural recursion. The equality erases.
set_option backward.match.sparseCases false in
private def scan : {m : Mode} → {D Γ : Ctx Unit} → (d : Command HeapSig m D Γ) →
    (e : m = .eff) → Option (Site (e ▸ d))
  | _, _, _, .perform HeapOp.store p w k, _ => some (root p w k)
  | _, _, _, .cut p w (.dup body), rfl => (scan body rfl).map (underDup p w)
  | _, _, _, .join body w k, rfl => (scan body rfl).map (underJoin w k)
  | _, _, _, _, _ => none

/-- Follow joins and explicit sharing, retaining handlers for the obligation.
An initial load or publication ends this search. -/
def find (d : Command HeapSig .eff D Γ) := scan d rfl

theorem Site.lower (s : Site d) (ρ : Env HeapSig Γ) :
    let x := s.operands ρ
    d.lower ρ = Free.request (C := Heap.container Nat Cell)
      (.store x.1 x.2) (fun _ => s.replacement.lower ρ) := by
  unfold Command.lower
  rw [s.starts, lowerRequests]
  rfl

variable {input : I → Input Γ} {observe : Out D → O} {p : Program D input}

/-- The whole heap determines the observations. Sent-heap success of the
replacement is a separate obligation, since a changed read can redirect an access. -/
def Site.Need (s : Site d) (input : I → Input Γ) (observe : Out D → O) : Prop :=
  Safe input s.replacement ∧ ∀ i,
    let x := input i
    let v := s.operands x.env
    PrivateWrite.Need observe v.1 v.2 (s.replacement.lower x.env) x.whole

theorem Site.exactNeed (s : Site d) (input : I → Input Γ) (observe : Out D → O) :
    s.Need input observe ↔ Safe input s.replacement ∧ ∀ i,
      let x := input i
      observe (Heap.machine.run (d.lower x.env) x.whole) =
        observe (Heap.machine.run (s.replacement.lower x.env) x.whole) := by
  constructor
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    dsimp only
    rw [s.lower]
    exact h.2 i
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    have run := h.2 i
    dsimp only at run
    rw [s.lower] at run
    exact run

/-- A sufficient symbolic test for any extensional observer. Follow both
paths since permission concerns the sent heap and observation concerns the whole. -/
def Site.DisjointOverwrite (s : Site d) (input : I → Input Γ) : Prop :=
  ∀ i, let x := input i
       let k := (s.operands x.env).1
       let t := s.replacement.lower x.env
       Overwrites k t x.sent ∧ Overwrites k t x.whole

theorem Site.byOverwrite (s : Site p.val) (ext : Extensional observe)
    (h : s.DisjointOverwrite input) : s.Need input observe := by
  constructor
  · intro i
    have ok := p.property i
    rw [s.lower] at ok
    exact preserveSafe
      (throughLoads (observe := Sum.isLeft) (fun _ _ _ _ => rfl) _ _ _ _ (h i).1) ok
  · intro i
    exact throughLoads ext _ _ _ _ (h i).2

def Site.certify (s : Site p.val) (h : s.Need input observe) :
    Candidate (tests input observe) p :=
  ⟨⟨s.replacement, h.1⟩, (s.exactNeed input observe).mp h |>.2⟩

section Selection
variable (input : I → Input Γ) (observe : Out D → O)

def obligation : Option (Site d) → Prop
  | none => True
  | some s => s.Need input observe

/-- Discovery is independent of permission. A refutation or an unknown
answer preserves the original as the only choice. -/
def alternatives (p : Program D input) :
    (found : Option (Site p.val)) → Option (Decidable (obligation input observe found)) →
      List (Candidate (tests input observe) p)
  | none, _ | some _, none | some _, some (.isFalse _) => []
  | some s, some (.isTrue h) => [s.certify (p := p) h]

def select (p : Program D input) (found : Option (Site p.val))
    (check : Option (Decidable (obligation input observe found)))
    (cost : Command HeapSig .eff D Γ → Nat) :=
  Candidate.choose (fun c => cost c.val) (alternatives input observe p found check)

end Selection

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

variable (cost : Command HeapSig .eff D Γ → Nat) (pool : List (Candidate (tests input observe) p))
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
