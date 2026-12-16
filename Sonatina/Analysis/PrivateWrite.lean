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

universe u v o α β base pure eff
abbrev Mem := Heap Nat Cell
abbrev Out (D : Ctx Unit) := Unit ⊕ ((ExitVal HeapVal D × List Cell) × Mem)

variable {D Γ Ξ Θ : Ctx Unit} {A : Ty Unit} {O : Type o} {I : Type u}

/-- A family of these inputs can vary the operands and both parts of the heap. -/
structure Input (Γ : Ctx Unit) where
  env : Env HeapVal Γ
  sent : Mem
  frame : Mem
  whole : Mem
  split : PRSA.Sep sent frame whole

abbrev Code (D : Ctx Unit) := Thinned (Acyclic HeapSig D)

def Safe (input : I → Input Γ) (d : Code D Γ) : Prop :=
  ∀ i, Heap.machine.run (d.lower (input i).env) (input i).sent ≠ .inl ()

abbrev Program (D : Ctx Unit) (input : I → Input Γ) :=
  {d : Code D Γ // Safe input d}

def tests (input : I → Input Γ) (observe : Out D → O) :
    Contextual.Tests (Program D input) O where
  Test := I
  observe i p := observe (Heap.machine.run (p.val.lower (input i).env) (input i).whole)

section HeapRule

variable {V : Type α} {X : Type β}

/-- Observations may inspect every exit, publication and heap lookup. -/
def Extensional (observe : Unit ⊕ (X × Heap Nat V) → O) : Prop :=
  ∀ v (s t : Heap Nat V), (∀ j, s j = t j) → observe (.inr (v, s)) = observe (.inr (v, t))

private theorem congrRun {observe : Unit ⊕ (X × Heap Nat V) → O} (ext : Extensional observe)
    (x : Free (Heap.container Nat V) X) (s t : Heap Nat V)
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
def Need (observe : Unit ⊕ (X × Heap Nat V) → O) (key : Nat) (v : V)
    (tail : Free (Heap.container Nat V) X) (t : Heap Nat V) : Prop :=
  observe (Heap.afterStore (fun _ => tail) (t key) (t.set key v)) =
    observe (Heap.machine.run tail t)

/-- The second write supplies the same heap, pointwise, to any continuation.
If the key is absent, both first accesses trap. -/
theorem overwrite {observe : Unit ⊕ (X × Heap Nat V) → O} (ext : Extensional observe)
    (key : Nat) (v v' : V)
    (k : PUnit.{α + 1} → Free (Heap.container Nat V) X) (t : Heap Nat V) :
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

/-- Follow the relevant reply to each load. Keys may depend on earlier
replies. An absent load traps on both paths. -/
def Overwrites (key : Nat) : Free (Heap.container Nat V) X → Heap Nat V → Prop
  | .pure _, _ => False
  | .request (.store j _) _, _ => key = j
  | .request (.load j) k, t =>
    key ≠ j ∧ ∀ x, t j = some x → Overwrites key (k x) t

theorem throughLoads {observe : Unit ⊕ (X × Heap Nat V) → O} (ext : Extensional observe)
    (key : Nat) (v : V) (tail : Free (Heap.container Nat V) X) (t : Heap Nat V) (h : Overwrites key tail t) :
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

end HeapRule

private theorem preserveSafe {x y : Out D} (e : x.isLeft = y.isLeft)
    (ok : x ≠ .inl ()) : y ≠ .inl () := by
  intro bad
  cases bad
  cases x with
  | inl => exact ok rfl
  | inr => cases e

section Residual

variable {L : Sig.{base,pure,eff}} {Δ Φ Ω D' : Ctx L.Base}

set_option backward.match.sparseCases false in
/-- Draining a unit reply needs no variable when the continuation drops it. -/
private def unitCut : Consumer L .one D' Φ → Command L D' Φ
  | .drop d => d
  | k => .cut .unit (Cover.allRight Φ) k

private theorem unitCutAcyclic (k : Consumer L .one D' Φ) (ha : k.isAcyclic) :
    (unitCut k).isAcyclic := by
  cases k <;> exact ha

/-- Retain exactly the uses of the continuation, including those shared
with the operands of the eliminated operation. -/
def residual (w : Cover Δ Φ Ω) (k : Consumer L .one D' Φ)
    (ha : k.isAcyclic) : Thinned (Acyclic L D') Ω :=
  ⟨_, w.thinRight, unitCut k, unitCutAcyclic k ha⟩

private theorem evalResidual (M : Model L) (w : Cover Δ Φ Ω) (k : Consumer L .one D' Φ)
    (ha : k.isAcyclic) (ρ : Env M.ValBase Ω) :
    (residual w k ha).term.val.evalAcyclic M (residual w k ha).term.property
      ((residual w k ha).thin.select ρ) = k.evalAcyclic M ha (w.split ρ).2 ⟨⟩ := by
  dsimp only [residual]
  rw [w.selectRight]
  cases k with
  | drop => rfl
  | covar | muTilde =>
    dsimp only [unitCut, Command.evalAcyclic]
    rw [Cover.splitAllRight]
    rfl

/-- Factor an actual leading unit-returning operation in the free model.
Both the observed request and the candidate continuation use the original
cover. Whether the operation may be removed still depends on the observer. -/
theorem peel {B : Ty L.Base} (V : L.Base → Type v) (ops : PureOp L V)
    (op : L.Eff B .one) (p : Producer L B Δ) (w : Cover Δ Φ Ω)
    (k : Consumer L .one D' Φ) (ha : k.isAcyclic) (ρ : Env V Ω) :
    let rest := residual w k ha
    (Command.perform op p w k).evalFree V ops ha ρ =
      Free.request (C := Eff L V) ⟨op, p.evalVal V ops (w.split ρ).1⟩
        (fun _ => rest.term.val.evalFree V ops rest.term.property (rest.thin.select ρ)) :=
  congrArg (fun t => Free.request (C := Eff L V)
    ⟨op, p.evalVal V ops (w.split ρ).1⟩ (fun _ => t))
    (evalResidual (Model.free L V ops) w k ha ρ).symm

end Residual

/-- A store rule receives the actual operands, their cover and the unit
continuation. Its result can use a smaller support than the source. -/
abbrev StoreRule :=
  {A : Ty Unit} → {Γ Ξ Θ D : Ctx Unit} → Producer HeapSig (.tensor Key A) Γ →
    Cover Γ Ξ Θ → (k : Consumer HeapSig .one D Ξ) → k.isAcyclic → Code D Θ

def write : StoreRule := fun p w k ha => .full ⟨.perform HeapEff.store p w k, ha⟩

/-- Select just the continuation's inputs, including each shared occurrence. -/
def skip : StoreRule := fun _ w k ha => residual w k ha

/-- The first store has a runtime payload. Deleting it leaves the exact
residual request tree, including all enclosing handlers. -/
structure Site (d : Code D Γ) where
  plug : StoreRule → Code D Γ
  rebuild : plug write = d
  operands : Env HeapVal Γ → Nat × Cell
  starts : ∀ ρ, let x := operands ρ
    d.term.val.evalFree HeapVal HeapPure.eval d.term.property (d.thin.select ρ) =
      Free.request (C := Eff HeapSig HeapVal) ⟨HeapEff.store (A := x.2.1), (x.1, x.2.2)⟩
        (fun _ => (plug skip).term.val.evalFree HeapVal HeapPure.eval (plug skip).term.property
          ((plug skip).thin.select ρ))

variable {d : Code D Γ}

def Site.replacement (s : Site d) := s.plug skip

def Site.factor (s : Site d) : Hole.Factor s.plug d := ⟨write, s.rebuild⟩

private def root (p : Producer HeapSig (.tensor Key A) Γ) (w : Cover Γ Ξ Θ)
    (k : Consumer HeapSig .one D Ξ) (ha : k.isAcyclic) :
    Site (.full ⟨.perform HeapEff.store p w k, ha⟩) where
  plug := fun rule => rule p w k ha
  rebuild := rfl
  operands ρ := let v := p.eval HeapModel.toModel (w.split ρ).1; (v.1, ⟨A, v.2⟩)
  starts ρ := by
    dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact peel HeapVal HeapPure.eval HeapEff.store p w k ha ρ

/-- Propagate support loss only along the path to the focused store. An
input still used by the enclosing handler remains live. -/
private def rejoinCode (w : Cover Γ Ξ Θ) (k : Consumer HeapSig A D Ξ) (hk : k.isAcyclic)
    (x : Code (A :: D) Γ) : Code D Θ :=
  let u := w.thinL x.thin
  ⟨u.1, u.2.1, .join x.term.val u.2.2 k, x.term.property, hk⟩

private def underJoin {body : Command HeapSig (A :: D) Γ}
    (w : Cover Γ Ξ Θ) (k : Consumer HeapSig A D Ξ) (hk : k.isAcyclic)
    {ha : body.isAcyclic} (s : Site (.full ⟨body, ha⟩)) :
    Site (.full ⟨.join body w k, ha, hk⟩) where
  plug := fun rule => rejoinCode w k hk (s.plug rule)
  rebuild := by
    rw [s.rebuild]
    dsimp only [Thinned.full, rejoinCode]
    rw [Cover.thinL, Thin.idComp, Cover.coprod]
  operands ρ := s.operands (w.split ρ).1
  starts ρ := by
    have h := s.starts (w.split ρ).1
    dsimp only [Thinned.full] at h
    rw [Thin.selectId] at h
    dsimp only [Thinned.full, rejoinCode, Command.evalFree, Command.evalAcyclic]
    rw [Thin.selectId, w.selectThinL]
    exact congrArg (fun x => resume HeapModel.toModel x (k.evalAcyclic HeapModel.toModel hk (w.split ρ).2)) h

set_option backward.match.sparseCases false in
private def leading : {D Γ : Ctx Unit} → (d : Command HeapSig D Γ) →
    (ha : d.isAcyclic) → Option (Site (.full ⟨d, ha⟩))
  | _, _, .perform HeapEff.store p w k, ha => some (root p w k ha)
  | _, _, .join body w k, ha => (leading body ha.1).map (underJoin w k ha.2)
  | _, _, _, _ => none

private def embed (t : Thin Γ Θ) (x : Code D Γ) : Code D Θ :=
  ⟨_, x.thin.comp t, x.term⟩

private def Site.weaken {body : Acyclic HeapSig D Γ} (s : Site (.full body)) (t : Thin Γ Θ) :
    Site (D := D) ⟨Γ, t, body⟩ where
  plug := fun rule => embed t (s.plug rule)
  rebuild := by
    rw [s.rebuild]
    dsimp only [embed, Thinned.full]
    rw [Thin.idComp]
  operands ρ := s.operands (t.select ρ)
  starts ρ := by
    have h := s.starts (t.select ρ)
    dsimp only [Thinned.full] at h
    rw [Thin.selectId] at h
    dsimp only [embed]
    rw [Thin.selectComp]
    exact h

/-- Follow enclosing joins to a leading store. The search can resume
after a previous rewrite has already removed inputs. -/
def find (d : Code D Γ) : Option (Site d) :=
  (leading d.term.val d.term.property).map (fun s => s.weaken d.thin)

theorem Site.lower (s : Site d) (ρ : Env HeapVal Γ) :
    let x := s.operands ρ
    d.lower ρ = Free.request (C := Heap.container Nat Cell)
      (.store x.1 x.2) (fun _ => s.replacement.lower ρ) :=
  congrArg (fun x => lowerRequests x []) (s.starts ρ)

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
    (cost : Code D Γ → Nat) :=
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

variable (cost : Code D Γ → Nat) (pool : List (Candidate (tests input observe) p))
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
