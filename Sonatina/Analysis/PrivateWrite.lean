import Sonatina.Dialects.KVStorage
import Sonatina.Core.Choice

/-!
# Removing an overwritten private store

Factor a leading store, including one under a local join. Compare the
actual continuation on the two heap states and require that the new path
also succeeds without the caller frame. Disjoint reads followed by a
same-address overwrite give a sufficient criterion.
-/

set_option autoImplicit false
namespace Sonatina.Sequent.PrivateWrite
open Prelude Prelude.Container Sonatina.Binding
open FixedProvider (withResult actual runWithResult)

universe u v o q α β base pure eff

variable {O : Type o} {I : Type u}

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

private theorem preserveSafe {X : Type β} {x y : Unit ⊕ X} (e : x.isLeft = y.isLeft)
    (ok : x ≠ .inl ()) : y ≠ .inl () := by
  intro bad
  cases bad
  cases x with
  | inl => exact ok rfl
  | inr => cases e

section Residual

variable {L : Sig.{base,pure,eff}} {Γ₁ Φ Γ₂ Δ' : Ctx L.Base}

set_option backward.match.sparseCases false in
/-- Draining a unit reply needs no variable when the continuation drops it. -/
private def unitCut : Consumer L .one Φ Δ' → Command L Φ Δ'
  | .drop d => d
  | k => .cut .unit (Cover.allRight Φ) k

private theorem unitCutAcyclic (k : Consumer L .one Φ Δ') (ha : k.isAcyclic) :
    (unitCut k).isAcyclic := by
  cases k <;> exact ha

/-- Retain exactly the uses of the continuation, including those shared
with the operands of the eliminated operation. -/
def residual (w : Cover Γ₁ Φ Γ₂) (k : Consumer L .one Φ Δ')
    (ha : k.isAcyclic) : Thinned (Acyclic.onInputs L Δ') Γ₂ :=
  ⟨_, w.thinRight, unitCut k, unitCutAcyclic k ha⟩

private theorem evalResidual (M : Model L) {Z} (j : Thin Δ' Z) (w : Cover Γ₁ Φ Γ₂) (k : Consumer L .one Φ Δ')
    (ha : k.isAcyclic) (ρ : Env M.ValBase Γ₂) :
    (residual w k ha).term.val.evalAcyclicIn M j (residual w k ha).term.property
      ((residual w k ha).thin.select ρ) = k.evalAcyclicIn M j ha (w.split ρ).2 ⟨⟩ := by
  dsimp only [residual]
  rw [w.selectRight]
  cases k with
  | drop => rfl
  | loop => exact False.elim ha
  | covar | muTilde =>
    dsimp only [unitCut, Command.evalAcyclicIn]
    rw [Cover.splitAllRight]
    rfl

/-- Factor an actual leading unit-returning operation in the free model.
Both the observed request and the candidate continuation use the original
cover. Whether the operation may be removed still depends on the observer. -/
theorem peelIn {Z} (j : Thin Δ' Z) {B : Ty L.Base} (V : L.Base → Type v) (ops : PureOp L V)
    (op : L.Eff B .one) (p : Producer L B Γ₁) (w : Cover Γ₁ Φ Γ₂)
    (k : Consumer L .one Φ Δ') (ha : k.isAcyclic) (ρ : Env V Γ₂) :
    let rest := residual w k ha
    (Command.perform op p w k).evalFreeIn V ops j ha ρ =
      Free.request (C := Eff L.Base L.Eff V) ⟨op, p.evalVal V ops (w.split ρ).1⟩
        (fun _ => rest.term.val.evalFreeIn V ops j rest.term.property (rest.thin.select ρ)) :=
  congrArg (fun t => Free.request (C := Eff L.Base L.Eff V)
    ⟨op, p.evalVal V ops (w.split ρ).1⟩ (fun _ => t))
    (evalResidual (Model.free L V ops) j w k ha ρ).symm

theorem peel {B : Ty L.Base} (V : L.Base → Type v) (ops : PureOp L V)
    (op : L.Eff B .one) (p : Producer L B Γ₁) (w : Cover Γ₁ Φ Γ₂)
    (k : Consumer L .one Φ Δ') (ha : k.isAcyclic) (ρ : Env V Γ₂) :
    let rest := residual w k ha
    (Command.perform op p w k).evalFree V ops ha ρ =
      Free.request (C := Eff L.Base L.Eff V) ⟨op, p.evalVal V ops (w.split ρ).1⟩
        (fun _ => rest.term.val.evalFree V ops rest.term.property (rest.thin.select ρ)) :=
  peelIn (.id _) V ops op p w k ha ρ

end Residual

variable {L : Sig.{base,pure,eff}} {V : L.Base → Type v} {ops : PureOp L V}
    {C : Type α} {Δ Γ Ξ Θ : Ctx L.Base} {A : Ty L.Base}

abbrev Code (L : Sig) (Γ Δ : Ctx L.Base) := Thinned (Acyclic.onInputs L Δ) Γ

/-- Recognizers propose an operation and recover its runtime key and cell.
Discovery only inspects syntax. Certification separately checks the request semantics. -/
abbrev Recognizer (L : Sig) (V : L.Base → Type v) (C : Type α) :=
  {B : Ty L.Base} → L.Eff B .one → Option (Val V B → Nat × C)

/-- The selected injection identifies the intended store even in a coproduct
containing two identical slices. -/
def recognize {k v : L.Base} (cap : StoreCap k v L.Eff)
    (key : V k → Nat) (cell : V v → C) : Recognizer L V C :=
  fun op => match cap.project op with
  | some .store => some (fun x => (key x.1, cell x.2))
  | none => none

variable {scan : Recognizer L V C}

structure Lowering (scan : Recognizer L V C) where
  Result : Type v → Type β
  run : {X : Type v} → Free (Eff L.Base L.Eff V) X → Free (Heap.container Nat C) (Result X)
  store : ∀ {B : Ty L.Base} (op : L.Eff B .one) f, scan op = some f →
    ∀ {X : Type v} (x : Val V B) (k : Val V .one → Free (Eff L.Base L.Eff V) X),
      run (.request (C := Eff L.Base L.Eff V) ⟨op,x⟩ k) =
        .request (C := Heap.container Nat C) (.store (f x).1 (f x).2) (fun _ => run (k ⟨⟩))

/-- A store rule receives the operation, its operands, cover and unit continuation. -/
abbrev StoreRule (L : Sig) :=
  {A : Ty L.Base} → L.Eff A .one → {Γ Ξ Θ Δ : Ctx L.Base} → Producer L A Γ →
    Cover Γ Ξ Θ → (k : Consumer L .one Ξ Δ) → k.isAcyclic → Code L Θ Δ

def write : StoreRule L := fun op _ _ _ _ p w k ha => .full ⟨.perform op p w k, ha⟩

def skip : StoreRule L := fun _ _ _ _ _ _ w k ha => residual w k ha

def treeIn {Z} (j : Thin Δ Z) (V : L.Base → Type v) (ops : PureOp L V) (d : Code L Γ Δ) (ρ : Env V Γ) :=
  d.term.val.evalFreeIn V ops j d.term.property (d.thin.select ρ)

abbrev tree (V : L.Base → Type v) (ops : PureOp L V) (d : Code L Γ Δ) (ρ : Env V Γ) :=
  treeIn (.id _) V ops d ρ

/-- Deleting a store leaves its exact residual request tree, including
any enclosing handlers. -/
structure Site (scan : Recognizer L V C) (ops : PureOp L V) (d : Code L Γ Δ) where
  plug : StoreRule L → Code L Γ Δ
  rebuild : plug write = d
  operands : Env V Γ → Nat × C
  starts : ∀ {Z} (j : Thin Δ Z) ρ, ∃ (B : Ty L.Base) (op : L.Eff B .one) (f : Val V B → Nat × C) (x : Val V B),
    scan op = some f ∧ operands ρ = f x ∧
    treeIn j V ops d ρ = Free.request (C := Eff L.Base L.Eff V) ⟨op,x⟩ (fun _ => treeIn j V ops (plug skip) ρ)

variable {d : Code L Γ Δ}

def Site.replacement (s : Site scan ops d) := s.plug skip

private def root (op : L.Eff A .one) (f) (ok : scan op = some f) (p : Producer L A Γ)
    (w : Cover Γ Ξ Θ) (k : Consumer L .one Ξ Δ) (ha : k.isAcyclic) :
    Site scan ops (.full ⟨.perform op p w k, ha⟩) where
  plug := fun rule => rule op p w k ha
  rebuild := rfl
  operands ρ := f (p.evalVal V ops (w.split ρ).1)
  starts j ρ := by
    refine ⟨_,op, f, p.evalVal V ops (w.split ρ).1, ok, rfl, ?_⟩
    dsimp only [treeIn, Thinned.full]
    rw [Thin.selectId]
    exact peelIn j V ops op p w k ha ρ

variable {Δ₁ Δ₂ : Ctx L.Base}

/-- Propagate support loss only along the path to the focused store. An
input still used by the enclosing handler remains live. -/
private def rejoinCode (u : Cover Δ₁ Δ₂ Δ) (w : Cover Γ Ξ Θ) (k : Consumer L A Ξ Δ₂) (hk : k.isAcyclic)
    (x : Code L Γ (A :: Δ₁)) : Code L Θ Δ :=
  let v := w.thinL x.thin
  ⟨v.1, v.2.1, .join x.term.val v.2.2 u k, x.term.property, hk⟩

private def underJoin {body : Command L Γ (A :: Δ₁)}
    (u : Cover Δ₁ Δ₂ Δ) (w : Cover Γ Ξ Θ) (k : Consumer L A Ξ Δ₂) (hk : k.isAcyclic)
    {ha : body.isAcyclic} (s : Site scan ops (.full ⟨body, ha⟩)) :
    Site scan ops (.full ⟨.join body w u k, ha, hk⟩) where
  plug := fun rule => rejoinCode u w k hk (s.plug rule)
  rebuild := by
    rw [s.rebuild]
    dsimp only [treeIn, Thinned.full, rejoinCode]
    rw [Cover.thinL, Thin.idComp, Cover.coprod]
  operands ρ := s.operands (w.split ρ).1
  starts j ρ := by
    obtain ⟨_,op,f,x,ok,e,h⟩ := s.starts (.keep (u.thinLeft.comp j)) (w.split ρ).1
    refine ⟨_,op,f,x,ok,e,?_⟩
    dsimp only [treeIn, Thinned.full] at h
    rw [Thin.selectId] at h
    dsimp only [treeIn, Thinned.full, rejoinCode, Command.evalFreeIn, Command.evalAcyclicIn]
    rw [Thin.selectId, w.selectThinL]
    exact congrArg (fun x => resume (Model.free L V ops) x (k.evalAcyclicIn (Model.free L V ops) (u.thinRight.comp j) hk (w.split ρ).2)) h

set_option backward.match.sparseCases false in
private def leading (scan : Recognizer L V C) (ops : PureOp L V) : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) →
    (ha : d.isAcyclic) → Option (Site scan ops (.full ⟨d, ha⟩))
  | _, _, .perform (B := .one) op p w k, ha =>
    match eq : scan op with
    | some f => some (root op f eq p w k ha)
    | none => none
  | _, _, .join body w u k, ha => (leading scan ops body ha.1).map (underJoin u w k ha.2)
  | _, _, _, _ => none

private def embed (t : Thin Γ Θ) (x : Code L Γ Δ) : Code L Θ Δ :=
  ⟨_, x.thin.comp t, x.term⟩

private def Site.weaken {body : Acyclic L Γ Δ} (s : Site scan ops (.full body)) (t : Thin Γ Θ) :
    Site scan ops (Δ := Δ) ⟨Γ, t, body⟩ where
  plug := fun rule => embed t (s.plug rule)
  rebuild := by
    rw [s.rebuild]
    dsimp only [embed, Thinned.full]
    rw [Thin.idComp]
  operands ρ := s.operands (t.select ρ)
  starts j ρ := by
    obtain ⟨_,op,f,x,ok,e,h⟩ := s.starts j (t.select ρ)
    refine ⟨_,op,f,x,ok,e,?_⟩
    dsimp only [treeIn, Thinned.full] at h
    rw [Thin.selectId] at h
    dsimp only [treeIn, embed]
    rw [Thin.selectComp]
    exact h

/-- Follow enclosing joins to a leading store. The search can resume
after a previous rewrite has already removed inputs. -/
def find (scan : Recognizer L V C) (ops : PureOp L V) (d : Code L Γ Δ) : Option (Site scan ops d) :=
  (leading scan ops d.term.val d.term.property).map (fun s => s.weaken d.thin)

variable {low : Lowering scan}

def Lowering.eval (low : Lowering scan) (ops : PureOp L V) (d : Code L Γ Δ) (ρ : Env V Γ) :=
  low.run (tree V ops d ρ)

theorem Site.lower (s : Site scan ops d) (low : Lowering scan) (ρ : Env V Γ) :
    let x := s.operands ρ
    low.eval ops d ρ = Free.request (C := Heap.container Nat C)
      (.store x.1 x.2) (fun _ => low.eval ops s.replacement ρ) := by
  unfold Lowering.eval tree
  obtain ⟨_,op,_,x,ok,eq,t⟩ := s.starts (.id _) ρ
  rw [t,eq]
  exact low.store op _ ok x _

abbrev Out (low : Lowering scan) (Δ : Ctx L.Base) :=
  Unit ⊕ (low.Result (ExitVal V Δ) × Heap Nat C)

structure Input {S : Type base} (V : S → Type v) (C : Type α) (Γ : Ctx S) where
  env : Env V Γ
  sent : Heap Nat C
  frame : Heap Nat C
  whole : Heap Nat C
  split : PRSA.Sep sent frame whole

def Safe (low : Lowering scan) (ops : PureOp L V) (input : I → Input V C Γ) (d : Code L Γ Δ) : Prop :=
  ∀ i, Heap.machine.run (low.eval ops d (input i).env) (input i).sent ≠ .inl ()

abbrev Program (low : Lowering scan) (ops : PureOp L V) (Δ : Ctx L.Base) (input : I → Input V C Γ) :=
  {d : Code L Γ Δ // Safe low ops input d}

def tests (low : Lowering scan) (ops : PureOp L V) (input : I → Input V C Γ)
    (observe : Out low Δ → O) : Contextual.Tests (Program low ops Δ input) O :=
  .ofEq I fun i p => observe (Heap.machine.run (low.eval ops p.val (input i).env) (input i).whole)

variable {input : I → Input V C Γ} {observe : Out low Δ → O} {p : Program low ops Δ input}

/-- The whole heap determines the observations. Sent-heap success of the
replacement is a separate obligation, since a changed read can redirect an access. -/
def Site.Need (s : Site scan ops d) (low : Lowering scan) (input : I → Input V C Γ) (observe : Out low Δ → O) : Prop :=
  Safe low ops input s.replacement ∧ ∀ i,
    let x := input i
    let v := s.operands x.env
    PrivateWrite.Need observe v.1 v.2 (low.eval ops s.replacement x.env) x.whole

theorem Site.exactNeed (s : Site scan ops d) (low : Lowering scan) (input : I → Input V C Γ) (observe : Out low Δ → O) :
    s.Need low input observe ↔ Safe low ops input s.replacement ∧ ∀ i,
      let x := input i
      observe (Heap.machine.run (low.eval ops d x.env) x.whole) =
        observe (Heap.machine.run (low.eval ops s.replacement x.env) x.whole) := by
  constructor
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    dsimp only
    rw [s.lower low]
    exact h.2 i
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    have run := h.2 i
    dsimp only at run
    rw [s.lower low] at run
    exact run

/-- A sufficient symbolic test for any extensional observer. Follow both
paths since permission concerns the sent heap and observation concerns the whole. -/
def Site.DisjointOverwrite (s : Site scan ops d) (low : Lowering scan) (input : I → Input V C Γ) : Prop :=
  ∀ i, let x := input i
       let k := (s.operands x.env).1
       let t := low.eval ops s.replacement x.env
       Overwrites k t x.sent ∧ Overwrites k t x.whole

theorem Site.byOverwrite (s : Site scan ops p.val) (ext : Extensional observe)
    (h : s.DisjointOverwrite low input) : s.Need low input observe := by
  constructor
  · intro i
    have ok := p.property i
    rw [s.lower low] at ok
    exact preserveSafe
      (throughLoads (observe := Sum.isLeft) (fun _ _ _ _ => rfl) _ _ _ _ (h i).1) ok
  · intro i
    exact throughLoads ext _ _ _ _ (h i).2

def Site.certify (s : Site scan ops p.val) (h : s.Need low input observe) :
    Candidate (tests low ops input observe) p :=
  ⟨⟨s.replacement, h.1⟩, (s.exactNeed low input observe).mp h |>.2⟩

section Selection
variable (low : Lowering scan) (input : I → Input V C Γ) (observe : Out low Δ → O)

def obligation : Option (Site scan ops d) → Prop
  | none => True
  | some s => s.Need low input observe

/-- Discovery is independent of permission. A refutation or an unknown
answer preserves the original as the only choice. -/
def alternatives (p : Program low ops Δ input) :
    (found : Option (Site scan ops p.val)) → Option (Decidable (obligation low input observe found)) →
      List (Candidate (tests low ops input observe) p)
  | none, _ | some _, none | some _, some (.isFalse _) => []
  | some s, some (.isTrue h) => [s.certify (p := p) h]

def select (p : Program low ops Δ input) (found : Option (Site scan ops p.val))
    (check : Option (Decidable (obligation low input observe found)))
    (cost : Code L Γ Δ → Nat) :=
  Candidate.choose (fun c => cost c.val) (alternatives low input observe p found check)

end Selection

/-- The exact same caller frame is present on return. -/
def rejoin (p : Program low ops Δ input) (i : I) :
    let x := input i
    let code := low.eval ops p.val x.env
    (r : {r // Heap.machine.run code x.sent = .inr r}) ×
      LocalStep x.frame r.val (Heap.machine.run code x.whole) := by
  let x := input i
  let code := low.eval ops p.val x.env
  have h := Heap.machineLocal.run code x.split
  cases e : Heap.machine.run code x.sent with
  | inl u => exact (p.property i e).elim
  | inr r =>
    rw [e] at h
    exact ⟨⟨r, e⟩, h.down⟩

/-- Check every intermediate load and store, including those whose result
is dropped. -/
@[inline] def access (p : Program low ops Δ input) (i : I) :
    FreeDep (FixedProvider.along (Heap.outside (input i).frame) Heap.machine)
      (fun _ => Unit) ((low.eval ops p.val (input i).env).thread (input i).whole) :=
  Heap.avoids _ (input i).split (rejoin p i).1.property

variable (cost : Code L Γ Δ → Nat) (pool : List (Candidate (tests low ops input observe) p))
  (i : I) (Q : O → Type q) (receipt : Q ((tests low ops input observe).observe i p))

/-- Install the transported receipt at the end of the winner's own access proof. -/
def verifySelected :
    let x := input i
    let winner := (Candidate.choose (fun c => cost c.val) pool).winner
    FreeDep (FixedProvider.along (Heap.outside x.frame) Heap.machine) (fun r => Q (observe r))
      ((low.eval ops winner.term.val x.env).thread x.whole) :=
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
