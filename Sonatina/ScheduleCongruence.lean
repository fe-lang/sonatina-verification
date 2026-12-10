import Prelude
import Sonatina.RegionRun
import Sonatina.StateSeparation
import Sonatina.HeapMachine

/-!
# Schedule independence via `Free.Congruence` up to `PRSA.Eqv`

Constructive schedule independence and precondition-relative commutation over proof-relevant
separation algebras (`PRSA`), reusing `Prelude.Container.Free.Congruence` directly:

- `ResultEqv`: equivalence of machine results `E ⊕ (α × R)` with `Identity` on halts/values
  and `PRSA.Eqv` on final runtimes.
- `eqvCongruenceOn` / `eqvCongruence`: inhabit `Prelude.Container.Free.Congruence` for any
  machine `m` and `m`-preserved runtime invariant `I`.
- `eqvRequestGuarded`: congruence under `.request a k` propagating output postconditions into
  continuations.
- `localCommute`: generic precondition-relative commutation for any functional `[PRSA R]` and
  local `PRSA.Eqv`-respecting machine `m`.
- `partialCommute`: instantiates `localCommute` via `pmapSepRestrict` to inhabit
  `(eqvCongruenceOn sem.partialMachine inv).Commute` for operations with disjoint footprints,
  directly enabling `Prelude.Container.Free.Congruence.Commute.past` and `Commute.bind`.
- Dynamic-tier `Heap.machine` write-write commutation (`heapStoreStoreCommute`) up to
  `PRSA.Eqv`.
- General topological-schedule independence (`schedulesEqv`): any two valid schedules of a
  straight-line op-only RVSDG region with linear effect tokens yield equivalent `Free` trees in
  `eqvCongruenceOn sem.partialMachine inv`.

Every declaration in this module is axiom-free.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container Sonatina.ListNat
open scoped Prelude

/-! ### 1. Result equivalence and `Free.Congruence` up to `PRSA.Eqv` -/

/-- Two machine results are equivalent up to `PRSA.Eqv` on the final runtime. -/
def ResultEqv {R : Type} [PRSA R] {E α : Type} : E ⊕ (α × R) → E ⊕ (α × R) → Type
  | .inl e₁, .inl e₂ => e₁ ≡ e₂
  | .inr y₁, .inr y₂ => (y₁.1 ≡ y₂.1) × PRSA.Eqv y₁.2 y₂.2
  | .inl _, .inr _ => Empty
  | .inr _, .inl _ => Empty

namespace ResultEqv

variable {R : Type} [PRSA R] {E α : Type}

def refl : (x : E ⊕ (α × R)) → ResultEqv x x
  | .inl _ => Identity.refl
  | .inr y => ⟨Identity.refl, PRSA.eqvRefl y.2⟩

def ofIdentity {x y : E ⊕ (α × R)} (h : x ≡ y) : ResultEqv x y :=
  Identity.ind (fun z _ => ResultEqv x z) (refl x) h

def symm : {x y : E ⊕ (α × R)} → ResultEqv x y → ResultEqv y x
  | .inl _, .inl _, h => Identity.symm h
  | .inr _, .inr _, h => ⟨Identity.symm h.1, PRSA.eqvSymm h.2⟩
  | .inl _, .inr _, h => h.elim
  | .inr _, .inl _, h => h.elim

def trans : {x y z : E ⊕ (α × R)} → ResultEqv x y → ResultEqv y z → ResultEqv x z
  | .inl _, .inl _, .inl _, h₁, h₂ => Identity.trans h₁ h₂
  | .inr _, .inr _, .inr _, h₁, h₂ => ⟨Identity.trans h₁.1 h₂.1, PRSA.eqvTrans h₁.2 h₂.2⟩
  | .inl _, .inl _, .inr _, _, h₂ => h₂.elim
  | .inl _, .inr _, _, h₁, _ => h₁.elim
  | .inr _, .inl _, _, h₁, _ => h₁.elim
  | .inr _, .inr _, .inl _, _, h₂ => h₂.elim

def transportLeft {x x' y : E ⊕ (α × R)} (e : x ≡ x') (h : ResultEqv x' y) : ResultEqv x y :=
  Identity.transport (fun z => ResultEqv z y) e.symm h

def transportRight {x y y' : E ⊕ (α × R)} (e : y ≡ y') (h : ResultEqv x y') : ResultEqv x y :=
  Identity.transport (fun z => ResultEqv x z) e.symm h

end ResultEqv

/-- A machine respects `PRSA.Eqv` when equivalent runtimes yield equivalent responses. -/
def RespectsEqv {C : Container.{0, 0}} {R : Type} [PRSA R] {E : Type}
    (m : Machine C R E) : Type :=
  (a : C.Shape) → {p q : R} → PRSA.Eqv p q → ResultEqv (m (a, p)) (m (a, q))

private def respectsEqvResume {C : Container.{0, 0}} {R : Type} [PRSA R] {E α β : Type}
    {m : Machine C R E} {k : β → Free C α}
    (ih : (b : β) → {p q : R} → PRSA.Eqv p q → ResultEqv (m.run (k b) p) (m.run (k b) q)) :
    (x y : E ⊕ (β × R)) → ResultEqv x y →
      ResultEqv ((Free.resume (E := E) k x).run m) ((Free.resume (E := E) k y).run m)
  | .inl _, .inl _, h => h
  | .inr a, .inr b, h =>
      Identity.transport
        (fun z => ResultEqv (m.run (k a.1) a.2) (m.run (k z) b.2))
        h.1
        (ih a.1 h.2)
  | .inl _, .inr _, h => h.elim
  | .inr _, .inl _, h => h.elim

/-- Runs on a machine respecting `PRSA.Eqv` preserve `PRSA.Eqv`. -/
def respectsEqvRun {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    {m : Machine C R E} (resp : RespectsEqv m) :
    (x : Free C α) → {p q : R} → PRSA.Eqv p q → ResultEqv (m.run x p) (m.run x q)
  | .pure _, _, _, eqv => ⟨Identity.refl, eqv⟩
  | .request a k, p, q, eqv =>
      respectsEqvResume (m := m) (k := k) (fun b {_ _} eqv' => respectsEqvRun resp (k b) eqv')
        (m (a, p)) (m (a, q)) (resp a eqv)

/-- An invariant of a machine runtime: preserved by every non-halting step. -/
def Preserves {C : Container.{0, 0}} {R E : Type} (m : Machine C R E)
    (I : R → Type) : Type :=
  (a : C.Shape) → (p : R) → I p → (i : C.Pos a) → (p' : R) → m (a, p) ≡ .inr (i, p') → I p'

private def eqvRequestStep {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    {m : Machine C R E} {I : R → Type} (inv : Preserves m I)
    (a : C.Shape) {k k' : C.Pos a → Free C α}
    (next : (i : C.Pos a) → (p : R) → I p → ResultEqv (m.run (k i) p) (m.run (k' i) p))
    (p : R) (hp : I p) :
    (out : E ⊕ (C.Pos a × R)) → m (a, p) ≡ out →
      ResultEqv ((Free.resume (E := E) k out).run m) ((Free.resume (E := E) k' out).run m)
  | .inl _, _ => Identity.refl
  | .inr y, h => next y.1 y.2 (inv a p hp y.1 y.2 h)

/-- Congruence of computations on a machine up to `PRSA.Eqv`, restricted to a preserved
runtime invariant `I`. -/
def eqvCongruenceOn {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    (m : Machine C R E) {I : R → Type} (inv : Preserves m I) : Free.Congruence.{0, 0, 0, 0} C α where
  Rel x y := (p : R) → I p → ResultEqv (m.run x p) (m.run y p)
  agree h p _ := ResultEqv.ofIdentity (Machine.runCongr h (Homotopy.refl m) p)
  symm h p hp := ResultEqv.symm (h p hp)
  trans h k p hp := ResultEqv.trans (h p hp) (k p hp)
  request a _ _ next p hp := eqvRequestStep inv a next p hp (m (a, p)) Identity.refl

private def eqvCongruenceStep {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    {m : Machine C R E} (a : C.Shape) {k k' : C.Pos a → Free C α}
    (next : (i : C.Pos a) → (p : R) → ResultEqv (m.run (k i) p) (m.run (k' i) p)) :
    (out : E ⊕ (C.Pos a × R)) →
      ResultEqv ((Free.resume (E := E) k out).run m) ((Free.resume (E := E) k' out).run m)
  | .inl _ => Identity.refl
  | .inr y => next y.1 y.2

/-- Unconditional congruence of computations on a machine up to `PRSA.Eqv`. -/
def eqvCongruence {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    (m : Machine C R E) : Free.Congruence.{0, 0, 0, 0} C α where
  Rel x y := (p : R) → ResultEqv (m.run x p) (m.run y p)
  agree h p := ResultEqv.ofIdentity (Machine.runCongr h (Homotopy.refl m) p)
  symm h p := ResultEqv.symm (h p)
  trans h k p := ResultEqv.trans (h p) (k p)
  request a _ _ next p := eqvCongruenceStep a next (m (a, p))

private def eqvRequestGuardedStep.{v} {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    {m : Machine C R E} {I : R → Type} (inv : Preserves m I)
    {a : C.Shape} {Post : C.Pos a → Sort v}
    (post : (p : R) → I p → (i : C.Pos a) → (p' : R) →
      m (a, p) ≡ .inr (i, p') → Post i)
    {k k' : C.Pos a → Free C α}
    (next : (i : C.Pos a) → Post i →
      (eqvCongruenceOn m inv).Rel (k i) (k' i))
    (p : R) (hp : I p) :
    (out : E ⊕ (C.Pos a × R)) → m (a, p) ≡ out →
      ResultEqv ((Free.resume (E := E) k out).run m) ((Free.resume (E := E) k' out).run m)
  | .inl _, _ => Identity.refl
  | .inr y, h => next y.1 (post p hp y.1 y.2 h) y.2 (inv a p hp y.1 y.2 h)

/-- Guarded request rule for `eqvCongruenceOn`: when the machine guarantees a postcondition
`Post i` on every returned response `i`, continuations need only be related for responses
satisfying `Post i`. -/
def eqvRequestGuarded.{v} {C : Container.{0, 0}} {R : Type} [PRSA R] {E α : Type}
    {m : Machine C R E} {I : R → Type} (inv : Preserves m I)
    (a : C.Shape) (Post : C.Pos a → Sort v)
    (post : (p : R) → I p → (i : C.Pos a) → (p' : R) →
      m (a, p) ≡ .inr (i, p') → Post i)
    {k k' : C.Pos a → Free C α}
    (next : (i : C.Pos a) → Post i → (eqvCongruenceOn m inv).Rel (k i) (k' i)) :
    (eqvCongruenceOn m inv).Rel (.request a k) (.request a k') :=
  fun p hp => eqvRequestGuardedStep inv post next p hp (m (a, p)) Identity.refl

/-! ### 2. General `PRSA` single-state commutation from `Machine.Local` -/

/-- A `PRSA` whose composition is functional up to `PRSA.Eqv`. -/
def SepFunctional (R : Type) [PRSA R] : Type :=
  {a b c c' : R} → PRSA.Sep a b c → PRSA.Sep a b c' → PRSA.Eqv c c'

private def stopNotFault (h : Halt.stop ≡ Halt.fault) : Empty :=
  Identity.transport (fun x : Halt => match x with | .stop => Unit | .fault => Empty) h ()

private def localStop {R : Type} [PRSA R] {β : Type} {s₂ : R} {big : Halt ⊕ (β × R)} :
    LocalAt Halt.IsFault s₂ (.inl .stop) big → big ≡ .inl .stop
  | .inl bad => (stopNotFault bad).elim
  | .inr eq => eq

private def localCommuteAt {C : Container.{0, 0}} {R : Type} [PRSA R] {α : Type}
    (func : SepFunctional R) {m : Machine C R Halt}
    (loc : m.Local Halt.IsFault) (resp : RespectsEqv m)
    {a₁ a₂ : C.Shape} (k : C.Pos a₁ → C.Pos a₂ → Free C α)
    {p₁ p₂ p : R} :
    (out₁ : Halt ⊕ (C.Pos a₁ × R)) → (out₂ : Halt ⊕ (C.Pos a₂ × R)) →
    m (a₁, p₁) ≡ out₁ → m (a₂, p₂) ≡ out₂ →
    Refute (out₁ ≡ .inl .fault) → Refute (out₂ ≡ .inl .fault) →
    LocalAt Halt.IsFault p₂ out₁ (m (a₁, p)) →
    LocalAt Halt.IsFault p₁ out₂ (m (a₂, p)) →
    ResultEqv
      (m.run (.request a₁ fun i => .request a₂ fun j => k i j) p)
      (m.run (.request a₂ fun j => .request a₁ fun i => k i j) p)
  | .inl .fault, _, _, _, nf₁, _, _, _ => (nf₁ Identity.refl).elim
  | _, .inl .fault, _, _, _, nf₂, _, _ => (nf₂ Identity.refl).elim
  | .inl .stop, .inl .stop, _, _, _, _, l₁, l₂ =>
      let eq₁ : m (a₁, p) ≡ .inl .stop := localStop l₁
      let eq₂ : m (a₂, p) ≡ .inl .stop := localStop l₂
      ResultEqv.transportLeft
        (Identity.cong (fun out => (Free.resume (fun i => .request a₂ fun j => k i j) out).run m) eq₁)
        (ResultEqv.transportRight
          (Identity.cong (fun out => (Free.resume (fun j => .request a₁ fun i => k i j) out).run m) eq₂)
          Identity.refl)
  | .inl .stop, .inr y₂, e₁, _, _, _, l₁, ⟨q₂, τ₂, eq₂⟩ =>
      let eq₁ : m (a₁, p) ≡ .inl .stop := localStop l₁
      let l₁' : LocalAt Halt.IsFault y₂.2 (.inl .stop) (m (a₁, q₂)) :=
        Identity.transport (fun o => LocalAt Halt.IsFault y₂.2 o (m (a₁, q₂))) e₁
          (loc (PRSA.comm τ₂) a₁)
      let eq₂₁ : m (a₁, q₂) ≡ .inl .stop := localStop l₁'
      ResultEqv.transportLeft
        (Identity.cong (fun out => (Free.resume (fun i => .request a₂ fun j => k i j) out).run m) eq₁)
        (ResultEqv.transportRight
          ((Identity.cong (fun out => (Free.resume (fun j => .request a₁ fun i => k i j) out).run m) eq₂).trans
            (Identity.cong (fun out => (Free.resume (fun i => k i y₂.1) out).run m) eq₂₁))
          Identity.refl)
  | .inr y₁, .inl .stop, _, e₂, _, _, ⟨q₁, τ₁, eq₁⟩, l₂ =>
      let eq₂ : m (a₂, p) ≡ .inl .stop := localStop l₂
      let l₂' : LocalAt Halt.IsFault y₁.2 (.inl .stop) (m (a₂, q₁)) :=
        Identity.transport (fun o => LocalAt Halt.IsFault y₁.2 o (m (a₂, q₁))) e₂
          (loc (PRSA.comm τ₁) a₂)
      let eq₁₂ : m (a₂, q₁) ≡ .inl .stop := localStop l₂'
      ResultEqv.transportLeft
        ((Identity.cong (fun out => (Free.resume (fun i => .request a₂ fun j => k i j) out).run m) eq₁).trans
          (Identity.cong (fun out => (Free.resume (fun j => k y₁.1 j) out).run m) eq₁₂))
        (ResultEqv.transportRight
          (Identity.cong (fun out => (Free.resume (fun j => .request a₁ fun i => k i j) out).run m) eq₂)
          Identity.refl)
  | .inr y₁, .inr y₂, e₁, e₂, _, _, ⟨q₁, τ₁, eq₁⟩, ⟨q₂, τ₂, eq₂⟩ =>
      let l₂' : LocalAt Halt.IsFault y₁.2 (.inr y₂) (m (a₂, q₁)) :=
        Identity.transport (fun o => LocalAt Halt.IsFault y₁.2 o (m (a₂, q₁))) e₂
          (loc (PRSA.comm τ₁) a₂)
      let l₁' : LocalAt Halt.IsFault y₂.2 (.inr y₁) (m (a₁, q₂)) :=
        Identity.transport (fun o => LocalAt Halt.IsFault y₂.2 o (m (a₁, q₂))) e₁
          (loc (PRSA.comm τ₂) a₁)
      let r₁ := l₂'.1
      let ρ₁ : PRSA.Sep y₂.2 y₁.2 r₁ := l₂'.2.1
      let eq₁₂ : m (a₂, q₁) ≡ .inr (y₂.1, r₁) := l₂'.2.2
      let r₂ := l₁'.1
      let ρ₂ : PRSA.Sep y₁.2 y₂.2 r₂ := l₁'.2.1
      let eq₂₁ : m (a₁, q₂) ≡ .inr (y₁.1, r₂) := l₁'.2.2
      let eqvR : PRSA.Eqv r₁ r₂ := func (PRSA.comm ρ₁) ρ₂
      ResultEqv.transportLeft
        ((Identity.cong (fun out => (Free.resume (fun i => .request a₂ fun j => k i j) out).run m) eq₁).trans
          (Identity.cong (fun out => (Free.resume (fun j => k y₁.1 j) out).run m) eq₁₂))
        (ResultEqv.transportRight
          ((Identity.cong (fun out => (Free.resume (fun j => .request a₁ fun i => k i j) out).run m) eq₂).trans
            (Identity.cong (fun out => (Free.resume (fun i => k i y₂.1) out).run m) eq₂₁))
          (respectsEqvRun resp (k y₁.1 y₂.1) eqvR))

/-- General `PRSA` commutation theorem: on a functional `PRSA`, any two non-faulting calls of
a local, `PRSA.Eqv`-respecting machine on disjoint parts `p₁ • p₂ = p` commute in any
continuation up to `PRSA.Eqv`. -/
def localCommute {C : Container.{0, 0}} {R : Type} [PRSA R] {α : Type}
    (func : SepFunctional R) {m : Machine C R Halt}
    (loc : m.Local Halt.IsFault) (resp : RespectsEqv m)
    {a₁ a₂ : C.Shape} {p₁ p₂ p : R} (σ : PRSA.Sep p₁ p₂ p)
    (nf₁ : Refute (m (a₁, p₁) ≡ .inl .fault))
    (nf₂ : Refute (m (a₂, p₂) ≡ .inl .fault))
    (k : C.Pos a₁ → C.Pos a₂ → Free C α) :
    ResultEqv
      (m.run (.request a₁ fun i => .request a₂ fun j => k i j) p)
      (m.run (.request a₂ fun j => .request a₁ fun i => k i j) p) :=
  localCommuteAt func loc resp k (m (a₁, p₁)) (m (a₂, p₂)) Identity.refl Identity.refl nf₁ nf₂
    (loc σ a₁) (loc (PRSA.comm σ) a₂)

/-! ### 3. `PMap` PRSA laws and `partialCommute` -/

private def joinFunctional {α : Type} : {a b c c' : Option α} →
    PRSA.Join a b c → PRSA.Join a b c' → c ≡ c'
  | none, _, _, _, j₁, j₂ => j₁.symm.trans j₂
  | some _, none, _, _, j₁, j₂ => j₁.symm.trans j₂
  | some _, some _, _, _, j₁, _ => j₁.elim

/-- `PMap` composition is functional up to `PRSA.Eqv`. -/
def pmapSepFunctional {ι : Type} {A : ι → Type} : SepFunctional (PMap A) :=
  fun σ₁ σ₂ i => joinFunctional (σ₁ i) (σ₂ i)

private def joinRestrictCell {α : Type} (c : Option α) :
    (b : Bool) → PRSA.Join (match b with | true => c | false => none)
      (match !b with | true => c | false => none) c
  | true => PRSA.idRight c
  | false => PRSA.idLeft c

/-- Splitting a partial map by a Boolean predicate gives a `PRSA.Sep`. -/
def pmapSepRestrict {ι : Type} {A : ι → Type} (p : PMap A) (keep : ι → Bool) :
    PRSA.Sep (p.restrict keep) (p.restrict fun i => !keep i) p :=
  fun i => joinRestrictCell (p i) (keep i)

private def readListCongr {ι : Type} {A : ι → Type} {p q : PMap A} :
    (is : List ι) → ((i : ι) → i ∈ is → p i ≡ q i) → p.readList is ≡ q.readList is
  | [], _ => Identity.refl
  | i :: is, h =>
      Identity.cong₂ (PMap.readStep i)
        (h i (List.Mem.head _))
        (readListCongr is (fun j hj => h j (List.Mem.tail _ hj)))

private def setCellEqv {ι : Type} {A : ι → Type} {i j : ι} (v : A i) {c₁ c₂ : Option (A j)}
    (h : c₁ ≡ c₂) : (d : Decidable (j = i)) → PMap.setCell d v c₁ ≡ PMap.setCell d v c₂
  | isTrue _ => Identity.refl
  | isFalse _ => h

private def setEqv {ι : Type} [DecidableEq ι] {A : ι → Type} {p q : PMap A}
    (h : PRSA.Eqv p q) (i : ι) (v : A i) : PRSA.Eqv (p.set i v) (q.set i v) :=
  fun j => setCellEqv v (h j) _

private def writeListEqv {ι : Type} [DecidableEq ι] {A : ι → Type} :
    (fp : List ((i : ι) × A i)) → {p q : PMap A} → PRSA.Eqv p q →
      PRSA.Eqv (p.writeList fp) (q.writeList fp)
  | [], _, _, h => h
  | ⟨i, v⟩ :: rest, _, _, h => writeListEqv rest (setEqv h i v)

private def afterOutcomeEqv {Ty Eff : Type} [DecidableEq Eff] {Part : Eff → Type}
    {Val : Ty → Type} {p q : PState Part} (h : PRSA.Eqv p q) :
    (out : Outcome (List (Tagged Val) × Footprint Part)) →
      ResultEqv (OpSem.afterOutcome p out).toSum (OpSem.afterOutcome q out).toSum
  | .ok (_, fp') => ⟨Identity.refl, writeListEqv fp' h⟩
  | .stop => Identity.refl
  | .fault => Identity.refl

/-- `OpSem.partialMachine` respects `PRSA.Eqv`. -/
def partialRespectsEqv {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff}
    {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part) :
    RespectsEqv sem.partialMachine :=
  fun a {p q} h =>
    let hr : p.readList (S.effects a.1) ≡ q.readList (S.effects a.1) :=
      readListCongr (S.effects a.1) (fun e _ => h e)
    let step : (r : Option (Footprint Part)) →
        ResultEqv (OpSem.afterRead sem a.1 a.2 p r).toSum
          (OpSem.afterRead sem a.1 a.2 q r).toSum
      | none => Identity.refl
      | some fp => afterOutcomeEqv (Val := Val) h (sem.outcome a.1 a.2 fp)
    Identity.transport
      (fun r => ResultEqv (OpSem.afterRead sem a.1 a.2 p (p.readList (S.effects a.1))).toSum
        (OpSem.afterRead sem a.1 a.2 q r).toSum)
      hr
      (step (p.readList (S.effects a.1)))

private def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else memBool x ys

private def memBoolTrue {α : Type} [DecidableEq α] {x : α} :
    (xs : List α) → x ∈ xs → memBool x xs ≡ true
  | [], h => nomatch h
  | y :: ys, h =>
      iteElim (fun b => b ≡ true) (inferInstance : Decidable (x = y))
        (fun _ => Identity.refl)
        (fun hne => memBoolTrue ys (mem_of_mem_cons_of_ne h hne))

private def memBoolFalse {α : Type} [DecidableEq α] {x : α} :
    (xs : List α) → (x ∈ xs → False) → memBool x xs ≡ false
  | [], _ => Identity.refl
  | y :: ys, h =>
      iteElim (fun b => b ≡ false) (inferInstance : Decidable (x = y))
        (fun heq => (h (heq ▸ List.Mem.head _)).elim)
        (fun _ => memBoolFalse ys (fun hm => h (List.Mem.tail _ hm)))

private def afterOutcomeFaultEq {Ty Eff : Type} [DecidableEq Eff] {Val : Ty → Type}
    {Part : Eff → Type} (p q : PState Part) :
    (out : Outcome (List (Tagged Val) × Footprint Part)) →
    (OpSem.afterOutcome p out).toSum ≡ .inl .fault →
    (OpSem.afterOutcome q out).toSum ≡ .inl .fault
  | .ok _, hf => (Identity.inrNotInl hf).elim
  | .stop, hf => (stopNotFault (Identity.inlInject hf)).elim
  | .fault, _ => Identity.refl

private def afterReadFaultEq {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff}
    {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part)
    (o : S.Op) (args : List (Tagged Val)) (p q : PState Part) :
    (r : Option (Footprint Part)) →
    (OpSem.afterRead sem o args p r).toSum ≡ .inl .fault →
    (OpSem.afterRead sem o args q r).toSum ≡ .inl .fault
  | none, _ => Identity.refl
  | some fp, hf => afterOutcomeFaultEq p q (sem.outcome o args fp) hf

private def faultTransfer {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff}
    {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part)
    {o : S.Op} {args : List (Tagged Val)} {p q : PState Part}
    (agree : (e : Eff) → e ∈ S.effects o → p e ≡ q e)
    (hf : sem.partialMachine ((o, args), p) ≡ .inl .fault) :
    sem.partialMachine ((o, args), q) ≡ .inl .fault :=
  Identity.transport
    (fun r => (OpSem.afterRead sem o args q r).toSum ≡ .inl .fault)
    (readListCongr (S.effects o) agree)
    (afterReadFaultEq sem o args p q (p.readList (S.effects o)) hf)

/-- Precondition-relative commutation of disjoint-footprint operations in `Free.Congruence`
up to `PRSA.Eqv`. -/
def partialCommute {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff}
    {Val : Ty → Type} {Part : Eff → Type} {α : Type}
    (sem : OpSem S Val Part) (within : sem.WritesWithin)
    {I : PState Part → Type} (inv : Preserves sem.partialMachine I)
    {o₁ o₂ : S.Op} (disj : S.DisjointEff o₁ o₂)
    {args₁ args₂ : List (Tagged Val)}
    (nf₁ : (p : PState Part) → I p → Refute (sem.partialMachine ((o₁, args₁), p) ≡ .inl .fault))
    (nf₂ : (p : PState Part) → I p → Refute (sem.partialMachine ((o₂, args₂), p) ≡ .inl .fault)) :
    (eqvCongruenceOn (α := α) sem.partialMachine inv).Commute (o₁, args₁) (o₂, args₂) :=
  fun k p hp =>
    let keep : Eff → Bool := fun e => memBool e (S.effects o₁)
    let p₁ := p.restrict keep
    let p₂ := p.restrict fun e => !keep e
    let agree₁ : (e : Eff) → e ∈ S.effects o₁ → p₁ e ≡ p e := fun e he =>
      Identity.transport (fun b : Bool => (match b with | true => p e | false => none) ≡ p e)
        (memBoolTrue (S.effects o₁) he).symm Identity.refl
    let agree₂ : (e : Eff) → e ∈ S.effects o₂ → p₂ e ≡ p e := fun e he =>
      Identity.transport (fun b : Bool => (match !b with | true => p e | false => none) ≡ p e)
        (memBoolFalse (S.effects o₁) (fun h1 => disj e h1 he)).symm Identity.refl
    localCommute pmapSepFunctional (sem.partialLocal within) (partialRespectsEqv sem)
      (pmapSepRestrict p keep)
      (fun hf => nf₁ p hp (faultTransfer sem agree₁ hf))
      (fun hf => nf₂ p hp (faultTransfer sem agree₂ hf))
      k

/-- A `PRSA` invariant: the partial state owns every token in `es`. -/
def OwnsTokens {Eff : Type} {Part : Eff → Type} (es : List Eff) (p : PState Part) : Type :=
  (e : Eff) → e ∈ es → Refute (p e ≡ none)

private def setCellNotNone {ι : Type} {A : ι → Type} {i j : ι} (v : A i) {c : Option (A j)}
    (h : Refute (c ≡ none)) : (d : Decidable (j = i)) → Refute (PMap.setCell d v c ≡ none)
  | isTrue _, e => Identity.noneNotSome e.symm
  | isFalse _, e => h e

private def writeListPreservesOwned {Eff : Type} [DecidableEq Eff] {Part : Eff → Type}
    {e : Eff} : (fp : Footprint Part) → {p : PState Part} →
      Refute (p e ≡ none) → Refute ((p.writeList fp) e ≡ none)
  | [], _, h => h
  | ⟨_, v⟩ :: rest, _, h => writeListPreservesOwned rest (setCellNotNone v h _)

private def afterOutcomePreservesOwns {Ty Eff : Type} [DecidableEq Eff] {Val : Ty → Type}
    {Part : Eff → Type} {es : List Eff} {p : PState Part} (hp : OwnsTokens es p)
    {outs : List (Tagged Val)} {p' : PState Part} :
    (out : Outcome (List (Tagged Val) × Footprint Part)) →
    (OpSem.afterOutcome p out).toSum ≡ .inr (outs, p') → OwnsTokens es p'
  | .ok (_, fp'), h =>
      let eqP : p.writeList fp' ≡ p' := Identity.cong Prod.snd (Identity.inrInject h)
      fun e he =>
        Identity.transport (fun q : PState Part => Refute (q e ≡ none)) eqP
          (writeListPreservesOwned fp' (hp e he))
  | .stop, h => (Identity.inlNotInr h).elim
  | .fault, h => (Identity.inlNotInr h).elim

private def afterReadPreservesOwns {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff}
    {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part)
    {es : List Eff} (o : S.Op) (args : List (Tagged Val))
    {p : PState Part} (hp : OwnsTokens es p) {outs : List (Tagged Val)} {p' : PState Part} :
    (r : Option (Footprint Part)) →
    (OpSem.afterRead sem o args p r).toSum ≡ .inr (outs, p') → OwnsTokens es p'
  | none, h => (Identity.inlNotInr h).elim
  | some fp, h => afterOutcomePreservesOwns hp (sem.outcome o args fp) h

/-- `OwnsTokens es` is preserved by every step of `sem.partialMachine`. -/
def ownsTokensPreserved {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff}
    {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part) (es : List Eff) :
    Preserves sem.partialMachine (OwnsTokens es) :=
  fun a p hp _ _ h => afterReadPreservesOwns sem a.1 a.2 hp (p.readList (S.effects a.1)) h

/-! ### 4. Dynamic tier: `Heap.machine` write-write commutation up to `PRSA.Eqv` -/

private def heapLoadRespects {K V : Type} {p q : Heap K V} (h : PRSA.Eqv p q) :
    (c₁ c₂ : Option V) → c₁ ≡ c₂ → ResultEqv (Heap.loadOut c₁ p) (Heap.loadOut c₂ q)
  | none, none, _ => Identity.refl
  | some _, some _, e => ⟨Identity.someInject e, h⟩
  | none, some _, e => (Identity.noneNotSome e).elim
  | some _, none, e => (Identity.noneNotSome e.symm).elim

private def heapStoreRespects {K V : Type} [DecidableEq K] {p q : Heap K V} (h : PRSA.Eqv p q)
    (k : K) (v : V) :
    (c₁ c₂ : Option V) → c₁ ≡ c₂ →
      ResultEqv (Heap.storeOut c₁ (PMap.set p k v)) (Heap.storeOut c₂ (PMap.set q k v))
  | none, none, _ => Identity.refl
  | some _, some _, _ => ⟨Identity.refl, setEqv h k v⟩
  | none, some _, e => (Identity.noneNotSome e).elim
  | some _, none, e => (Identity.noneNotSome e.symm).elim

/-- `Heap.machine` respects `PRSA.Eqv`. -/
def heapRespectsEqv {K V : Type} [DecidableEq K] : RespectsEqv (Heap.machine (K := K) (V := V))
  | .load k, p, q, h => heapLoadRespects h (p k) (q k) (h k)
  | .store k v, p, q, h => heapStoreRespects h k v (p k) (q k) (h k)

private def setCellSwap {K V : Type} {i j x : K} (v w : V) (ne : Refute (i ≡ j)) (c : Option V) :
    (d₁ : Decidable (x = i)) → (d₂ : Decidable (x = j)) →
      Heap.setCell d₂ w (Heap.setCell d₁ v c) ≡ Heap.setCell d₁ v (Heap.setCell d₂ w c)
  | isTrue hxi, isTrue hxj => (ne (Identity.ofEq (hxi.symm.trans hxj))).elim
  | isTrue _, isFalse _ => Identity.refl
  | isFalse _, isTrue _ => Identity.refl
  | isFalse _, isFalse _ => Identity.refl

private def storeStoreAt {K V α : Type} [DecidableEq K] (i j : K) (v w : V) (ne : Refute (i ≡ j))
    (k : PUnit → PUnit → Free (Heap.container K V) α) (p : Heap K V) :
    (ci cj : Option V) → p i ≡ ci → p j ≡ cj →
      ResultEqv
        (Heap.afterStore (fun x => .request (.store j w) fun y => k x y) ci (PMap.set p i v))
        (Heap.afterStore (fun y => .request (.store i v) fun x => k x y) cj (PMap.set p j w))
  | none, none, _, _ => Identity.refl
  | none, some _, ei, _ =>
      let cj_i : PMap.set p j w i ≡ none := (Heap.cellOther (fun h => ne h.symm) w (p i) _).trans ei
      ResultEqv.transportRight
        (Identity.transport
          (fun c => Heap.afterStore (fun x => k x ⟨⟩) c (PMap.set (PMap.set p j w) i v) ≡ .inl ())
          cj_i.symm Identity.refl)
        Identity.refl
  | some _, none, _, ej =>
      let ci_j : PMap.set p i v j ≡ none := (Heap.cellOther ne v (p j) _).trans ej
      ResultEqv.transportLeft
        (Identity.transport
          (fun c => Heap.afterStore (fun y => k ⟨⟩ y) c (PMap.set (PMap.set p i v) j w) ≡ .inl ())
          ci_j.symm Identity.refl)
        Identity.refl
  | some _, some _, ei, ej =>
      let ci_j : PMap.set p i v j ≡ some _ := (Heap.cellOther ne v (p j) _).trans ej
      let cj_i : PMap.set p j w i ≡ some _ := (Heap.cellOther (fun h => ne h.symm) w (p i) _).trans ei
      let setSwap : PRSA.Eqv (PMap.set (PMap.set p i v) j w) (PMap.set (PMap.set p j w) i v) :=
        fun x => setCellSwap v w ne (p x) _ _
      ResultEqv.transportLeft
        (Identity.transport
          (fun c => Heap.afterStore (fun y => k ⟨⟩ y) c (PMap.set (PMap.set p i v) j w) ≡
            Heap.machine.run (k ⟨⟩ ⟨⟩) (PMap.set (PMap.set p i v) j w))
          ci_j.symm Identity.refl)
        (ResultEqv.transportRight
          (Identity.transport
            (fun c => Heap.afterStore (fun x => k x ⟨⟩) c (PMap.set (PMap.set p j w) i v) ≡
              Heap.machine.run (k ⟨⟩ ⟨⟩) (PMap.set (PMap.set p j w) i v))
            cj_i.symm Identity.refl)
          (respectsEqvRun heapRespectsEqv (k ⟨⟩ ⟨⟩) setSwap))

/-- On `Heap.machine`, two writes at distinct keys `i ≠ j` commute unconditionally in
`eqvCongruence` up to `PRSA.Eqv`. -/
def heapStoreStoreCommute {K V α : Type} [DecidableEq K] (i j : K) (v w : V)
    (ne : Refute (i ≡ j)) :
    (eqvCongruence (α := α) (Heap.machine (K := K) (V := V))).Commute (.store i v) (.store j w) :=
  fun k p => storeStoreAt i j v w ne k p (p i) (p j) Identity.refl Identity.refl

/-! ### 5. Straight-line `Free` evaluation and adjacent node swap -/

section StraightLineFree

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type}

/-- Pointwise equivalence of Layer 1 environments. -/
def EnvEqv (e₁ e₂ : Region.Env Val) : Type :=
  (ref : ValRef) → e₁ ref ≡ e₂ ref

private def envBindCongrAux {e₁ e₂ : Region.Env Val} (h : EnvEqv e₁ e₂)
    (u : NodeId) (outs : List (Tagged Val)) (u' p : Nat) :
    (d : Decidable (u' = u)) →
      @ite (Option (Tagged Val)) (u' = u) d (nth? outs p) (e₁ (.res u' p)) ≡
      @ite (Option (Tagged Val)) (u' = u) d (nth? outs p) (e₂ (.res u' p))
  | isTrue _ => Identity.refl
  | isFalse _ => h (.res u' p)

/-- Binding the same node preserves `EnvEqv`. -/
def envBindCongr {e₁ e₂ : Region.Env Val} (h : EnvEqv e₁ e₂)
    (u : NodeId) (outs : List (Tagged Val)) :
    EnvEqv (e₁.bind u outs) (e₂.bind u outs)
  | .arg i => h (.arg i)
  | .res u' p => envBindCongrAux h u outs u' p _

private def envBindSwapAux (e : Region.Env Val) {u₁ u₂ : NodeId} (hne : Refute (u₁ ≡ u₂))
    (outs₁ outs₂ : List (Tagged Val)) (u' p : Nat) :
    (d₁ : Decidable (u' = u₁)) → (d₂ : Decidable (u' = u₂)) →
      @ite (Option (Tagged Val)) (u' = u₂) d₂ (nth? outs₂ p)
        (@ite (Option (Tagged Val)) (u' = u₁) d₁ (nth? outs₁ p) (e (.res u' p))) ≡
      @ite (Option (Tagged Val)) (u' = u₁) d₁ (nth? outs₁ p)
        (@ite (Option (Tagged Val)) (u' = u₂) d₂ (nth? outs₂ p) (e (.res u' p)))
  | isTrue h1, isTrue h2 => (hne (Identity.ofEq (h1.symm.trans h2))).elim
  | isTrue _, isFalse _ => Identity.refl
  | isFalse _, isTrue _ => Identity.refl
  | isFalse _, isFalse _ => Identity.refl

/-- Binding two distinct nodes in either order produces pointwise equivalent environments. -/
def envBindSwap (e : Region.Env Val) {u₁ u₂ : NodeId} (hne : Refute (u₁ ≡ u₂))
    (outs₁ outs₂ : List (Tagged Val)) :
    EnvEqv ((e.bind u₁ outs₁).bind u₂ outs₂) ((e.bind u₂ outs₂).bind u₁ outs₁)
  | .arg _ => Identity.refl
  | .res u' p => envBindSwapAux e hne outs₁ outs₂ u' p _ _

/-- One node step of `evalToValsFree`. -/
def evalNodeStep (asBool : Tagged Val → Option Bool)
    (cont : Region.Env Val → Free (S.container Val) (Option (List (Tagged Val))))
    (u : NodeId) (env : Region.Env Val) :
    Option (Node S) → Free (S.container Val) (Option (List (Tagged Val)))
  | none => .pure none
  | some (.op o vs _) =>
      Region.optFree (mapMOpt env vs) fun args =>
        .request (o, args) fun outs => cont (env.bind u outs)
  | some (.select _ c ts fs) =>
      Region.optFree (env c) fun flag =>
        Region.optFree (asBool flag) fun b =>
          Region.optFree (mapMOpt env (if b then ts else fs)) fun outs =>
            cont (env.bind u outs)
  | some (.gamma _ _ _ _) => .pure none
  | some (.theta _ _ _) => .pure none

/-- Evaluate a scheduled list of straight-line (`op` and `select`) nodes to output values as a
`Free` computation over `S.container Val`. -/
def evalToValsFree (asBool : Tagged Val → Option Bool)
    (r : Region S) (outVals : List ValRef) :
    List NodeId → Region.Env Val → Free (S.container Val) (Option (List (Tagged Val)))
  | [], env => .pure (mapMOpt env outVals)
  | u :: us, env =>
      evalNodeStep asBool (evalToValsFree asBool r outVals us) u env (nth? r.nodes u)

private def optFreeAgree {C : Container.{0, 0}} {α β : Type}
    {o₁ o₂ : Option α} {k₁ k₂ : α → Free C (Option β)}
    (ho : o₁ ≡ o₂) (hk : (a : α) → Free.Agreement (k₁ a) (k₂ a)) :
    Free.Agreement (Region.optFree o₁ k₁) (Region.optFree o₂ k₂) :=
  match o₁, o₂, ho with
  | none, none, _ => .pure Identity.refl
  | some a, some _, h =>
      Identity.transport (fun x => Free.Agreement (k₁ a) (k₂ x)) (Identity.someInject h) (hk a)
  | none, some _, h => (Identity.noneNotSome h).elim
  | some _, none, h => (Identity.noneNotSome h.symm).elim

private def evalNodeStepCongr (asBool : Tagged Val → Option Bool)
    {cont : Region.Env Val → Free (S.container Val) (Option (List (Tagged Val)))}
    (ih : {e₁ e₂ : Region.Env Val} → EnvEqv e₁ e₂ → Free.Agreement (cont e₁) (cont e₂))
    (u : NodeId) {e₁ e₂ : Region.Env Val} (h : EnvEqv e₁ e₂) :
    (nd : Option (Node S)) →
      Free.Agreement (evalNodeStep asBool cont u e₁ nd) (evalNodeStep asBool cont u e₂ nd)
  | none => .pure Identity.refl
  | some (.op o vs _) =>
      optFreeAgree (mapMOptCongr vs (fun ref _ => h ref)) fun args =>
        .request (o, args) fun outs => ih (envBindCongr h u outs)
  | some (.select _ c ts fs) =>
      optFreeAgree (h c) fun flag =>
        optFreeAgree (Identity.refl : asBool flag ≡ asBool flag) fun b =>
          optFreeAgree (mapMOptCongr (if b then ts else fs) (fun ref _ => h ref)) fun outs =>
            ih (envBindCongr h u outs)
  | some (.gamma _ _ _ _) => .pure Identity.refl
  | some (.theta _ _ _) => .pure Identity.refl

/-- `evalToValsFree` respects pointwise `EnvEqv` up to `Free.Agreement`. -/
def evalToValsFreeCongr (asBool : Tagged Val → Option Bool) (r : Region S) (outVals : List ValRef) :
    (us : List NodeId) → {e₁ e₂ : Region.Env Val} → EnvEqv e₁ e₂ →
      Free.Agreement (evalToValsFree asBool r outVals us e₁)
        (evalToValsFree asBool r outVals us e₂)
  | [], _, _, h => .pure (mapMOptCongr outVals (fun ref _ => h ref))
  | u :: us, _, _, h =>
      evalNodeStepCongr asBool (fun h' => evalToValsFreeCongr asBool r outVals us h') u h
        (nth? r.nodes u)

/-- A value-reference list does not read any output of node `u`. -/
def NotReads (u : NodeId) (vs : List ValRef) : Prop :=
  ∀ p, ValRef.res u p ∉ vs

/-- Binding an unread node `u` leaves `mapMOpt env vs` unchanged. -/
def mapMOptBindUnused (env : Region.Env Val) (u : NodeId) (outs : List (Tagged Val)) :
    (vs : List ValRef) → NotReads u vs → mapMOpt (env.bind u outs) vs ≡ mapMOpt env vs
  | [], _ => Identity.refl
  | .arg _ :: vs, h =>
      Identity.cong₂ optCons Identity.refl
        (mapMOptBindUnused env u outs vs (fun p hp => h p (List.Mem.tail _ hp)))
  | .res u' q :: vs, h =>
      let hne : u' ≠ u := fun heq => h q (heq ▸ List.Mem.head _)
      Identity.cong₂ optCons (iteFalse (inferInstance : Decidable (u' = u)) hne)
        (mapMOptBindUnused env u outs vs (fun p hp => h p (List.Mem.tail _ hp)))

/-- Stepping `evalToValsFree` through one `.op` node whose inputs evaluate to `some args`. -/
def evalToValsFreeOpStep (asBool : Tagged Val → Option Bool) (r : Region S) (outVals : List ValRef)
    {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
    (hu : nth? r.nodes u ≡ some (.op o vs es))
    {env : Region.Env Val} {args : List (Tagged Val)}
    (ha : mapMOpt env vs ≡ some args) (us : List NodeId) :
    evalToValsFree asBool r outVals (u :: us) env ≡
      .request (o, args) fun outs => evalToValsFree asBool r outVals us (env.bind u outs) :=
  (Identity.cong (evalNodeStep asBool (evalToValsFree asBool r outVals us) u env) hu).trans
    (Identity.cong
      (fun oa => Region.optFree (C := S.container Val) oa fun a =>
        Free.request (o, a) fun outs =>
          evalToValsFree asBool r outVals us (env.bind u outs))
      ha)

/-- Adjacent swap of two independent `.op` nodes in `evalToValsFree`, in `Free.Congruence`
up to `PRSA.Eqv`. -/
def evalToValsFreeSwapOp [DecidableEq Eff] {Part : Eff → Type}
    (sem : OpSem S Val Part) (within : sem.WritesWithin)
    (asBool : Tagged Val → Option Bool)
    {I : PState Part → Type} (inv : Preserves sem.partialMachine I)
    (r : Region S) (outVals : List ValRef)
    {u₁ u₂ : NodeId} (hne : Refute (u₁ ≡ u₂))
    {o₁ o₂ : S.Op} {vs₁ vs₂ : List ValRef} {es₁ es₂ : List (Eff × EffRef Eff)}
    (h₁ : nth? r.nodes u₁ ≡ some (.op o₁ vs₁ es₁))
    (h₂ : nth? r.nodes u₂ ≡ some (.op o₂ vs₂ es₂))
    (nr₁ : NotReads u₂ vs₁) (nr₂ : NotReads u₁ vs₂)
    (disj : S.DisjointEff o₁ o₂)
    (env : Region.Env Val) {args₁ args₂ : List (Tagged Val)}
    (ha₁ : mapMOpt env vs₁ ≡ some args₁) (ha₂ : mapMOpt env vs₂ ≡ some args₂)
    (nf₁ : (p : PState Part) → I p → Refute (sem.partialMachine ((o₁, args₁), p) ≡ .inl .fault))
    (nf₂ : (p : PState Part) → I p → Refute (sem.partialMachine ((o₂, args₂), p) ≡ .inl .fault))
    (rest : List NodeId) :
    (eqvCongruenceOn sem.partialMachine inv).Rel
      (evalToValsFree asBool r outVals (u₁ :: u₂ :: rest) env)
      (evalToValsFree asBool r outVals (u₂ :: u₁ :: rest) env) :=
  let eqv := eqvCongruenceOn (α := Option (List (Tagged Val))) sem.partialMachine inv
  let lhsEq :
      Free.Agreement
        (evalToValsFree asBool r outVals (u₁ :: u₂ :: rest) env)
        (.request (o₁, args₁) fun outs₁ => .request (o₂, args₂) fun outs₂ =>
          evalToValsFree asBool r outVals rest ((env.bind u₁ outs₁).bind u₂ outs₂)) :=
    (Free.Agreement.ofIdentity (evalToValsFreeOpStep asBool r outVals h₁ ha₁ (u₂ :: rest))).trans
      (.request (o₁, args₁) fun outs₁ =>
        Free.Agreement.ofIdentity
          (evalToValsFreeOpStep asBool r outVals h₂ ((mapMOptBindUnused env u₁ outs₁ vs₂ nr₂).trans ha₂) rest))
  let rhsEq :
      Free.Agreement
        (.request (o₂, args₂) fun outs₂ => .request (o₁, args₁) fun outs₁ =>
          evalToValsFree asBool r outVals rest ((env.bind u₂ outs₂).bind u₁ outs₁))
        (evalToValsFree asBool r outVals (u₂ :: u₁ :: rest) env) :=
    ((Free.Agreement.ofIdentity (evalToValsFreeOpStep asBool r outVals h₂ ha₂ (u₁ :: rest))).trans
      (.request (o₂, args₂) fun outs₂ =>
        Free.Agreement.ofIdentity
          (evalToValsFreeOpStep asBool r outVals h₁ ((mapMOptBindUnused env u₂ outs₂ vs₁ nr₁).trans ha₁) rest))).symm
  let comm := partialCommute sem within inv disj nf₁ nf₂
    (fun outs₁ outs₂ => evalToValsFree asBool r outVals rest ((env.bind u₁ outs₁).bind u₂ outs₂))
  let cont := eqv.request (o₂, args₂) fun outs₂ => eqv.request (o₁, args₁) fun outs₁ =>
    eqv.agree (evalToValsFreeCongr asBool r outVals rest (envBindSwap env hne outs₁ outs₂))
  eqv.trans (eqv.agree lhsEq) (eqv.trans comm (eqv.trans cont (eqv.agree rhsEq)))

end StraightLineFree

/-! ### 6. General topological-schedule independence -/

section ScheduleIndependence

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- Split a node list at the first occurrence of `u`. -/
def splitAtNode (u : NodeId) : List NodeId → Option (List NodeId × List NodeId)
  | [] => none
  | v :: vs =>
      if v = u then some ([], vs)
      else (splitAtNode u vs).map fun p => (v :: p.1, p.2)

/-- `splitAtNode u xs ≡ some (pre, suf)` reconstructs `xs ≡ pre ++ u :: suf`. -/
def splitAtNodeEq (u : NodeId) :
    (xs : List NodeId) → {pre suf : List NodeId} →
      splitAtNode u xs ≡ some (pre, suf) → xs ≡ pre ++ u :: suf
  | [], _, _, h => (Identity.noneNotSome h).elim
  | v :: vs, _, _, h =>
      iteElim
        (fun o => o ≡ some _ → v :: vs ≡ _ ++ u :: _)
        (inferInstance : Decidable (v = u))
        (fun hvu heq =>
          let hp := Identity.someInject heq
          let hpre : [] ≡ _ := Identity.cong Prod.fst hp
          let hsuf : vs ≡ _ := Identity.cong Prod.snd hp
          Identity.transport (fun l => v :: vs ≡ l ++ u :: _) hpre
            (Identity.cong₂ List.cons (Identity.ofEq hvu) hsuf))
        (fun _ heq =>
          let ⟨⟨p₁, p₂⟩, hrec, hpair⟩ := optionMapSome (splitAtNode u vs) heq
          let hpre : v :: p₁ ≡ _ := Identity.cong Prod.fst hpair
          let hsuf : p₂ ≡ _ := Identity.cong Prod.snd hpair
          (Identity.cong (v :: ·) (splitAtNodeEq u vs hrec)).trans
            (Identity.transport (fun a => v :: p₁ ++ u :: p₂ ≡ a ++ u :: _) hpre
              (Identity.cong (fun b => _ ++ u :: b) hsuf)))
        h

private theorem option_map_isSome {α β : Type} (f : α → β) :
    ∀ {o : Option α}, (∃ x, o = some x) → ∃ y, o.map f = some y
  | some a, _ => ⟨f a, rfl⟩
  | none, ⟨_, h⟩ => nomatch h

theorem splitAtNode_isSome_of_mem {u : NodeId} :
    ∀ {xs : List NodeId}, u ∈ xs → ∃ p, splitAtNode u xs = some p := by
  intro xs h
  induction xs with
  | nil => cases h
  | cons v vs ih =>
      cases (inferInstance : Decidable (v = u)) with
      | isTrue hvu =>
          exact ⟨([], vs), if_pos hvu⟩
      | isFalse hvu =>
          have hm : u ∈ vs := mem_of_mem_cons_of_ne h (fun heq => hvu heq.symm)
          have ⟨p, hp⟩ := option_map_isSome (fun p => (v :: p.1, p.2)) (ih hm)
          exact ⟨p, (if_neg hvu).trans hp⟩

/-- Ordering predicate: `u` precedes `v` in `xs`. -/
inductive Before : List NodeId → NodeId → NodeId → Prop where
  | head {u v : NodeId} {xs : List NodeId} : v ∈ xs → Before (u :: xs) u v
  | tail {w u v : NodeId} {xs : List NodeId} : Before xs u v → Before (w :: xs) u v

theorem Before.mem_left : ∀ {xs : List NodeId} {u v : NodeId}, Before xs u v → u ∈ xs
  | _ :: _, _, _, .head _ => List.Mem.head _
  | _ :: _, _, _, .tail h => List.Mem.tail _ (Before.mem_left h)

theorem Before.mem_right : ∀ {xs : List NodeId} {u v : NodeId}, Before xs u v → v ∈ xs
  | _ :: _, _, _, .head hm => List.Mem.tail _ hm
  | _ :: _, _, _, .tail h => List.Mem.tail _ (Before.mem_right h)

theorem Before.irrefl : ∀ {xs : List NodeId} {u : NodeId}, xs.Nodup → Before xs u u → False
  | _ :: _, _, hnd, .head hm => not_mem_of_nodup_cons hnd hm
  | _ :: _, _, hnd, .tail h => Before.irrefl (nodup_of_nodup_cons hnd) h

theorem Before.trans : ∀ {xs : List NodeId} {a b c : NodeId},
    xs.Nodup → Before xs a b → Before xs b c → Before xs a c
  | _ :: _, _, _, _, _, .head _, .head hm => .head hm
  | _ :: _, _, _, _, _, .head _, .tail hbc => .head (Before.mem_right hbc)
  | _ :: _, _, _, _, hnd, .tail hab, .head _ =>
      (not_mem_of_nodup_cons hnd (Before.mem_right hab)).elim
  | _ :: _, _, _, _, hnd, .tail hab, .tail hbc =>
      .tail (Before.trans (nodup_of_nodup_cons hnd) hab hbc)

theorem Before.asymm {xs : List NodeId} {u v : NodeId} (hnd : xs.Nodup)
    (h₁ : Before xs u v) (h₂ : Before xs v u) : False :=
  Before.irrefl hnd (Before.trans hnd h₁ h₂)

theorem before_append_left {pre suf : List NodeId} {u v : NodeId} :
    Before pre u v → Before (pre ++ suf) u v
  | .head hm => .head (mem_append_l suf hm)
  | .tail h => .tail (before_append_left h)

theorem before_append_right {suf : List NodeId} {u v : NodeId} :
    ∀ (pre : List NodeId), Before suf u v → Before (pre ++ suf) u v
  | [], h => h
  | _ :: pre, h => .tail (before_append_right pre h)

theorem before_append_cross {u v : NodeId} {suf : List NodeId} :
    ∀ {pre : List NodeId}, u ∈ pre → v ∈ suf → Before (pre ++ suf) u v
  | [], hu, _ => nomatch hu
  | _ :: _, .head _, hv => .head (mem_append_r _ hv)
  | _ :: _, .tail _ hu, hv => .tail (before_append_cross hu hv)

theorem before_of_mem_split {pre suf : List NodeId} {u v : NodeId}
    (hv : v ∈ pre) : Before (pre ++ u :: suf) v u :=
  before_append_cross hv (List.Mem.head _)

theorem before_drop_of_split {u a b : NodeId} {suf : List NodeId} :
    ∀ {pre : List NodeId}, (pre ++ u :: suf).Nodup →
      Before (pre ++ u :: suf) a b → a ≠ u → b ≠ u → Before (pre ++ suf) a b
  | [], _, .head _, ha, _ => (ha rfl).elim
  | [], _, .tail h, _, _ => h
  | _ :: pre, hnd, h, ha, hb => by
      cases h with
      | head hm =>
        cases mem_append_cases hm with
        | inl hp => exact .head (mem_append_l suf hp)
        | inr hs =>
          cases hs with
          | head => exact (hb rfl).elim
          | tail _ hs' => exact .head (mem_append_r pre hs')
      | tail h' =>
        exact .tail (before_drop_of_split (nodup_of_nodup_cons hnd) h' ha hb)

theorem nodup_drop_of_split {u : NodeId} {suf : List NodeId} :
    ∀ {pre : List NodeId}, (pre ++ u :: suf).Nodup → (pre ++ suf).Nodup
  | [], hnd => nodup_of_nodup_cons hnd
  | _ :: _, hnd => by
      have h1 := not_mem_of_nodup_cons hnd
      have h2 := nodup_of_nodup_cons hnd
      exact List.Pairwise.cons
        (fun a ha hxa => h1 (by
          rw [hxa]
          cases mem_append_cases ha with
          | inl hp => exact mem_append_l _ hp
          | inr hs => exact mem_append_r _ (List.Mem.tail _ hs)))
        (nodup_drop_of_split h2)

/-- Static well-typing of an op-only RVSDG region `r`: every node is an `.op`, and its value
inputs match the declared signature input types. -/
structure OpRegionTyped (r : Region S) : Prop where
  opOnly : ∀ u, u < r.nodes.length → ∃ o vs es, nth? r.nodes u = some (.op o vs es)
  valInputTyped : ∀ u o vs es, nth? r.nodes u = some (.op o vs es) →
    vs.length = (S.inVals o).length ∧
    ∀ k ref ty, nth? vs k = some ref → nth? (S.inVals o) k = some ty →
      match ref with
      | .arg i => nth? r.inVals i = some ty
      | .res w p =>
          ∃ ow vsw esw, nth? r.nodes w = some (.op ow vsw esw) ∧ nth? (S.outVals ow) p = some ty

/-- Environment typing invariant relative to already-executed nodes `done`. -/
def TypedEnv (r : Region S) (done : List NodeId) (env : Region.Env Val) : Prop :=
  (∀ i ty, nth? r.inVals i = some ty → ∃ v, env (.arg i) = some v ∧ v.1 = ty) ∧
  (∀ u o vs es, u ∈ done → nth? r.nodes u = some (.op o vs es) →
    ∀ p ty, nth? (S.outVals o) p = some ty → ∃ v, env (.res u p) = some v ∧ v.1 = ty)

/-- Every value reference in `vs` is either an argument or an output of a node in `done`. -/
def RefsReady (done : List NodeId) (vs : List ValRef) : Prop :=
  ∀ ref, ref ∈ vs →
    match ref with
    | .arg _ => True
    | .res w _ => w ∈ done

/-- A schedule suffix `sched` is value-valid starting from already-executed nodes `done`. -/
structure ValidOpSuffix (r : Region S) (done sched : List NodeId) : Prop where
  nodup : sched.Nodup
  inBounds : ∀ u, u ∈ sched → u < r.nodes.length
  disjDone : ∀ u, u ∈ sched → u ∉ done
  valDep : ∀ u o vs es, u ∈ sched → nth? r.nodes u = some (.op o vs es) →
    ∀ w p, ValRef.res w p ∈ vs → w ∈ done ∨ Before sched w u

/-- Inverted pairs of nodes between `sched₁` and `sched₂` have disjoint declared effect footprints. -/
def DisjointInversions (r : Region S) (sched₁ sched₂ : List NodeId) : Prop :=
  ∀ u v o₁ vs₁ es₁ o₂ vs₂ es₂,
    Before sched₁ u v → Before sched₂ v u →
    nth? r.nodes u = some (.op o₁ vs₁ es₁) →
    nth? r.nodes v = some (.op o₂ vs₂ es₂) →
    S.DisjointEff o₁ o₂

/-- Direct value or effect dependency edge `w → u` in `r`. -/
def DirectDep (r : Region S) (w u : NodeId) : Prop :=
  ∃ o vs es, nth? r.nodes u = some (.op o vs es) ∧
    ((∃ p, ValRef.res w p ∈ vs) ∨ (∃ e, (e, EffRef.after w e) ∈ es))

/-- Transitive closure of `DirectDep`. -/
inductive ReachesDep (r : Region S) : NodeId → NodeId → Prop where
  | one {w u : NodeId} : DirectDep r w u → ReachesDep r w u
  | step {a b c : NodeId} : DirectDep r a b → ReachesDep r b c → ReachesDep r a c

/-- Linear effect discipline: any two distinct op nodes touching a shared effect token are
ordered by `ReachesDep`. -/
def LinearEff (r : Region S) : Prop :=
  ∀ u v o₁ vs₁ es₁ o₂ vs₂ es₂ e,
    u ≠ v →
    nth? r.nodes u = some (.op o₁ vs₁ es₁) →
    nth? r.nodes v = some (.op o₂ vs₂ es₂) →
    e ∈ S.effects o₁ → e ∈ S.effects o₂ →
    ReachesDep r u v ∨ ReachesDep r v u

/-- A schedule `sched` respects all direct dependencies of `r`. -/
def RespectsDeps (r : Region S) (sched : List NodeId) : Prop :=
  ∀ w u, u ∈ sched → DirectDep r w u → Before sched w u

theorem reachesDep_before {r : Region S} {sched : List NodeId}
    (hnd : sched.Nodup) (hdep : RespectsDeps r sched) :
    ∀ {a b : NodeId}, b ∈ sched → ReachesDep r a b → Before sched a b
  | _, _, hb, .one h => hdep _ _ hb h
  | _, _, hc, .step hab hbc =>
      let h1 := reachesDep_before hnd hdep hc hbc
      Before.trans hnd (hdep _ _ (Before.mem_left h1) hab) h1

/-- Linear effect tokens imply `DisjointInversions` for any two valid schedules. -/
theorem disjointInversions_of_linearEff {r : Region S} {sched₁ sched₂ : List NodeId}
    (hnd₁ : sched₁.Nodup) (hnd₂ : sched₂.Nodup)
    (hdep₁ : RespectsDeps r sched₁) (hdep₂ : RespectsDeps r sched₂)
    (hlin : LinearEff r) :
    DisjointInversions r sched₁ sched₂ := by
  intro u v o₁ vs₁ es₁ o₂ vs₂ es₂ h12 h21 hu hv e he₁ he₂
  have hne : u ≠ v := fun heq => Before.irrefl hnd₁ (heq ▸ h12)
  cases hlin u v o₁ vs₁ es₁ o₂ vs₂ es₂ e hne hu hv he₁ he₂ with
  | inl huv =>
      exact Before.asymm hnd₂ (reachesDep_before hnd₂ hdep₂ (Before.mem_left h21) huv) h21
  | inr hvu =>
      exact Before.asymm hnd₁ h12 (reachesDep_before hnd₁ hdep₁ (Before.mem_left h12) hvu)

private theorem nth_of_typedVals :
    ∀ {tys : List Ty} {vals : List (Tagged Val)}, TypedVals tys vals →
      ∀ {k : Nat} {ty : Ty}, nth? tys k = some ty → ∃ v, nth? vals k = some v ∧ v.1 = ty
  | [], [], _, _, _, hty => nomatch hty
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, v :: _, ⟨hv, _⟩, 0, _, hty => ⟨v, rfl, hv.trans (Option.some.inj hty)⟩
  | _ :: _, _ :: _, ⟨_, hrest⟩, _ + 1, _, hty => nth_of_typedVals hrest hty

private theorem typedEnv_ofArgs {r : Region S} {args : List (Tagged Val)}
    (ht : TypedVals r.inVals args) : TypedEnv r [] (Region.Env.ofArgs args) :=
  ⟨fun _ _ hty => nth_of_typedVals ht hty, fun _ _ _ _ hm => nomatch hm⟩

private theorem typedEnv_bind {r : Region S} {done : List NodeId} {env : Region.Env Val}
    (ht : TypedEnv r done env) {u : NodeId} {o : S.Op} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)} (hu : nth? r.nodes u = some (.op o vs es))
    {outs : List (Tagged Val)} (houts : TypedVals (S.outVals o) outs) :
    TypedEnv r (u :: done) (env.bind u outs) := by
  refine ⟨ht.1, fun w ow vsw esw hm hw p ty hty => ?_⟩
  show ∃ v, (if w = u then nth? outs p else env (.res w p)) = some v ∧ v.1 = ty
  cases hm with
  | head =>
    have heq : Node.op o vs es = Node.op ow vsw esw := Option.some.inj (hu.symm.trans hw)
    cases heq
    rw [if_pos rfl]
    exact nth_of_typedVals houts hty
  | tail _ hmd =>
    by_cases hwu : w = u
    · subst hwu
      have heq : Node.op o vs es = Node.op ow vsw esw := Option.some.inj (hu.symm.trans hw)
      cases heq
      rw [if_pos rfl]
      exact nth_of_typedVals houts hty
    · rw [if_neg hwu]
      exact ht.2 w ow vsw esw hmd hw p ty hty

private theorem mapMOpt_typed_of_ready {r : Region S} {done : List NodeId} {env : Region.Env Val}
    (hrt : OpRegionTyped r) (hte : TypedEnv r done env)
    {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
    (hu : nth? r.nodes u = some (.op o vs es)) (hready : RefsReady done vs) :
    ∃ args, mapMOpt env vs = some args ∧ TypedVals (S.inVals o) args := by
  have ⟨hlen, hty⟩ := hrt.valInputTyped u o vs es hu
  have go : ∀ (refs : List ValRef) (tys : List Ty),
      refs.length = tys.length →
      (∀ ref, ref ∈ refs → match ref with | .arg _ => True | .res w _ => w ∈ done) →
      (∀ j ref ty, nth? refs j = some ref → nth? tys j = some ty →
        match ref with
        | .arg i => nth? r.inVals i = some ty
        | .res w p => ∃ ow vsw esw, nth? r.nodes w = some (.op ow vsw esw) ∧ nth? (S.outVals ow) p = some ty) →
      ∃ args, mapMOpt env refs = some args ∧ TypedVals tys args := by
    intro refs
    induction refs with
    | nil =>
      intro tys hl _ _
      cases tys with
      | nil => exact ⟨[], rfl, trivial⟩
      | cons _ _ => cases hl
    | cons ref rest ih =>
      intro tys hl hr ht'
      cases tys with
      | nil => cases hl
      | cons ty tys' =>
        have href : ∃ v, env ref = some v ∧ v.1 = ty := by
          have h0 := ht' 0 ref ty rfl rfl
          have hr0 := hr ref (List.Mem.head _)
          cases ref with
          | arg i => exact hte.1 i ty h0
          | res w p =>
            match h0 with
            | ⟨ow, vsw, esw, hw, htp⟩ => exact hte.2 w ow vsw esw hr0 hw p ty htp
        match href, ih tys' (Nat.succ.inj hl) (fun x hx => hr x (List.Mem.tail _ hx))
            (fun j x t hx htx => ht' (j + 1) x t hx htx) with
        | ⟨v, hv, hvt⟩, ⟨args', hargs', htargs'⟩ =>
          refine ⟨v :: args', ?_, ⟨hvt, htargs'⟩⟩
          unfold mapMOpt optCons
          rw [hv, hargs']
          rfl
  exact go vs (S.inVals o) hlen hready hty

private theorem refsReady_head {r : Region S} {done : List NodeId} {u : NodeId}
    {rest : List NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
    (hval : ValidOpSuffix r done (u :: rest)) (hu : nth? r.nodes u = some (.op o vs es)) :
    RefsReady done vs := by
  intro ref href
  cases ref with
  | arg _ => trivial
  | res w p =>
    cases hval.valDep u o vs es (List.Mem.head _) hu w p href with
    | inl hd => exact hd
    | inr hb =>
      cases hb with
      | head hm => exact (not_mem_of_nodup_cons hval.nodup hm).elim
      | tail h' => exact (not_mem_of_nodup_cons hval.nodup (Before.mem_right h')).elim

private theorem notReads_of_before {r : Region S} {done sched : List NodeId}
    (hval : ValidOpSuffix r done sched) {v u : NodeId} {o : S.Op} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)}
    (hv : nth? r.nodes v = some (.op o vs es)) (hvu : Before sched v u) :
    NotReads u vs := by
  intro p hp
  cases hval.valDep v o vs es (Before.mem_left hvu) hv u p hp with
  | inl hd => exact hval.disjDone u (Before.mem_right hvu) hd
  | inr huv => exact Before.asymm hval.nodup hvu huv

private theorem validOpSuffix_step {r : Region S} {done : List NodeId} {u : NodeId}
    {rest : List NodeId} (hval : ValidOpSuffix r done (u :: rest)) :
    ValidOpSuffix r (u :: done) rest where
  nodup := nodup_of_nodup_cons hval.nodup
  inBounds w hw := hval.inBounds w (List.Mem.tail _ hw)
  disjDone w hw hmd := by
    cases hmd with
    | head => exact not_mem_of_nodup_cons hval.nodup hw
    | tail _ hd => exact hval.disjDone w (List.Mem.tail _ hw) hd
  valDep w o vs es hw hnd x p hp := by
    cases hval.valDep w o vs es (List.Mem.tail _ hw) hnd x p hp with
    | inl hd => exact .inl (List.Mem.tail _ hd)
    | inr hb =>
      cases hb with
      | head _ => exact .inl (List.Mem.head _)
      | tail h' => exact .inr h'

private theorem validOpSuffix_after_bubble {r : Region S} {done pre suf : List NodeId} {u : NodeId}
    (hval : ValidOpSuffix r done (pre ++ u :: suf)) :
    ValidOpSuffix r (u :: done) (pre ++ suf) where
  nodup := nodup_drop_of_split hval.nodup
  inBounds w hw :=
    hval.inBounds w (match mem_append_cases hw with
      | .inl hp => mem_append_l _ hp
      | .inr hs => mem_append_r _ (List.Mem.tail _ hs))
  disjDone w hw hmd := by
    have hmOrig : w ∈ pre ++ u :: suf :=
      match mem_append_cases hw with
      | .inl hp => mem_append_l _ hp
      | .inr hs => mem_append_r _ (List.Mem.tail _ hs)
    cases hmd with
    | head =>
      have ⟨_, hnd2, hdisj⟩ := nodup_append_parts hval.nodup
      cases mem_append_cases hw with
      | inl hp => exact hdisj u hp u (List.Mem.head _) rfl
      | inr hs => exact not_mem_of_nodup_cons hnd2 hs
    | tail _ hd => exact hval.disjDone w hmOrig hd
  valDep w o vs es hw hnd x p hp := by
    have hmOrig : w ∈ pre ++ u :: suf :=
      match mem_append_cases hw with
      | .inl hp => mem_append_l _ hp
      | .inr hs => mem_append_r _ (List.Mem.tail _ hs)
    have hwu : w ≠ u := by
      intro heq
      have ⟨_, hnd2, hdisj⟩ := nodup_append_parts hval.nodup
      cases mem_append_cases hw with
      | inl hp => exact hdisj w hp u (List.Mem.head _) heq
      | inr hs => exact not_mem_of_nodup_cons hnd2 (heq ▸ hs)
    cases hval.valDep w o vs es hmOrig hnd x p hp with
    | inl hd => exact .inl (List.Mem.tail _ hd)
    | inr hb =>
      by_cases hxu : x = u
      · exact .inl (hxu ▸ List.Mem.head _)
      · exact .inr (before_drop_of_split hval.nodup hb hxu hwu)

private def opNodeOfMem {r : Region S} (hrt : OpRegionTyped r) {u : NodeId} (hu : u < r.nodes.length) :
    (o : S.Op) × (vs : List ValRef) × (es : List (Eff × EffRef Eff)) ×
      (nth? r.nodes u ≡ some (.op o vs es)) :=
  let ⟨nd, hnd⟩ := valueOfSome (nth? r.nodes u)
    (match hrt.opOnly u hu with | ⟨o, vs, es, h⟩ => ⟨.op o vs es, h⟩)
  match nd, hnd with
  | .op o vs es, hnd => ⟨o, vs, es, hnd⟩
  | .select _ _ _ _, hnd =>
      False.elim (match hrt.opOnly u hu with | ⟨_, _, _, h⟩ => nomatch h.symm.trans hnd.toEq)
  | .gamma _ _ _ _, hnd =>
      False.elim (match hrt.opOnly u hu with | ⟨_, _, _, h⟩ => nomatch h.symm.trans hnd.toEq)
  | .theta _ _ _, hnd =>
      False.elim (match hrt.opOnly u hu with | ⟨_, _, _, h⟩ => nomatch h.symm.trans hnd.toEq)

variable [DecidableEq Eff]

/-- Semantic type preservation on `sem.partialMachine`: typed inputs produce typed outputs. -/
def OpSem.PartialOutTyped (sem : OpSem S Val Part) (I : PState Part → Type) : Prop :=
  ∀ o args p outs p', TypedVals (S.inVals o) args → I p →
    sem.partialMachine ((o, args), p) = .inr (outs, p') →
    TypedVals (S.outVals o) outs

/-- Progress on `sem.partialMachine` for the operations occurring in region `r`: typed inputs
on `I`-satisfying states never fault. -/
def OpSem.RegionNoFault (sem : OpSem S Val Part) (r : Region S) (I : PState Part → Type) : Type :=
  {u : NodeId} → {o : S.Op} → {vs : List ValRef} → {es : List (Eff × EffRef Eff)} →
    nth? r.nodes u = some (.op o vs es) →
    (args : List (Tagged Val)) → TypedVals (S.inVals o) args →
    (p : PState Part) → I p → Refute (sem.partialMachine ((o, args), p) ≡ .inl .fault)

/-- Bubble node `u` from after prefix `pre` to the front (`pre ++ u :: suf ≈ u :: pre ++ suf`)
by structural recursion on `pre`. -/
def bubbleOp (sem : OpSem S Val Part) (within : sem.WritesWithin)
    (asBool : Tagged Val → Option Bool)
    {I : PState Part → Type} (inv : Preserves sem.partialMachine I)
    (outTyped : sem.PartialOutTyped I)
    {r : Region S} (noFault : sem.RegionNoFault r I) (hrt : OpRegionTyped r) (outVals : List ValRef)
    {u : NodeId} {oU : S.Op} {vsU : List ValRef} {esU : List (Eff × EffRef Eff)}
    (hu : nth? r.nodes u ≡ some (.op oU vsU esU)) :
    (pre : List NodeId) → (suf : List NodeId) → (done : List NodeId) →
    (env : Region.Env Val) →
    TypedEnv r done env →
    ValidOpSuffix r done (pre ++ u :: suf) →
    RefsReady done vsU →
    (∀ v oV vsV esV, v ∈ pre → nth? r.nodes v = some (.op oV vsV esV) → S.DisjointEff oV oU) →
    (eqvCongruenceOn sem.partialMachine inv).Rel
      (evalToValsFree asBool r outVals (pre ++ u :: suf) env)
      (evalToValsFree asBool r outVals (u :: pre ++ suf) env)
  | [], _, _, _, _, _, _, _ =>
      (eqvCongruenceOn sem.partialMachine inv).refl _
  | v :: pre', suf, done, env, hte, hval, hreadyU, hdisj =>
      let eqv := eqvCongruenceOn (α := Option (List (Tagged Val))) sem.partialMachine inv
      let ⟨oV, vsV, esV, hv⟩ := opNodeOfMem hrt (hval.inBounds v (List.Mem.head _))
      have hreadyV : RefsReady done vsV := refsReady_head hval hv.toEq
      have hArgsV_ex := mapMOpt_typed_of_ready hrt hte hv.toEq hreadyV
      let ⟨argsV, haV⟩ := valueOfSome (mapMOpt env vsV)
        (match hArgsV_ex with | ⟨a, ha, _⟩ => ⟨a, ha⟩)
      have htArgsV : TypedVals (S.inVals oV) argsV :=
        match hArgsV_ex with
        | ⟨_, ha, ht⟩ => Option.some.inj (ha.symm.trans haV.toEq) ▸ ht
      have hArgsU_ex := mapMOpt_typed_of_ready hrt hte hu.toEq hreadyU
      let ⟨argsU, haU⟩ := valueOfSome (mapMOpt env vsU)
        (match hArgsU_ex with | ⟨a, ha, _⟩ => ⟨a, ha⟩)
      have htArgsU : TypedVals (S.inVals oU) argsU :=
        match hArgsU_ex with
        | ⟨_, ha, ht⟩ => Option.some.inj (ha.symm.trans haU.toEq) ▸ ht
      let stepLhs : Free.Agreement
          (evalToValsFree asBool r outVals (v :: (pre' ++ u :: suf)) env)
          (.request (oV, argsV) fun outsV =>
            evalToValsFree asBool r outVals (pre' ++ u :: suf) (env.bind v outsV)) :=
        Free.Agreement.ofIdentity (evalToValsFreeOpStep asBool r outVals hv haV (pre' ++ u :: suf))
      let stepMid : Free.Agreement
          (.request (oV, argsV) fun outsV =>
            evalToValsFree asBool r outVals (u :: pre' ++ suf) (env.bind v outsV))
          (evalToValsFree asBool r outVals (v :: u :: pre' ++ suf) env) :=
        (Free.Agreement.ofIdentity (evalToValsFreeOpStep asBool r outVals hv haV (u :: pre' ++ suf))).symm
      let hBub : eqv.Rel
          (.request (oV, argsV) fun outsV =>
            evalToValsFree asBool r outVals (pre' ++ u :: suf) (env.bind v outsV))
          (.request (oV, argsV) fun outsV =>
            evalToValsFree asBool r outVals (u :: pre' ++ suf) (env.bind v outsV)) :=
        eqvRequestGuarded inv (oV, argsV) (fun outsV => TypedVals (S.outVals oV) outsV)
          (fun _ hr _ _ hstep => outTyped oV argsV _ _ _ htArgsV hr hstep.toEq)
          (fun outsV houtsV =>
            bubbleOp sem within asBool inv outTyped noFault hrt outVals hu pre' suf (v :: done)
              (env.bind v outsV)
              (typedEnv_bind hte hv.toEq houtsV)
              (validOpSuffix_step hval)
              (fun ref href =>
                match ref, hreadyU ref href with
                | .arg _, _ => trivial
                | .res _ _, hw => List.Mem.tail _ hw)
              (fun w oW vsW esW hm hw => hdisj w oW vsW esW (List.Mem.tail _ hm) hw))
      have hvu : Before (v :: pre' ++ u :: suf) v u :=
        .head (mem_append_r pre' (List.Mem.head _))
      let hneVU : Refute (v ≡ u) := fun heq =>
        False.elim (Before.irrefl hval.nodup (Eq.ndrec (motive := fun z => Before (v :: pre' ++ u :: suf) v z) hvu heq.toEq.symm))
      have hnrV : NotReads u vsV := notReads_of_before hval hv.toEq hvu
      have hnrU : NotReads v vsU := fun p hp =>
        hval.disjDone v (List.Mem.head _) (hreadyU (.res v p) hp)
      let hSwap := evalToValsFreeSwapOp sem within asBool inv r outVals hneVU hv hu hnrV hnrU
        (hdisj v oV vsV esV (List.Mem.head _) hv.toEq)
        env haV haU (noFault hv.toEq argsV htArgsV) (noFault hu.toEq argsU htArgsU) (pre' ++ suf)
      eqv.trans (eqv.agree stepLhs) (eqv.trans hBub (eqv.trans (eqv.agree stepMid) hSwap))

/-- Recursive core of topological-schedule independence (by structural recursion on `sched₂`). -/
def schedulesEqvAux (sem : OpSem S Val Part) (within : sem.WritesWithin)
    (asBool : Tagged Val → Option Bool)
    {I : PState Part → Type} (inv : Preserves sem.partialMachine I)
    (outTyped : sem.PartialOutTyped I)
    {r : Region S} (noFault : sem.RegionNoFault r I) (hrt : OpRegionTyped r) (outVals : List ValRef)
    (sched₂ : List NodeId) :
    (sched₁ done : List NodeId) → (env : Region.Env Val) →
    TypedEnv r done env →
    ValidOpSuffix r done sched₁ →
    ValidOpSuffix r done sched₂ →
    (∀ x, x ∈ sched₁ ↔ x ∈ sched₂) →
    DisjointInversions r sched₁ sched₂ →
    (eqvCongruenceOn sem.partialMachine inv).Rel
      (evalToValsFree asBool r outVals sched₁ env)
      (evalToValsFree asBool r outVals sched₂ env) :=
  match sched₂ with
  | [] => fun sched₁ _ _ _ _ _ hperm _ =>
      match sched₁, hperm with
      | [], _ => (eqvCongruenceOn sem.partialMachine inv).refl _
      | x :: _, hperm => False.elim (nomatch (hperm x).mp (List.Mem.head _))
  | u :: rest₂ => fun sched₁ done env hte hval₁ hval₂ hperm hdisj =>
      let eqv := eqvCongruenceOn (α := Option (List (Tagged Val))) sem.partialMachine inv
      have huMem₁ : u ∈ sched₁ := (hperm u).mpr (List.Mem.head _)
      let ⟨⟨pre, suf⟩, hsplit⟩ := valueOfSome (splitAtNode u sched₁) (splitAtNode_isSome_of_mem huMem₁)
      let hEq₁ : sched₁ ≡ pre ++ u :: suf := splitAtNodeEq u sched₁ hsplit
      have hvalSplit : ValidOpSuffix r done (pre ++ u :: suf) := hEq₁.toEq ▸ hval₁
      let ⟨oU, vsU, esU, hu⟩ := opNodeOfMem hrt (hval₂.inBounds u (List.Mem.head _))
      have hreadyU : RefsReady done vsU := refsReady_head hval₂ hu.toEq
      have hArgsU_ex := mapMOpt_typed_of_ready hrt hte hu.toEq hreadyU
      let ⟨argsU, haU⟩ := valueOfSome (mapMOpt env vsU)
        (match hArgsU_ex with | ⟨a, ha, _⟩ => ⟨a, ha⟩)
      have htArgsU : TypedVals (S.inVals oU) argsU :=
        match hArgsU_ex with
        | ⟨_, ha, ht⟩ => Option.some.inj (ha.symm.trans haU.toEq) ▸ ht
      have hPreDisj : ∀ v oV vsV esV, v ∈ pre → nth? r.nodes v = some (.op oV vsV esV) →
          S.DisjointEff oV oU := by
        intro v oV vsV esV hvPre hv
        have hb₁ : Before sched₁ v u := hEq₁.toEq.symm ▸ before_of_mem_split hvPre
        have hvMem₂ : v ∈ u :: rest₂ := (hperm v).mp (Before.mem_left hb₁)
        have hvu : v ≠ u := fun heq => Before.irrefl hval₁.nodup (heq ▸ hb₁)
        have hb₂ : Before (u :: rest₂) u v := .head (mem_of_mem_cons_of_ne hvMem₂ hvu)
        exact hdisj v u oV vsV esV oU vsU esU hb₁ hb₂ hv hu.toEq
      let hBub := bubbleOp sem within asBool inv outTyped noFault hrt outVals hu pre suf done env
        hte hvalSplit hreadyU hPreDisj
      let hStep1 : eqv.Rel
          (evalToValsFree asBool r outVals sched₁ env)
          (evalToValsFree asBool r outVals (u :: (pre ++ suf)) env) :=
        eqv.trans
          (eqv.agree (Free.Agreement.ofIdentity (Identity.cong (fun l => evalToValsFree asBool r outVals l env) hEq₁)))
          hBub
      let hUnfoldL : Free.Agreement
          (evalToValsFree asBool r outVals (u :: (pre ++ suf)) env)
          (.request (oU, argsU) fun outsU =>
            evalToValsFree asBool r outVals (pre ++ suf) (env.bind u outsU)) :=
        Free.Agreement.ofIdentity (evalToValsFreeOpStep asBool r outVals hu haU (pre ++ suf))
      let hUnfoldR : Free.Agreement
          (.request (oU, argsU) fun outsU =>
            evalToValsFree asBool r outVals rest₂ (env.bind u outsU))
          (evalToValsFree asBool r outVals (u :: rest₂) env) :=
        (Free.Agreement.ofIdentity (evalToValsFreeOpStep asBool r outVals hu haU rest₂)).symm
      have hpermRest : ∀ x, x ∈ pre ++ suf ↔ x ∈ rest₂ := by
        intro x
        constructor
        · intro hx
          have hx₁ : x ∈ pre ++ u :: suf :=
            match mem_append_cases hx with
            | .inl hp => mem_append_l _ hp
            | .inr hs => mem_append_r _ (List.Mem.tail _ hs)
          have hxu : x ≠ u := by
            intro heq; subst heq
            have ⟨_, hnd2, hdisjN⟩ := nodup_append_parts hvalSplit.nodup
            cases mem_append_cases hx with
            | inl hp => exact hdisjN x hp x (List.Mem.head _) rfl
            | inr hs => exact not_mem_of_nodup_cons hnd2 hs
          exact mem_of_mem_cons_of_ne ((hperm x).mp (hEq₁.toEq.symm ▸ hx₁)) hxu
        · intro hx
          have hxu : x ≠ u := fun heq => not_mem_of_nodup_cons hval₂.nodup (heq ▸ hx)
          have hx₁ : x ∈ pre ++ u :: suf := hEq₁.toEq ▸ (hperm x).mpr (List.Mem.tail _ hx)
          cases mem_append_cases hx₁ with
          | inl hp => exact mem_append_l _ hp
          | inr hs => exact mem_append_r _ (mem_of_mem_cons_of_ne hs hxu)
      have hdisjRest : DisjointInversions r (pre ++ suf) rest₂ := by
        intro a b oA vsA esA oB vsB esB hab hba ha hb
        have hb₁ : Before sched₁ a b := hEq₁.toEq.symm ▸ by
          cases mem_append_cases (Before.mem_left hab) with
          | inl hap =>
            cases mem_append_cases (Before.mem_right hab) with
            | inl hbp =>
              have go : ∀ {l₁ l₂ : List NodeId}, (l₁ ++ l₂).Nodup →
                  Before (l₁ ++ l₂) a b → a ∈ l₁ → b ∈ l₁ → Before l₁ a b := by
                intro l₁ l₂ hnd h' ha' hb'
                induction l₁ with
                | nil => exact nomatch ha'
                | cons y ys ih =>
                  cases h' with
                  | head hbm =>
                    cases hb' with
                    | head => exact (not_mem_of_nodup_cons hnd hbm).elim
                    | tail _ hbys => exact .head hbys
                  | tail ht =>
                    cases ha' with
                    | head => exact (not_mem_of_nodup_cons hnd (Before.mem_left ht)).elim
                    | tail _ hays =>
                      cases hb' with
                      | head => exact (not_mem_of_nodup_cons hnd (Before.mem_right ht)).elim
                      | tail _ hbys => exact .tail (ih (nodup_of_nodup_cons hnd) ht hays hbys)
              exact before_append_left (go (nodup_drop_of_split hvalSplit.nodup) hab hap hbp)
            | inr hbs => exact before_append_cross hap (List.Mem.tail _ hbs)
          | inr has =>
            have hnotPre : ∀ x, x ∈ pre → x ∈ suf → False := by
              have ⟨_, _, hdj⟩ := nodup_append_parts hvalSplit.nodup
              intro x hxp hxs
              exact hdj x hxp x (List.Mem.tail _ hxs) rfl
            have go2 : ∀ {l₁ l₂ : List NodeId}, (∀ x, x ∈ l₁ → x ∈ l₂ → False) →
                Before (l₁ ++ l₂) a b → a ∈ l₂ → Before l₂ a b := by
              intro l₁ l₂ hdj h' ha'
              induction l₁ with
              | nil => exact h'
              | cons _ _ ih =>
                cases h' with
                | head _ => exact (hdj a (List.Mem.head _) ha').elim
                | tail ht => exact ih (fun x hx => hdj x (List.Mem.tail _ hx)) ht
            exact before_append_right pre (.tail (go2 hnotPre hab has))
        exact hdisj a b oA vsA esA oB vsB esB hb₁ (.tail hba) ha hb
      let hTail : eqv.Rel
          (.request (oU, argsU) fun outsU =>
            evalToValsFree asBool r outVals (pre ++ suf) (env.bind u outsU))
          (.request (oU, argsU) fun outsU =>
            evalToValsFree asBool r outVals rest₂ (env.bind u outsU)) :=
        eqvRequestGuarded inv (oU, argsU) (fun outsU => TypedVals (S.outVals oU) outsU)
          (fun _ hr _ _ hstep => outTyped oU argsU _ _ _ htArgsU hr hstep.toEq)
          (fun outsU houtsU =>
            schedulesEqvAux sem within asBool inv outTyped noFault hrt outVals
              rest₂ (pre ++ suf) (u :: done) (env.bind u outsU)
              (typedEnv_bind hte hu.toEq houtsU)
              (validOpSuffix_after_bubble hvalSplit)
              (validOpSuffix_step hval₂)
              hpermRest hdisjRest)
      eqv.trans hStep1 (eqv.trans (eqv.agree hUnfoldL) (eqv.trans hTail (eqv.agree hUnfoldR)))

/-- General topological-schedule independence in `Free.Congruence` up to `PRSA.Eqv`:
any two valid topological schedules of a well-typed op-only RVSDG region with linear effect
tokens evaluate to equivalent `Free` trees on any partial state satisfying the invariant `I`. -/
def schedulesEqv (sem : OpSem S Val Part) (within : sem.WritesWithin)
    (asBool : Tagged Val → Option Bool)
    {I : PState Part → Type} (inv : Preserves sem.partialMachine I)
    (outTyped : sem.PartialOutTyped I)
    {r : Region S} (noFault : sem.RegionNoFault r I) (hrt : OpRegionTyped r) (hlin : LinearEff r)
    {sched₁ sched₂ : List NodeId}
    (hval₁ : ValidOpSuffix r [] sched₁) (hval₂ : ValidOpSuffix r [] sched₂)
    (hdep₁ : RespectsDeps r sched₁) (hdep₂ : RespectsDeps r sched₂)
    (hperm : ∀ x, x ∈ sched₁ ↔ x ∈ sched₂)
    {args : List (Tagged Val)} (htArgs : TypedVals r.inVals args) :
    (eqvCongruenceOn sem.partialMachine inv).Rel
      (evalToValsFree asBool r r.outVals sched₁ (Region.Env.ofArgs args))
      (evalToValsFree asBool r r.outVals sched₂ (Region.Env.ofArgs args)) :=
  schedulesEqvAux sem within asBool inv outTyped noFault hrt r.outVals
    sched₂ sched₁ [] (Region.Env.ofArgs args)
    (typedEnv_ofArgs htArgs) hval₁ hval₂ hperm
    (disjointInversions_of_linearEff hval₁.nodup hval₂.nodup hdep₁ hdep₂ hlin)

end ScheduleIndependence

end Sonatina
