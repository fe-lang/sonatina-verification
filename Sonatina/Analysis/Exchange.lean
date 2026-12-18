import Sonatina.Sequent
import Sonatina.Core.Choice
import Sonatina.Analysis.Discover

/-!
# Eliminating an exchange under a conditional

Follow right unit arms to a tensor elimination that returns its two fields
in reverse order. The hole consumes the original pair, so the producer, its
cover and every skipped arm can be shared with the input command.
-/

set_option autoImplicit false
universe s v o a b

namespace Sonatina.Sequent.Exchange

open Prelude Sonatina.Binding Sonatina.Contextual

variable {L : Sig} {A B : Ty L.Base} {Γ Δ Θ : Ctx L.Base}

abbrev Pair {Base : Type s} (A : Ty Base) := Ty.tensor A A
abbrev Handler (L : Sig) (A : Ty L.Base) := {k : Consumer L (Pair A) [Pair A] [] // k.isAcyclic}

/-- The right occurrence supplies the first output field. -/
@[match_pattern] def swap (A : Ty L.Base) : Consumer L (Pair A) [Pair A] [] :=
  .split (.keep (.keep .nil))
    (.cut (.pair .var (.right (.left .nil)) .var) (.left (.left .nil)) .covar)

private abbrev answer (V : L.Base → Type v) (f : PureOp L V) (h : NoEff L)
    (d : Acyclic L [Pair A] Γ) :=
  d.val.runPure V f (d.val.straightOf h d.property)

/-- The carrier V indexes the proof. At every interpretation of the pure
operations in a signature without effects, the run visits the hole with a
particular pair or bypasses it for every filler. Only the plug function is live. -/
structure Site (V : L.Base → Type v) (d : Acyclic L [Pair A] Γ) where
  plug : Handler L A → Acyclic L [Pair A] Γ
  rebuild : plug ⟨swap A, trivial⟩ = d
  reaches : PureOp L V → NoEff L → Env V Γ → Val V (Pair A) → Prop
  visit : ∀ f h ρ xy, reaches f h ρ xy → ∀ k,
    answer V f h (plug k) ρ = k.val.runPure V f (k.val.straightOf h k.property) All.nil xy
  cover : ∀ f h ρ, (∃ xy, reaches f h ρ xy) ∨ ∀ k,
    answer V f h (plug k) ρ = answer V f h d ρ

variable {V : L.Base → Type v}

private def here (p : Producer L (Pair A) Γ) (w : Cover Γ [] Θ) :
    Site V ⟨.cut p w (swap A), trivial⟩ where
  plug := fun k => ⟨.cut p w k.val, k.property⟩
  rebuild := rfl
  reaches := fun f _ ρ xy => p.evalVal V f (w.split ρ).1 = xy
  visit := fun _ _ _ _ e _ => e ▸ rfl
  cover := fun _ _ _ => .inl ⟨_, rfl⟩

private theorem rightThin {U : Ctx L.Base} (u : Cover U [A] [A]) :
    u.thinRight = .id _ := by
  cases u with
  | left t => cases t
  | right t | both t => cases t; rfl

-- Follow only arms that can still return via the sole observed exit.
private def full? {P Q D : Ctx L.Base} (u : Cover P Q D) (e : D = [A]) :
    Option (PLift (Q = [A])) := by
  cases e
  cases u <;> rename_i t <;> cases t
  · exact none
  · exact some ⟨rfl⟩
  · exact some ⟨rfl⟩

/-- The fixed sibling and both covers along the path to a right-arm site.
The variable exit indices let the plug reuse the original covers. -/
private structure RightFrame (L : Sig) (B : Ty L.Base) (D₁ D₃ D U W Δ : Ctx L.Base) where
  left : Consumer L B D₁ U
  acyclic : left.isAcyclic
  exits : Cover D₁ D₃ D
  inputs : Cover U W Δ

private def right {D D₁ D₃ U W : Ctx L.Base} (e : D = [Pair A]) (p : Producer L (.sum B .one) Γ)
    (w : Cover Γ Δ Θ) (arm : RightFrame L B D₁ D₃ D U W Δ)
    {d : Acyclic L D₃ W} (a : D₃ = [Pair A]) (s : Site V (A := A) (Γ := W) (a ▸ d)) :
    Site V (A := A) (Γ := Θ) (e ▸
      (⟨.cut p w (.caseSum arm.left arm.exits arm.inputs (.drop d.val)),
        arm.acyclic, d.property⟩ : Acyclic L D Θ)) where
  plug := fun k =>
    let inner : Acyclic L D₃ W := a.symm ▸ s.plug k
    e ▸ (⟨.cut p w (.caseSum arm.left arm.exits arm.inputs (.drop inner.val)),
      arm.acyclic, inner.property⟩ : Acyclic L D Θ)
  rebuild := by
    cases e; cases a
    exact congrArg (fun x : Acyclic L [Pair A] W =>
      (⟨.cut p w (.caseSum arm.left arm.exits arm.inputs (.drop x.val)),
        arm.acyclic, x.property⟩ : Acyclic L [Pair A] Θ)) s.rebuild
  reaches := fun f h ρ xy =>
    let r := w.split ρ
    p.evalVal V f r.1 = Sum.inr ⟨⟩ ∧ s.reaches f h (arm.inputs.split r.2).2 xy
  visit := by
    cases e; cases a
    intro f h ρ xy hit k
    dsimp only [answer, Command.runPure, Command.runPureIn]
    rw [hit.1]
    dsimp only [Consumer.runPureIn, Sum.elim]
    rw [rightThin arm.exits]
    exact s.visit f h _ _ hit.2 k
  cover := by
    cases e; cases a
    intro f h ρ
    cases tag : p.evalVal V f (w.split ρ).1 with
    | inl x =>
      right
      intro k
      dsimp only [answer, Command.runPure, Command.runPureIn]
      rw [tag]
      rfl
    | inr x =>
      cases s.cover f h (arm.inputs.split (w.split ρ).2).2 with
      | inl hit =>
        obtain ⟨xy, a⟩ := hit
        exact .inl ⟨xy, tag, a⟩
      | inr same =>
        right
        intro k
        dsimp only [answer, Command.runPure, Command.runPureIn]
        rw [tag]
        dsimp only [Consumer.runPureIn, Sum.elim]
        rw [rightThin arm.exits]
        exact same k

-- A tag command can take a different exit and bypass the entire case.
private def joined {D D₁ D₂ D₃ D₄ U W : Ctx L.Base} (e : D = [Pair A])
    (p : Acyclic L (.sum B .one :: D₂) Γ) (v : Cover D₂ D₄ D) (b : D₄ = [Pair A])
    (w : Cover Γ Δ Θ) (arm : RightFrame L B D₁ D₃ D₄ U W Δ)
    {d : Acyclic L D₃ W} (a : D₃ = [Pair A]) (s : Site V (A := A) (Γ := W) (a ▸ d)) :
    Site V (A := A) (Γ := Θ) (e ▸
      (⟨.join p.val v w (.caseSum arm.left arm.exits arm.inputs (.drop d.val)),
        p.property, arm.acyclic, d.property⟩ : Acyclic L D Θ)) where
  plug := fun k =>
    let inner : Acyclic L D₃ W := a.symm ▸ s.plug k
    e ▸ (⟨.join p.val v w (.caseSum arm.left arm.exits arm.inputs (.drop inner.val)),
      p.property, arm.acyclic, inner.property⟩ : Acyclic L D Θ)
  rebuild := by
    cases e; cases a; cases b
    exact congrArg (fun x : Acyclic L [Pair A] W =>
      (⟨.join p.val v w (.caseSum arm.left arm.exits arm.inputs (.drop x.val)),
        p.property, arm.acyclic, x.property⟩ : Acyclic L [Pair A] Θ)) s.rebuild
  reaches := fun f h ρ xy =>
    let r := w.split ρ
    p.val.runPureIn V f (.keep (v.thinLeft.comp (.id _))) (p.val.straightOf h p.property) r.1 = Sum.inl (.inr ⟨⟩) ∧
      s.reaches f h (arm.inputs.split r.2).2 xy
  visit := by
    cases e; cases a; cases b
    intro f h ρ xy hit k
    dsimp only [answer, Command.runPure, Command.runPureIn]
    rw [hit.1]
    dsimp only [Consumer.runPureIn, Sum.elim]
    rw [rightThin v, rightThin arm.exits]
    exact s.visit f h _ _ hit.2 k
  cover := by
    cases e; cases a; cases b
    intro f h ρ
    cases tag : p.val.runPureIn V f (.keep (v.thinLeft.comp (.id _)))
        (p.val.straightOf h p.property) (w.split ρ).1 with
    | inr z =>
      right
      intro k
      dsimp only [answer, Command.runPure, Command.runPureIn]
      rw [tag]
      rfl
    | inl x =>
      cases x with
      | inl _ =>
        right
        intro k
        dsimp only [answer, Command.runPure, Command.runPureIn]
        rw [tag]
        rfl
      | inr _ =>
        cases s.cover f h (arm.inputs.split (w.split ρ).2).2 with
        | inl hit =>
          obtain ⟨xy, a⟩ := hit
          exact .inl ⟨xy, tag, a⟩
        | inr same =>
          right
          intro k
          dsimp only [answer, Command.runPure, Command.runPureIn]
          rw [tag]
          dsimp only [Consumer.runPureIn, Sum.elim]
          rw [rightThin v, rightThin arm.exits]
          exact same k

-- Structural recursion needs a variable exit index. Its equality erases.
set_option backward.match.sparseCases false in
private def scan {A : Ty L.Base} : {D Γ : Ctx L.Base} → (d : Command L D Γ) →
    (ha : d.isAcyclic) → (e : D = [Pair A]) →
      Option (Site V (A := A) (Γ := Γ) (e ▸ (⟨d, ha⟩ : Acyclic L D Γ)))
  | _, _, .cut p w (.caseSum l u c (.drop (A := .one) body)), ha, e =>
    match full? u e with
    | some ⟨a⟩ => (scan (A := A) body ha.2 a).map (right e p w ⟨l, ha.1, u, c⟩ a)
    | none => none
  | _, _, .join p v w (.caseSum l u c (.drop (A := .one) body)), ha, e =>
    match full? v e with
    | none => none
    | some ⟨b⟩ =>
      match full? u b with
      | some ⟨a⟩ => (scan (A := A) body ha.2.2 a).map (joined e ⟨p, ha.1⟩ v b w ⟨l, ha.2.1, u, c⟩ a)
      | none => none
  | _, _, .cut p w (swap _), _, rfl => some (here p w)
  | _, _, _, _, _ => none

/-- Search cuts and joins with right unit arms, including a possible root
exchange. Skip tag computations, the pair supplier and left arms. -/
def find (d : Acyclic L [Pair A] Γ) : Option (Site V d) :=
  scan (A := A) d.val d.property rfl

variable {O : Type o} {d : Acyclic L [Pair A] Γ}
variable (V) (f : PureOp L V) (h : NoEff L)

def tests (admit : Env V Γ → Prop) (observe : Val V (Pair A) → O) :
    Tests (Acyclic L [Pair A] Γ) O :=
  .ofEq ({ρ // admit ρ}) fun t c => observe (ExitVal.get (answer V f h c t.val))

namespace Site

variable (s : Site V d) (admit : Env V Γ → Prop) (observe : Val V (Pair A) → O)

def factor {V : L.Base → Type v} (s : Site V d) : Hole.Factor s.plug d := ⟨⟨swap A, trivial⟩, s.rebuild⟩

/-- Only pairs actually delivered at admitted inputs constrain the observer. -/
def Need : Prop :=
  ∀ ρ, admit ρ → ∀ xy, s.reaches f h ρ xy → observe xy.swap = observe xy

theorem symmetric (symm : ∀ xy : Val V (Pair A), observe xy.swap = observe xy) :
    s.Need V f h admit observe :=
  fun _ _ xy _ => symm xy

theorem sufficient (ok : s.Need V f h admit observe) :
    Equivalent ((tests V f h admit observe).pull s.plug) ⟨swap A, trivial⟩ ⟨.covar, trivial⟩ := by
  intro t
  obtain ⟨ρ, pre⟩ := t
  change observe (ExitVal.get (answer V f h (s.plug ⟨swap A, trivial⟩) ρ)) =
    observe (ExitVal.get (answer V f h (s.plug ⟨.covar, trivial⟩) ρ))
  cases s.cover f h ρ with
  | inl hit =>
    obtain ⟨xy, e⟩ := hit
    rw [s.visit f h ρ xy e, s.visit f h ρ xy e]
    exact ok ρ pre xy e
  | inr same => rw [same, same]

theorem necessary (eq : Equivalent (tests V f h admit observe) d (s.plug ⟨.covar, trivial⟩)) :
    s.Need V f h admit observe := by
  intro ρ pre xy e
  have agree := s.factor.necessary (Δ := tests V f h admit observe) (x := ⟨.covar, trivial⟩) eq ⟨ρ, pre⟩
  change observe (ExitVal.get (answer V f h (s.plug ⟨swap A, trivial⟩) ρ)) =
    observe (ExitVal.get (answer V f h (s.plug ⟨.covar, trivial⟩) ρ)) at agree
  rw [s.visit f h ρ xy e, s.visit f h ρ xy e] at agree
  exact agree

def certify (ok : s.Need V f h admit observe) : Candidate (tests V f h admit observe) d :=
  .refill s.factor ⟨.covar, trivial⟩ (s.sufficient V f h admit observe ok)

/-- For this exchange, agreement on the first field forces both fields
of every reached pair to be equal. -/
theorem samePair (ok : s.Need V f h admit Prod.fst) : s.Need V f h admit id := by
  intro ρ pre xy hit
  have e : xy.2 = xy.1 := ok ρ pre xy hit
  exact Prod.ext e e.symm

private theorem sameExit {x y : ExitVal V [Pair A]} (same : ExitVal.get x = ExitVal.get y) :
    x = y := by
  cases x with
  | inr z => nomatch z
  | inl a =>
    cases y with
    | inr z => nomatch z
    | inl b => exact congrArg Sum.inl (show a = b from same)

/-- Transport arbitrary result evidence only under full pair equality.
A weaker observation can still justify a candidate via `certify`. -/
def refill (S : Container.DepPoly.{_, _, a, b} (interaction V [Pair A] Γ))
    (ok : s.Need V f h (fun ρ => Nonempty (S.Pre ρ)) id)
    (good : Container.Evidence S (answer V f h d)) :
    Container.Evidence S (answer V f h (s.plug ⟨.covar, trivial⟩)) :=
  Command.refill V f (d.val.straightOf h d.property) S
    (K := fun k => (s.plug k).val) ⟨⟨swap A, trivial⟩, congrArg Subtype.val s.rebuild⟩
    ⟨.covar, trivial⟩ ((s.plug _).val.straightOf h (s.plug _).property)
    (fun ρ pre => sameExit V (s.sufficient V f h _ id ok ⟨ρ, ⟨pre⟩⟩)) good

end Site

variable (admit : Env V Γ → Prop) (observe : Val V (Pair A) → O)

/-- A miss needs no proof and produces no alternative. -/
def obligation : Option (Site V d) → Prop
  | none => True
  | some s => s.Need V f h admit observe

/-- A symmetric observer discharges the obligation for any command. -/
theorem bySymmetry (symm : ∀ xy : Val V (Pair A), observe xy.swap = observe xy)
    (found : Option (Site V d)) : obligation V f h admit observe found := by
  cases found with
  | none => exact True.intro
  | some s => exact s.symmetric V f h admit observe symm

/-- A checker can decline to decide. Only a positive decision rebuilds the path. -/
def alternatives : (found : Option (Site V d)) → Option (Decidable (obligation V f h admit observe found)) →
    List (Candidate (tests V f h admit observe) d)
  | none, _ => []
  | some _, none | some _, some (.isFalse _) => []
  | some s, some (.isTrue ok) => [s.certify V f h admit observe ok]

/-- The caller discharges the symbolic condition under its own contract.
The original heads the pool, including on a miss or a refutation. Ties
retain the original. -/
def select (found : Option (Site V d))
    (check : Option (Decidable (obligation V f h admit observe found)))
    (cost : Acyclic L [Pair A] Γ → Nat) :=
  Candidate.choose cost (alternatives V f h admit observe found check)

end Sonatina.Sequent.Exchange

namespace Sonatina.Sequent.Exchange

open Prelude Sonatina.Binding Sonatina.Contextual

universe p e t
variable {L : Sig.{s,p,e}} {A B : Ty L.Base} {D Γ E Θ : Ctx L.Base}

set_option backward.match.sparseCases false in
/-- Propose forwarding the original pair to the very same exit. Its fields
must agree in type even when the enclosing interface has many exits. -/
private def bypass [DecidableEq L.Base] : Command L D Γ → Option (Command L D Γ)
  | .cut (A := .tensor A B) p w
      (.split (.keep (.keep .nil)) (.cut (.pair .var (.right (.left .nil)) .var)
          (.left (.left .nil)) .covar)) =>
      if h : A = B then some (by cases h; exact .cut p w .covar) else none
  | _ => none

/-- Search arbitrary command contexts, including effect continuations and
loop bodies. Discharge the observation on the entire plugged program.
An unknown verdict or a counterexample leaves the exchange in place. -/
def discover [DecidableEq L.Base] {O : Type o}
    (obs : Tests.{_,o,t} (Command L E Θ) O)
    (check : ∀ x y, Option (Decidable (Equivalent obs x y))) : Discover.Site obs :=
  Discover.walk obs fun k d =>
    match bypass d with
    | none => []
    | some e =>
      let replacement := k.plug e
      match check (k.plug d) replacement with
      | none => []
      | some cert =>
        match cert with
        | .isTrue h => [⟨replacement, h⟩]
        | .isFalse _ => []

end Sonatina.Sequent.Exchange
