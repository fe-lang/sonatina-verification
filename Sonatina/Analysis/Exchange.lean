import Sonatina.Sequent
import Sonatina.Core.Choice

/-!
# Eliminating an exchange under a conditional

Follow right unit arms to a tensor elimination that returns its two fields
in reverse order. The hole consumes the original pair, so the producer, its
split and every skipped arm can be shared with the input command.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s o a b

namespace Sonatina.Sequent.Exchange

open Prelude Sonatina.Binding Sonatina.Contextual

variable {L : Sig} {A B : Ty L.Base} {Γ Δ Θ : Ctx L.Base}

abbrev Pair {Base : Type s} (A : Ty Base) := Ty.tensor A A
abbrev Handler (L : Sig) (A : Ty L.Base) := Consumer L .pure (Pair A) [Pair A] []

/-- The right occurrence supplies the first output field. -/
@[match_pattern] def swap (A : Ty L.Base) : Handler L A :=
  .split (.cut (.pair .var (.right (.left .nil)) .var) (.left (.left .nil)) (.covar .here))

/-- The run either visits the hole with a particular pair, or bypasses
it. Both laws quantify over every filler. Only the plug function is live. -/
structure Site (d : Command L .pure [Pair A] Γ) where
  plug : Handler L A → Command L .pure [Pair A] Γ
  rebuild : plug (swap A) = d
  reaches : Env L Γ → Val L (Pair A) → Prop
  visit : ∀ ρ xy, reaches ρ xy → ∀ k, (plug k).run ρ = k.run All.nil xy
  cover : ∀ ρ, (∃ xy, reaches ρ xy) ∨ ∀ k, (plug k).run ρ = d.run ρ

private def here (p : Producer L (Pair A) Γ) (w : Split Γ [] Θ) :
    Site (.cut p w (swap A)) where
  plug := fun k => .cut p w k
  rebuild := rfl
  reaches := fun ρ xy => p.run (w.partition ρ).1 = xy
  visit := fun _ _ e _ => e ▸ rfl
  cover := fun _ => .inl ⟨_, rfl⟩

-- Keep D abstract when building the plug closure so every level reuses
-- the same exit context. Specialize to the singleton only in the proofs.
private def right {D : Ctx L.Base} (e : D = [Pair A]) (p : Producer L (.sum B .one) Γ) (w : Split Γ Δ Θ)
    (l : Consumer L .pure B D Δ) {d : Command L .pure D Δ}
    (s : Site (A := A) (Γ := Δ) (e ▸ d)) :
    Site (A := A) (Γ := Θ) (e ▸ Command.cut p w (.caseSum l (.drop d))) where
  plug := fun k => e ▸ Command.cut p w (.caseSum l (.drop (e.symm ▸ s.plug k)))
  rebuild := by
    cases e
    exact congrArg (fun x => Command.cut p w (.caseSum l (.drop x))) s.rebuild
  reaches := fun ρ xy =>
    let r := w.partition ρ
    p.run r.1 = Sum.inr ⟨⟩ ∧ s.reaches r.2 xy
  visit := by
    cases e
    intro ρ xy hit k
    dsimp only [Command.run, Command.eval, ← Producer.run.eq_def]
    rw [hit.1]
    exact s.visit _ _ hit.2 k
  cover := by
    cases e
    intro ρ
    cases h : p.run (w.partition ρ).1 with
    | inl x =>
      right
      intro k
      dsimp only [Command.run, Command.eval, ← Producer.run.eq_def]
      rw [h]
      rfl
    | inr x =>
      cases s.cover (w.partition ρ).2 with
      | inl hit =>
        obtain ⟨xy, e⟩ := hit
        exact .inl ⟨xy, h, e⟩
      | inr same =>
        right
        intro k
        dsimp only [Command.run, Command.eval, ← Producer.run.eq_def]
        rw [h]
        exact same k

-- Structural recursion needs variable mode and exit indices. Both
-- equalities erase. Match only discarded unit payloads in the right arm.
set_option backward.match.sparseCases false in
private def scan {A : Ty L.Base} : {m : Mode} → {D Γ : Ctx L.Base} → (d : Command L m D Γ) →
    (h : m = .pure) → (e : D = [Pair A]) →
      Option (Site (A := A) (Γ := Γ) (h ▸ e ▸ d))
  | _, _, _, .cut p w (.caseSum l (.drop (A := .one) body)), rfl, e =>
    (scan (A := A) body rfl e).map (right e p w l)
  | _, _, _, .cut p w (swap _), rfl, rfl => some (here p w)
  | _, _, _, _, _, _ => none

/-- Search a chain of right unit arms, including a possible root exchange.
A different consumer ends the search. Skip the tag producers, pair supplier
and left arms. -/
def find (d : Command L .pure [Pair A] Γ) : Option (Site d) :=
  scan (A := A) d rfl rfl

variable {O : Type o} {d : Command L .pure [Pair A] Γ}

def tests (admit : Env L Γ → Prop) (observe : Val L (Pair A) → O) :
    Tests (Command L .pure [Pair A] Γ) O where
  Test := {ρ // admit ρ}
  observe t c := observe (c.run t.val)

namespace Site

variable (s : Site d) (admit : Env L Γ → Prop) (observe : Val L (Pair A) → O)

def factor : Hole.Factor s.plug d := ⟨swap A, s.rebuild⟩

/-- Only pairs actually delivered at admitted inputs constrain the observer. -/
def Need : Prop :=
  ∀ ρ, admit ρ → ∀ xy, s.reaches ρ xy → observe xy.swap = observe xy

theorem symmetric (symm : ∀ xy : Val L (Pair A), observe xy.swap = observe xy) :
    s.Need admit observe :=
  fun _ _ xy _ => symm xy

theorem sufficient (h : s.Need admit observe) :
    Equivalent ((tests admit observe).pull s.plug) (swap A) (.covar .here) := by
  intro t
  obtain ⟨ρ, ok⟩ := t
  change observe ((s.plug (swap A)).run ρ) = observe ((s.plug (.covar .here)).run ρ)
  cases s.cover ρ with
  | inl hit =>
    obtain ⟨xy, e⟩ := hit
    rw [s.visit ρ xy e, s.visit ρ xy e]
    exact h ρ ok xy e
  | inr same => rw [same, same]

theorem necessary (h : Equivalent (tests admit observe) d (s.plug (.covar .here))) :
    s.Need admit observe := by
  intro ρ ok xy e
  have eq := s.factor.necessary (Δ := tests admit observe) (x := .covar .here) h ⟨ρ, ok⟩
  change observe ((s.plug (swap A)).run ρ) = observe ((s.plug (.covar .here)).run ρ) at eq
  rw [s.visit ρ xy e, s.visit ρ xy e] at eq
  exact eq

def certify (h : s.Need admit observe) : Candidate (tests admit observe) d :=
  .refill s.factor (.covar .here) (s.sufficient admit observe h)

/-- For this exchange, agreement on the first field forces both fields
of every reached pair to be equal. -/
theorem samePair (h : s.Need admit Prod.fst) : s.Need admit id := by
  intro ρ ok xy hit
  have e : xy.2 = xy.1 := h ρ ok xy hit
  exact Prod.ext e e.symm

/-- Transport arbitrary result evidence only under full pair equality.
A weaker observation can still justify a candidate via `certify`. -/
def refill (S : Container.DepPoly.{_, _, a, b} (interaction L (Pair A) Γ))
    (h : s.Need (fun ρ => Nonempty (S.Pre ρ)) id)
    (good : Container.Evidence S d.run) : Container.Evidence S (s.plug (.covar .here)).run :=
  Command.refill S s.factor (.covar .here)
    (fun ρ pre => s.sufficient _ id h ⟨ρ, ⟨pre⟩⟩) good

end Site

variable (admit : Env L Γ → Prop) (observe : Val L (Pair A) → O)

/-- A miss needs no proof and produces no alternative. -/
def obligation : Option (Site d) → Prop
  | none => True
  | some s => s.Need admit observe

/-- A symmetric observer discharges the obligation for any command. -/
theorem bySymmetry (symm : ∀ xy : Val L (Pair A), observe xy.swap = observe xy)
    (found : Option (Site d)) : obligation admit observe found := by
  cases found with
  | none => exact True.intro
  | some s => exact s.symmetric admit observe symm

/-- A checker can decline to decide. Only a positive decision rebuilds the path. -/
def alternatives : (found : Option (Site d)) → Option (Decidable (obligation admit observe found)) →
    List (Candidate (tests admit observe) d)
  | none, _ => []
  | some _, none | some _, some (.isFalse _) => []
  | some s, some (.isTrue ok) => [s.certify admit observe ok]

/-- The caller discharges the symbolic condition under its own contract.
The original heads the pool, including on a miss or a refutation. -/
def select (found : Option (Site d))
    (check : Option (Decidable (obligation admit observe found)))
    (cost : Command L .pure [Pair A] Γ → Nat) :=
  Candidate.choose cost (alternatives admit observe found check)

end Sonatina.Sequent.Exchange
