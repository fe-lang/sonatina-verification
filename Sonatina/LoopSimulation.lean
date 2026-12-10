import Prelude

/-!
# Simulations of loops

A loop body `F : Rel A (B ⊕ A)` has its runs `Prelude.Loop F`. A simulation of a body `F` by a
body `G` (`StepSim`) has a relation of the inputs and a relation of the results. It gives, for
each exit run of `F` from a related input, a run of the loop of `G` with a related result, and
for each continue run of `F`, a path of continue runs of `G` (`Prelude.Steps`) to a related
input. A simulation of the bodies gives a simulation of the loops (`StepSim.run`), by the
initial property of the loop (`Prelude.Loop.elim`). Simulations have an identity (`StepSim.refl`)
and a composition (`StepSim.trans`).

## References

Bloom, Ésik, "Iteration Theories", Springer 1993, for the iteration of a map `X → X + Y`.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

variable {A B A' B' A'' B'' : Type}

/-- A path of continue runs of a loop body, and then a run of the loop. -/
def Loop.afterSteps {G : Rel.{0, 0, 0} A' (B' ⊕ A')} {y : B'} :
    {x x' : A'} → Steps G.continues x x' → Loop G x' y → Loop G x y
  | _, _, .refl, l => l
  | _, _, .cons g p, l => .next g (Loop.afterSteps p l)

/-- A simulation of the loop body `F` by the loop body `G`, with the relation `I` of the inputs
and the relation `O` of the results: an exit run of `F` has a run of the loop of `G` with a
related result, and a continue run of `F` has a path of continue runs of `G` to a related
input. -/
structure StepSim (F : Rel.{0, 0, 0} A (B ⊕ A)) (G : Rel.{0, 0, 0} A' (B' ⊕ A'))
    (I : A → A' → Type) (O : B → B' → Type) where
  /-- The run of the loop of `G` for an exit run of `F`. -/
  exit : (a : A) → (b : B) → F a (.inl b) → (x : A') → I a x → (y : B') × Loop G x y × O b y
  /-- The path of continue runs of `G` for a continue run of `F`. -/
  next : (a a' : A) → F a (.inr a') → (x : A') → I a x →
    (x' : A') × Steps G.continues x x' × I a' x'

namespace StepSim

variable {F : Rel.{0, 0, 0} A (B ⊕ A)} {G : Rel.{0, 0, 0} A' (B' ⊕ A')}
  {H : Rel.{0, 0, 0} A'' (B'' ⊕ A'')}

/-- A run of the loop of `F` from an input has a run of the loop of `G` from each related input,
with a related result. -/
def run {I : A → A' → Type} {O : B → B' → Type} (sim : StepSim F G I O) :
    {a : A} → {b : B} → Loop F a b → (x : A') → I a x → (y : B') × Loop G x y × O b y :=
  Loop.elim (R := fun a b => (x : A') → I a x → (y : B') × Loop G x y × O b y)
    (fun a b p x i => sim.exit a b p x i)
    (fun a a' _ p ih x i =>
      let mid := sim.next a a' p x i
      let rest := ih mid.1 mid.2.2
      ⟨rest.1, Loop.afterSteps mid.2.1 rest.2.1, rest.2.2⟩)

/-- A path of continue runs of `F` from an input has a path of continue runs of `G` from each
related input, to a related input. -/
def steps {I : A → A' → Type} {O : B → B' → Type} (sim : StepSim F G I O) :
    {a a' : A} → Steps F.continues a a' → (x : A') → I a x →
    (x' : A') × Steps G.continues x x' × I a' x'
  | _, _, .refl, x, i => ⟨x, .refl, i⟩
  | _, _, .cons (b := a₁) p rest, x, i =>
    let mid := sim.next _ a₁ p x i
    let tail := sim.steps rest mid.1 mid.2.2
    ⟨tail.1, mid.2.1.append tail.2.1, tail.2.2⟩

/-- The simulation of a loop body by itself, with the identity of the inputs and the identity of
the results. -/
def refl (F : Rel.{0, 0, 0} A (B ⊕ A)) : StepSim F F (fun a x => x ≡ a) (fun b y => y ≡ b) where
  exit _ b p _ e := ⟨b, .exit (Identity.transport (fun v => F v (.inl b)) e.symm p), .refl⟩
  next _ a' p _ e :=
    ⟨a', Steps.single (Identity.transport (fun v => F v (.inr a')) e.symm p), .refl⟩

/-- The composition of two simulations. Two inputs are related when a middle input is related to
the two, and two results are related when a middle result is related to the two. -/
def trans {I₁ : A → A' → Type} {O₁ : B → B' → Type} {I₂ : A' → A'' → Type}
    {O₂ : B' → B'' → Type} (first : StepSim F G I₁ O₁) (second : StepSim G H I₂ O₂) :
    StepSim F H (fun a z => (x : A') × I₁ a x × I₂ x z) (fun b d => (y : B') × O₁ b y × O₂ y d)
    where
  exit a b p z i :=
    let mid := first.exit a b p i.1 i.2.1
    let last := second.run mid.2.1 z i.2.2
    ⟨last.1, last.2.1, mid.1, mid.2.2, last.2.2⟩
  next a a' p z i :=
    let mid := first.next a a' p i.1 i.2.1
    let last := second.steps mid.2.1 z i.2.2
    ⟨last.1, last.2.1, mid.1, mid.2.2, last.2.2⟩

end StepSim

end Sonatina
