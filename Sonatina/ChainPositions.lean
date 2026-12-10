import Sonatina.FragmentLink

/-!
# The positions of a chain and the loop over them

The runs of a chain of points are nested links: the link of the first point with the chain of
the rest, at each composition (`Fragment.chain`). This module gives the same runs from one loop
over all the points of the chain.

A position of a chain is an entry of one of its points (`Chain.Pos`). One step at a position is
a run of the point of the position, and the route of its response through the compositions of
the chain: a response of the chain, or a next position with a state (`Fragment.Out`,
`Chain.steps`). `Chain.toChain` is the theorem: a run of the loop of these steps from an entry
of the chain is a run of the chain. At one link it is `Joined.toLink`: the loop over the
entries of the first part and the positions of the second part gives the rounds of the link,
when each run of the loop of the second part is a run of the second part. The proof is the
initial property of the loop (`Loop.elim`) with the rounds from a position as the invariant
(`Joined.Rounds`). This is one direction of the pairing identity of iteration: a loop over a
sum is a loop over the first summand whose body has a loop over the second summand.

For a chain whose points are functions of their entry (`Chain.step`), `Chain.iter` is the
outcome after a number of steps, and a run from this outcome is a run from the first outcome
(`Chain.ofIter`). `Chain.start b n s` is the outcome at the start of the point `n` with the
state `s`. Two theorems give the next outcome of a step from the response of its point:

- `Chain.fallStep`: a point that goes to its end is followed by the start of the next point;
- `Chain.jumpLanded`: a point that leaves to a label is followed by a position at a binder of
  the label, or the chain leaves at a reference to the label.

## References

H. Bekić, "Definable operations in general algebras, and the theory of automata and
flowcharts", IBM Laboratory Vienna, 1969 (in "Programming Languages and Their Definition",
LNCS 177, Springer, 1984), and S. L. Bloom, Z. Ésik, "Iteration Theories: The Equational Logic
of Iterative Processes", Springer, 1993, for the pairing identity. A. Rouvoet, R. Krebbers,
E. Visser, "Intrinsically Typed Compilation with Nameless Labels", Proc. ACM Program. Lang. 5
(POPL), 2021, for the interfaces and their composition.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

variable {L St E : Type}

/-! ### Outcomes -/

/-- An outcome of one step at a position: a response, or a next position with a state. -/
abbrev Fragment.Out (St E : Type) (K : Intf L) (P : Type) : Type := Response St E K ⊕ (P × St)

/-- The runs from an outcome to a response: a response is its own run, and a position has the
runs of the loop. -/
def Fragment.RunsFrom {K : Intf L} {P : Type} (G : Rel.{0, 0, 0} (P × St) (Fragment.Out St E K P)) :
    Fragment.Out St E K P → Response St E K → Type
  | .inl r', r => r' ≡ r
  | .inr m, r => Loop G m r

/-- The outcome at a position with a state, and the end of a fragment with no position. -/
def Fragment.Out.ofPos {K : Intf L} {P : Type} : Option P → St → Fragment.Out St E K P
  | some p, s => .inr (p, s)
  | none, s => .inl (.inr (none, s))

open Fragment (Out RunsFrom)

/-! ### One link whose second part is a loop over positions -/

namespace Joined

variable {K₁ K₂ K : Intf L} {P₂ : Type}

/-- A position of the joined loop of a link: an entry of the first part, or a position of the
second part. -/
abbrev Pos (K₁ : Intf L) (P₂ : Type) : Type := K₁.Entry ⊕ P₂

/-- The outcome at a reference of the second part: a reference of the link, or the entry at its
binder in the first part. -/
def backAt {ℓ : L} (s : St) : Elem ℓ K.imp ⊕ Elem ℓ K₁.exp → Out St E K (Pos K₁ P₂)
  | .inl q => .inl (.inr (some ⟨ℓ, q⟩, s))
  | .inr k => .inr (.inl (some ⟨ℓ, k⟩), s)

/-- The outcome at a response of the second part. -/
def back (σ : Comp K₁ K₂ K) : Response St E K₂ → Out St E K (Pos K₁ P₂)
  | .inl stop => .inl (.inl stop)
  | .inr (none, s) => .inl (.inr (none, s))
  | .inr (some ⟨_, p⟩, s) => backAt s (σ.exitRight p)

/-- The outcome of the joined loop at an outcome of the second part. -/
def ofRight (σ : Comp K₁ K₂ K) : Out St E K₂ P₂ → Out St E K (Pos K₁ P₂)
  | .inl r₂ => back σ r₂
  | .inr (p, s) => .inr (.inr p, s)

/-- The outcome at a point of the link: an entry of the first part is a position, and an entry
of the second part has the outcome `ent₂` of the second part. -/
def enter (σ : Comp K₁ K₂ K) (ent₂ : K₂.Entry × St → Out St E K₂ P₂) :
    Fragment.Mid St K₁ K₂ → Out St E K (Pos K₁ P₂)
  | (.inl e₁, s) => .inr (.inl e₁, s)
  | (.inr e₂, s) => ofRight σ (ent₂ (e₂, s))

/-- The outcome after the route of a response of the first part. -/
def afterLeft (σ : Comp K₁ K₂ K) (ent₂ : K₂.Entry × St → Out St E K₂ P₂) :
    Response St E K ⊕ Fragment.Mid St K₁ K₂ → Out St E K (Pos K₁ P₂)
  | .inl r => .inl r
  | .inr m => enter σ ent₂ m

/-- One step of the joined loop: a run of the first part with the route of its response, or
one step of the second part. -/
def steps (σ : Comp K₁ K₂ K) (F₁ : Fragment St E K₁)
    (G₂ : Rel.{0, 0, 0} (P₂ × St) (Out St E K₂ P₂)) (ent₂ : K₂.Entry × St → Out St E K₂ P₂) :
    Rel.{0, 0, 0} (Pos K₁ P₂ × St) (Out St E K (Pos K₁ P₂))
  | (.inl e₁, s), y =>
    (r₁ : Response St E K₁) × F₁ (e₁, s) r₁ ×
      (afterLeft σ ent₂ (Fragment.afterLeft σ r₁) ≡ y)
  | (.inr p, s), y => (o : Out St E K₂ P₂) × G₂ (p, s) o × (ofRight σ o ≡ y)

/-- An outcome of the joined loop agrees with a route of the link: the same response, or the
same entry of the first part. -/
def Agrees : Out St E K (Pos K₁ P₂) → Response St E K ⊕ Fragment.Mid St K₁ K₂ → Type
  | .inl r, x => x ≡ .inl r
  | .inr (.inl e₁, s), x => x ≡ .inr (.inl e₁, s)
  | .inr (.inr _, _), _ => Empty

/-- The outcome at a reference of the second part agrees with its route. -/
def backAtAgrees {ℓ : L} (s : St) : (x : Elem ℓ K.imp ⊕ Elem ℓ K₁.exp) →
    Agrees (P₂ := P₂) (backAt s x) (Fragment.afterRightAt (E := E) (K₂ := K₂) s x)
  | .inl _ => .refl
  | .inr _ => .refl

/-- The outcome at a response of the second part agrees with its route. -/
def backAgrees (σ : Comp K₁ K₂ K) : (r₂ : Response St E K₂) →
    Agrees (P₂ := P₂) (back σ r₂) (Fragment.afterRight σ r₂)
  | .inl _ => .refl
  | .inr (none, _) => .refl
  | .inr (some ⟨_, p⟩, s) => backAtAgrees s (σ.exitRight p)

variable (σ : Comp K₁ K₂ K) (F₁ : Fragment St E K₁) (F₂ : Fragment St E K₂)
  (G₂ : Rel.{0, 0, 0} (P₂ × St) (Out St E K₂ P₂)) (ent₂ : K₂.Entry × St → Out St E K₂ P₂)

/-- The rounds of the link from a position of the joined loop. An entry of the first part has
the rounds from this entry. A position of the second part has the rounds from each entry of
the second part whose runs follow from the runs of the loop of the second part at the
position. -/
def Rounds : Pos K₁ P₂ × St → Response St E K → Type
  | (.inl e₁, s), r => Loop (Fragment.round σ F₁ F₂) (.inl e₁, s) r
  | (.inr p, s), r =>
    (a₂ : K₂.Entry × St) → ((r₂ : Response St E K₂) → Loop G₂ (p, s) r₂ → F₂ a₂ r₂) →
      Loop (Fragment.round σ F₁ F₂) (.inr a₂.1, a₂.2) r

/-- The rounds of the link after an outcome of the joined loop. -/
def Rest : Out St E K (Pos K₁ P₂) → Response St E K → Type
  | .inl r', r => r' ≡ r
  | .inr m, r => Rounds σ F₁ F₂ G₂ m r

variable {σ F₁ F₂ G₂ ent₂} {r : Response St E K}

/-- The rounds from an entry of the second part with a run to the response `r₂`, from the
rounds after the outcome at `r₂`. -/
def rightDone (a₂ : K₂.Entry × St) (r₂ : Response St E K₂) (run₂ : F₂ a₂ r₂) :
    (y : Out St E K (Pos K₁ P₂)) → Agrees y (Fragment.afterRight σ r₂) →
      Rest σ F₁ F₂ G₂ y r → Loop (Fragment.round σ F₁ F₂) (.inr a₂.1, a₂.2) r
  | .inl _, agrees, rest => .exit ⟨.inr r₂, run₂, agrees.trans (Identity.cong Sum.inl rest)⟩
  | .inr (.inl _, _), agrees, rest => .next ⟨.inr r₂, run₂, agrees⟩ rest
  | .inr (.inr _, _), agrees, _ => agrees.elim

/-- The rounds from an entry of the second part, from the rounds after its outcome. -/
def enterRight (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) (a₂ : K₂.Entry × St) :
    (o : Out St E K₂ P₂) → ent₂ a₂ ≡ o → (y : Out St E K (Pos K₁ P₂)) → ofRight σ o ≡ y →
      Rest σ F₁ F₂ G₂ y r → Loop (Fragment.round σ F₁ F₂) (.inr a₂.1, a₂.2) r
  | .inr (_, _), eq, _, same, rest =>
    (Identity.transport (fun y => Rest σ F₁ F₂ G₂ y r) same.symm rest) a₂
      (fun r₂ l => h₂ a₂ r₂ (Identity.transport (fun o => RunsFrom G₂ o r₂) eq.symm l))
  | .inl r₂, eq, y, same, rest =>
    rightDone a₂ r₂
      (h₂ a₂ r₂ (Identity.transport (fun o => RunsFrom G₂ o r₂) eq.symm Identity.refl)) y
      (Identity.transport (fun y => Agrees y (Fragment.afterRight σ r₂)) same (backAgrees σ r₂))
      rest

/-- The rounds from a point of the link with a round to `x`, from the rounds after the outcome
at `x`. -/
def afterRound (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) {m : Fragment.Mid St K₁ K₂} :
    (x : Response St E K ⊕ Fragment.Mid St K₁ K₂) → Fragment.round σ F₁ F₂ m x →
      (y : Out St E K (Pos K₁ P₂)) → afterLeft σ ent₂ x ≡ y → Rest σ F₁ F₂ G₂ y r →
        Loop (Fragment.round σ F₁ F₂) m r
  | .inl _, rd, _, same, rest =>
    .exit (Identity.transport (fun v => Fragment.round σ F₁ F₂ m (.inl v))
      (Identity.transport (fun y => Rest σ F₁ F₂ G₂ y r) same.symm rest) rd)
  | .inr (.inl _, _), rd, _, same, rest =>
    .next rd (Identity.transport (fun y => Rest σ F₁ F₂ G₂ y r) same.symm rest)
  | .inr (.inr e₂, s'), rd, y, same, rest =>
    .next rd (enterRight h₂ (e₂, s') (ent₂ (e₂, s')) .refl y same rest)

/-- The rounds from a position, from one step of the joined loop and the rounds after its
outcome. -/
def advance (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) :
    (m : Pos K₁ P₂ × St) → (y : Out St E K (Pos K₁ P₂)) → steps σ F₁ G₂ ent₂ m y →
      Rest σ F₁ F₂ G₂ y r → Rounds σ F₁ F₂ G₂ m r
  | (.inl _, _), y, ⟨r₁, run₁, same⟩, rest =>
    afterRound h₂ (Fragment.afterLeft σ r₁) ⟨.inl r₁, run₁, .refl⟩ y same rest
  | (.inr _, _), _, ⟨.inr (_, _), g, same⟩, rest => fun a₂ acc =>
    (Identity.transport (fun y => Rest σ F₁ F₂ G₂ y r) same.symm rest) a₂
      (fun r₂ l => acc r₂ (.next g l))
  | (.inr _, _), y, ⟨.inl r₂, g, same⟩, rest => fun a₂ acc =>
    rightDone a₂ r₂ (acc r₂ (.exit g)) y
      (Identity.transport (fun y => Agrees y (Fragment.afterRight σ r₂)) same (backAgrees σ r₂))
      rest

/-- A run of the joined loop from a position gives the rounds of the link from the
position. -/
def toRounds (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) {m : Pos K₁ P₂ × St} {r : Response St E K}
    (l : Loop (steps σ F₁ G₂ ent₂) m r) : Rounds σ F₁ F₂ G₂ m r :=
  Loop.elim (R := Rounds σ F₁ F₂ G₂)
    (fun m r g => advance h₂ m (.inl r) g .refl)
    (fun m m' _ g ih => advance h₂ m (.inr m') g ih) l

/-- The rounds of the link after an outcome, from the runs of the joined loop from it. -/
def restOfRuns (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) :
    (y : Out St E K (Pos K₁ P₂)) → RunsFrom (steps σ F₁ G₂ ent₂) y r → Rest σ F₁ F₂ G₂ y r
  | .inl _, h => h
  | .inr _, l => toRounds h₂ l

/-- The rounds of the link from a point, from the runs of the joined loop from its outcome. -/
def ofMid (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) :
    (m : Fragment.Mid St K₁ K₂) → RunsFrom (steps σ F₁ G₂ ent₂) (enter σ ent₂ m) r →
      Loop (Fragment.round σ F₁ F₂) m r
  | (.inl _, _), l => toRounds h₂ l
  | (.inr e₂, s), h =>
    enterRight h₂ (e₂, s) (ent₂ (e₂, s)) .refl (ofRight σ (ent₂ (e₂, s))) .refl
      (restOfRuns h₂ _ h)

/-- A run of the joined loop from an entry of the link is a run of the link, when each run of
the loop of the second part from an entry is a run of the second part. -/
def toLink (h₂ : (a₂ : K₂.Entry × St) → (r₂ : Response St E K₂) →
      RunsFrom G₂ (ent₂ a₂) r₂ → F₂ a₂ r₂) (a : K.Entry × St) (r : Response St E K)
    (h : RunsFrom (steps σ F₁ G₂ ent₂) (enter σ ent₂ (Fragment.start σ a)) r) :
    Fragment.link σ F₁ F₂ a r :=
  ofMid h₂ (Fragment.start σ a) h

/-! #### A first part that is a function, and a second part with a step function -/

/-- One step of the joined loop, from the response function of the first part and the step
function of the second part. -/
def step (σ : Comp K₁ K₂ K) (f₁ : K₁.Entry × St → Response St E K₁)
    (ent₂ : K₂.Entry × St → Out St E K₂ P₂) (g₂ : P₂ × St → Out St E K₂ P₂) :
    Pos K₁ P₂ × St → Out St E K (Pos K₁ P₂)
  | (.inl e₁, s) => afterLeft σ ent₂ (Fragment.afterLeft σ (f₁ (e₁, s)))
  | (.inr p, s) => ofRight σ (g₂ (p, s))

/-- The step function of the joined loop gives a step of the joined loop. -/
def stepOk (σ : Comp K₁ K₂ K) (f₁ : K₁.Entry × St → Response St E K₁)
    (ent₂ : K₂.Entry × St → Out St E K₂ P₂) {G₂ : Rel.{0, 0, 0} (P₂ × St) (Out St E K₂ P₂)}
    (g₂ : P₂ × St → Out St E K₂ P₂) (ok₂ : (m : P₂ × St) → G₂ m (g₂ m)) :
    (m : Pos K₁ P₂ × St) → steps σ (Rel.graph f₁) G₂ ent₂ m (step σ f₁ ent₂ g₂ m)
  | (.inl e₁, s) => ⟨f₁ (e₁, s), .refl, .refl⟩
  | (.inr p, s) => ⟨g₂ (p, s), ok₂ (p, s), .refl⟩

/-- A condition at a position of the joined loop: the condition `A₁` of an entry of the first
part, or the condition `A₂` of a position of the second part. -/
def At (A₁ : K₁.Entry → Type) (A₂ : P₂ → Type) : Pos K₁ P₂ → Type
  | .inl e => A₁ e
  | .inr p => A₂ p

/-- The number of the point of a position of the joined loop: `0` for the first part. -/
def index (i₂ : P₂ → Nat) : Pos K₁ P₂ → Nat
  | .inl _ => 0
  | .inr p => i₂ p + 1

end Joined

/-- An entry is a binder of the label `ℓ`. -/
def Intf.Entry.IsBinder {K : Intf L} (ℓ : L) : K.Entry → Type
  | none => Empty
  | some ⟨ℓ', _⟩ => ℓ' ≡ ℓ

/-! ### The loop over the positions of a chain -/

namespace Chain

variable {I : Type} {R : I → I → Intf L → Type}

/-- A position of a chain: an entry of one of its points. -/
def Pos : {i k : I} → {K : Intf L} → IStar R i k K → Type
  | _, _, _, .nil _ => Empty
  | _, _, _, .cons (l := K₁) _ _ b => Joined.Pos K₁ (Pos b)

/-- The outcome at an entry of a chain: the position of the entry at its point, and the end of
the chain for the start of the empty chain. -/
def enter : {i k : I} → {K : Intf L} → (b : IStar R i k K) → K.Entry × St → Out St E K (Pos b)
  | _, _, _, .nil _, a => .inl (Fragment.toEnd a)
  | _, _, _, .cons _ σ b, a => Joined.enter σ (enter b) (Fragment.start σ a)

/-- One step of a chain at a position: a run of the point of the position, and the route of
its response. -/
def steps (pd : {i j : I} → {K : Intf L} → R i j K → Fragment St E K) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) →
      Rel.{0, 0, 0} (Pos b × St) (Out St E K (Pos b))
  | _, _, _, .nil _ => fun _ _ => Empty
  | _, _, _, .cons x σ b => Joined.steps σ (pd x) (steps pd b) (enter b)

/-- A run of the loop over the positions of a chain, from an entry of the chain, is a run of
the chain. -/
def toChain (pd : {i j : I} → {K : Intf L} → R i j K → Fragment St E K) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) → (a : K.Entry × St) →
      (r : Response St E K) → RunsFrom (steps pd b) (enter b a) r → Fragment.chain pd b a r
  | _, _, _, .nil _, _, _, h => h
  | _, _, _, .cons _ _ b, a, r, h => Joined.toLink (toChain pd b) a r h

/-! #### The points by their number -/

/-- The position of the start of the point `n`. -/
def posAt : {i k : I} → {K : Intf L} → (b : IStar R i k K) → Nat → Option (Pos b)
  | _, _, _, .nil _, _ => none
  | _, _, _, .cons _ _ _, 0 => some (Sum.inl none)
  | _, _, _, .cons _ _ b, n + 1 => (posAt b n).map Sum.inr

/-- The outcome at the start of the point `n` with a state, and the end of the chain when it
has no such point. -/
def start {i k : I} {K : Intf L} (b : IStar R i k K) (n : Nat) (s : St) : Out St E K (Pos b) :=
  Out.ofPos (posAt b n) s

/-- The number of the point of a position. -/
def index : {i k : I} → {K : Intf L} → (b : IStar R i k K) → Pos b → Nat
  | _, _, _, .nil _ => fun _ => 0
  | _, _, _, .cons _ _ b => Joined.index (index b)

/-- A condition of the point of a position with the entry of the position. -/
def At (A : {i j : I} → {K : Intf L} → R i j K → K.Entry → Type) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) → Pos b → Type
  | _, _, _, .nil _ => fun _ => Empty
  | _, _, _, .cons x _ b => Joined.At (A x) (At A b)

/-- The position is at a binder of the label `ℓ`. -/
abbrev AtLabel (ℓ : L) {i k : I} {K : Intf L} (b : IStar R i k K) : Pos b → Type :=
  At (fun {_ _ : I} {K : Intf L} (_ : R _ _ K) (e : K.Entry) => e.IsBinder ℓ) b

/-- The entry at the start of a chain is the start of its first point. -/
def enterStart (s : St) : {i k : I} → {K : Intf L} → (b : IStar R i k K) →
    enter (E := E) b (none, s) ≡ start b 0 s
  | _, _, _, .nil _ => .refl
  | _, _, _, .cons _ _ _ => .refl

/-! #### Chains of functions -/

variable (res : {i j : I} → {K : Intf L} → R i j K → K.Entry × St → Response St E K)

/-- One step at a position, for points that are functions of their entry. -/
def step : {i k : I} → {K : Intf L} → (b : IStar R i k K) → Pos b × St → Out St E K (Pos b)
  | _, _, _, .nil _ => fun m => nomatch m.1
  | _, _, _, .cons x σ b => Joined.step σ (res x) (enter b) (step b)

/-- The step function gives a step of the chain. -/
def stepOk : {i k : I} → {K : Intf L} → (b : IStar R i k K) → (m : Pos b × St) →
    steps (fun x => Rel.graph (res x)) b m (step res b m)
  | _, _, _, .nil _ => fun m => nomatch m.1
  | _, _, _, .cons x σ b => Joined.stepOk σ (res x) (enter b) (step res b) (stepOk b)

/-- The outcome after at most `n` steps from an outcome. -/
def iter {i k : I} {K : Intf L} (b : IStar R i k K) :
    Nat → Out St E K (Pos b) → Out St E K (Pos b)
  | 0, o => o
  | _ + 1, .inl r => .inl r
  | n + 1, .inr m => iter b n (step res b m)

/-- A run of the loop from a position, from a step at the position and a run from its
outcome. -/
def prepend {i k : I} {K : Intf L} {b : IStar R i k K} {m : Pos b × St}
    {r : Response St E K} : (y : Out St E K (Pos b)) →
    steps (fun x => Rel.graph (res x)) b m y →
      RunsFrom (steps (fun x => Rel.graph (res x)) b) y r →
        Loop (steps (fun x => Rel.graph (res x)) b) m r
  | .inl _, g, eq =>
    .exit (Identity.transport (fun v => steps (fun x => Rel.graph (res x)) b m (.inl v)) eq g)
  | .inr _, g, l => .next g l

/-- A run from the outcome after `n` steps is a run from the outcome. -/
def ofIter {i k : I} {K : Intf L} (b : IStar R i k K) : (n : Nat) → (o : Out St E K (Pos b)) →
    (r : Response St E K) → RunsFrom (steps (fun x => Rel.graph (res x)) b) (iter res b n o) r →
      RunsFrom (steps (fun x => Rel.graph (res x)) b) o r
  | 0, _, _, h => h
  | _ + 1, .inl _, _, h => h
  | n + 1, .inr m, r, h =>
    prepend res (step res b m) (stepOk res b m) (ofIter b n (step res b m) r h)

/-- A run of the chain from its start, from a response after `n` steps from the start. -/
def runOfIter {i k : I} {K : Intf L} (b : IStar R i k K) (n : Nat) (s : St)
    (r : Response St E K) (h : iter res b n (start b 0 s) ≡ .inl r) :
    Fragment.chain (fun x => Rel.graph (res x)) b (none, s) r :=
  toChain (fun x => Rel.graph (res x)) b (none, s) r
    (Identity.transport (fun o => RunsFrom (steps (fun x => Rel.graph (res x)) b) o r)
      (enterStart s b).symm
      (ofIter res b n (start b 0 s) r
        (Identity.transport (fun o => RunsFrom (steps (fun x => Rel.graph (res x)) b) o r)
          h.symm Identity.refl)))

end Chain

/-! ### The outcome of a step from the response of its point -/

/-- An outcome after a step to the label `ℓ` with the state `s'`: a position with the
condition `A`, or a reference of the fragment to `ℓ`. -/
def Fragment.Out.Landed {K : Intf L} {P : Type} (ℓ : L) (s' : St) (A : P → Type) :
    Out St E K P → Type
  | .inr (p, s) => A p × (s ≡ s')
  | .inl (.inr (some ⟨ℓ', _⟩, s)) => (ℓ' ≡ ℓ) × (s ≡ s')
  | .inl (.inr (none, _)) => Empty
  | .inl (.inl _) => Empty

namespace Joined

open Fragment.Out (Landed)

variable {K₁ K₂ K : Intf L} {P₂ : Type} {ℓ : L} {s' : St} {A₂ : P₂ → Type}

/-- The outcome at a reference of the second part to `ℓ` is after a step to `ℓ`. -/
def backAtLanded {ℓ' : L} (same : ℓ' ≡ ℓ) (s : St) (st : s ≡ s') :
    (x : Elem ℓ' K.imp ⊕ Elem ℓ' K₁.exp) →
      Landed (E := E) ℓ s' (At (Intf.Entry.IsBinder ℓ) A₂) (backAt s x)
  | .inl _ => (same, st)
  | .inr _ => (same, st)

/-- The outcome of the joined loop at an outcome of the second part after a step to `ℓ`. -/
def ofRightLanded (σ : Comp K₁ K₂ K) : (o : Out St E K₂ P₂) → Landed ℓ s' A₂ o →
    Landed ℓ s' (At (Intf.Entry.IsBinder ℓ) A₂) (ofRight σ o)
  | .inr (_, _), h => h
  | .inl (.inr (some ⟨_, q⟩, s)), h => backAtLanded h.1 s h.2 (σ.exitRight q)
  | .inl (.inr (none, _)), h => h.elim
  | .inl (.inl _), h => h.elim

/-- The outcome at a reference of the first part to `ℓ` is after a step to `ℓ`. -/
def afterLeftAtLanded (σ : Comp K₁ K₂ K) (ent₂ : K₂.Entry × St → Out St E K₂ P₂)
    (ih : (k : Elem ℓ K₂.exp) → Landed ℓ s' A₂ (ent₂ (some ⟨ℓ, k⟩, s'))) :
    (x : Elem ℓ K.imp ⊕ Elem ℓ K₂.exp) →
      Landed ℓ s' (At (Intf.Entry.IsBinder ℓ) A₂)
        (afterLeft σ ent₂ (Fragment.afterLeftAt (E := E) (K₁ := K₁) s' x))
  | .inl _ => (.refl, .refl)
  | .inr k => ofRightLanded σ _ (ih k)

/-- The outcome at a binder of the link with the label `ℓ` is after a step to `ℓ`. -/
def enterAtLanded (σ : Comp K₁ K₂ K) (ent₂ : K₂.Entry × St → Out St E K₂ P₂)
    (ih : (k : Elem ℓ K₂.exp) → Landed ℓ s' A₂ (ent₂ (some ⟨ℓ, k⟩, s'))) :
    (x : Elem ℓ K₁.exp ⊕ Elem ℓ K₂.exp) →
      Landed ℓ s' (At (Intf.Entry.IsBinder ℓ) A₂) (enter σ ent₂ (Fragment.startAt s' x))
  | .inl _ => (.refl, .refl)
  | .inr k => ofRightLanded σ _ (ih k)

/-- A step of the joined loop whose point leaves to `ℓ` with the state `s'` has an outcome
after a step to `ℓ`. -/
def jumpLanded (σ : Comp K₁ K₂ K) (f₁ : K₁.Entry × St → Response St E K₁)
    (ent₂ : K₂.Entry × St → Out St E K₂ P₂) (g₂ : P₂ × St → Out St E K₂ P₂) (s : St)
    {J₂ : P₂ → Type}
    (ihEnter : (k : Elem ℓ K₂.exp) → Landed ℓ s' A₂ (ent₂ (some ⟨ℓ, k⟩, s')))
    (ihStep : (p : P₂) → J₂ p → Landed ℓ s' A₂ (g₂ (p, s))) :
    (p : Pos K₁ P₂) →
      At (fun e => (q : Elem ℓ K₁.imp) × (f₁ (e, s) ≡ .inr (some ⟨ℓ, q⟩, s'))) J₂ p →
        Landed ℓ s' (At (Intf.Entry.IsBinder ℓ) A₂) (step σ f₁ ent₂ g₂ (p, s))
  | .inl _, ⟨q, same⟩ =>
    Identity.transport
      (fun r₁ => Landed ℓ s' (At (Intf.Entry.IsBinder ℓ) A₂)
        (afterLeft σ ent₂ (Fragment.afterLeft σ r₁)))
      same.symm (afterLeftAtLanded σ ent₂ ihEnter (σ.exitLeft q))
  | .inr p, j => ofRightLanded σ _ (ihStep p j)

/-- The outcome of the joined loop at the outcome of a position of the second part. -/
def ofRightOfPos (σ : Comp K₁ K₂ K) (s : St) : (o : Option P₂) →
    ofRight (E := E) σ (Out.ofPos o s) ≡ Out.ofPos (o.map (Sum.inr (α := K₁.Entry))) s
  | some _ => .refl
  | none => .refl

/-- A step of the joined loop whose point stops has the stop as its outcome. -/
def stopStep (σ : Comp K₁ K₂ K) (f₁ : K₁.Entry × St → Response St E K₁)
    (ent₂ : K₂.Entry × St → Out St E K₂ P₂) (g₂ : P₂ × St → Out St E K₂ P₂) (s : St)
    {stop : E} {S₂ : P₂ → Type} (ih : (p : P₂) → S₂ p → g₂ (p, s) ≡ .inl (.inl stop)) :
    (p : Pos K₁ P₂) → At (fun e => f₁ (e, s) ≡ .inl stop) S₂ p →
      step σ f₁ ent₂ g₂ (p, s) ≡ .inl (.inl stop)
  | .inl _, h => Identity.cong (fun r₁ => afterLeft σ ent₂ (Fragment.afterLeft σ r₁)) h
  | .inr p, h => Identity.cong (ofRight σ) (ih p h)

/-- A condition at a position follows from a condition at the position that implies it. -/
def At.map {A₁ B₁ : K₁.Entry → Type} {A₂ B₂ : P₂ → Type} (f₁ : (e : K₁.Entry) → A₁ e → B₁ e)
    (f₂ : (p : P₂) → A₂ p → B₂ p) : (p : Pos K₁ P₂) → At A₁ A₂ p → At B₁ B₂ p
  | .inl e, h => f₁ e h
  | .inr p, h => f₂ p h

end Joined

namespace Chain

open Fragment.Out (Landed)

variable {I : Type} {R : I → I → Intf L → Type}

/-- An entry of a chain at a binder of `ℓ` has an outcome at a binder of `ℓ`. -/
def enterLanded {ℓ : L} {s : St} : {i k : I} → {K : Intf L} → (b : IStar R i k K) →
    (k' : Elem ℓ K.exp) → Landed (E := E) ℓ s (AtLabel ℓ b) (enter b (some ⟨ℓ, k'⟩, s))
  | _, _, _, .nil e, k' => (Perm.noElem e.exp k').elim
  | _, _, _, .cons _ σ b, k' => Joined.enterAtLanded σ (enter b) (enterLanded b) (σ.entry k')

variable (res : {i j : I} → {K : Intf L} → R i j K → K.Entry × St → Response St E K)

/-- The point of a position leaves to the label `ℓ` from the state `s`, with the state `s'`. -/
abbrev Jumps (ℓ : L) (s s' : St) {i k : I} {K : Intf L} (b : IStar R i k K) : Pos b → Type :=
  At (fun {_ _ : I} {K : Intf L} (x : R _ _ K) (e : K.Entry) =>
    (q : Elem ℓ K.imp) × (res x (e, s) ≡ .inr (some ⟨ℓ, q⟩, s'))) b

/-- The point of a position goes to its end from the state `s`, with the state `s'`. -/
abbrev Falls (s s' : St) {i k : I} {K : Intf L} (b : IStar R i k K) : Pos b → Type :=
  At (fun {_ _ : I} {K : Intf L} (x : R _ _ K) (e : K.Entry) =>
    res x (e, s) ≡ .inr (none, s')) b

/-- The step of a point that leaves to `ℓ` has an outcome at a binder of `ℓ`, or the chain
leaves at a reference to `ℓ`. -/
def jumpLanded {ℓ : L} {s s' : St} : {i k : I} → {K : Intf L} → (b : IStar R i k K) →
    (p : Pos b) → Jumps res ℓ s s' b p → Landed ℓ s' (AtLabel ℓ b) (step res b (p, s))
  | _, _, _, .nil _, _, j => j.elim
  | _, _, _, .cons x σ b, p, j =>
    Joined.jumpLanded σ (res x) (enter b) (step res b) s (enterLanded b)
      (fun p₂ j₂ => jumpLanded b p₂ j₂) p j

/-- The step at a position of the first point of a chain whose point goes to its end, and at a
position of the rest whose step is the start of the next point. -/
def fallCons {s s' : St} {i j k : I} {K₁ K₂ K : Intf L} (x : R i j K₁) (σ : Comp K₁ K₂ K)
    (b : IStar R j k K₂)
    (ih : (p : Pos b) → Falls res s s' b p → step res b (p, s) ≡ start b (index b p + 1) s') :
    (p : Joined.Pos K₁ (Pos b)) →
      Joined.At (fun e => res x (e, s) ≡ .inr (none, s')) (Falls res s s' b) p →
        Joined.step σ (res x) (enter b) (step res b) (p, s) ≡
          start (IStar.cons x σ b) (Joined.index (index b) p + 1) s'
  | .inl _, f =>
    (Identity.cong (fun r₁ => Joined.afterLeft σ (enter b) (Fragment.afterLeft σ r₁)) f).trans
      ((Identity.cong (Joined.ofRight σ) (enterStart s' b)).trans
        (Joined.ofRightOfPos σ s' (posAt b 0)))
  | .inr p, f =>
    (Identity.cong (Joined.ofRight σ) (ih p f)).trans
      (Joined.ofRightOfPos σ s' (posAt b (index b p + 1)))

/-- The step of a point that goes to its end is the start of the next point. -/
def fallStep {s s' : St} : {i k : I} → {K : Intf L} → (b : IStar R i k K) → (p : Pos b) →
    Falls res s s' b p → step res b (p, s) ≡ start b (index b p + 1) s'
  | _, _, _, .nil _, _, f => f.elim
  | _, _, _, .cons x σ b, p, f =>
    @fallCons L St E I R res s s' _ _ _ _ _ _ x σ b (fun p' f' => fallStep b p' f') p f

/-- The point of a position stops from the state `s`, with the stop `stop`. -/
abbrev Stops (s : St) (stop : E) {i k : I} {K : Intf L} (b : IStar R i k K) : Pos b → Type :=
  At (fun {_ _ : I} {K : Intf L} (x : R _ _ K) (e : K.Entry) => res x (e, s) ≡ .inl stop) b

/-- The step of a point that stops has the stop as its outcome. -/
def stopStep {s : St} {stop : E} : {i k : I} → {K : Intf L} → (b : IStar R i k K) →
    (p : Pos b) → Stops res s stop b p → step res b (p, s) ≡ .inl (.inl stop)
  | _, _, _, .nil _, _, h => h.elim
  | _, _, _, .cons x σ b, p, h =>
    Joined.stopStep σ (res x) (enter b) (step res b) s (fun p₂ h₂ => stopStep b p₂ h₂) p h

end Chain

/-- A condition of the point of a position follows from a condition that implies it at each
point. -/
def Chain.At.map {I : Type} {R : I → I → Intf L → Type}
    {A B : {i j : I} → {K : Intf L} → R i j K → K.Entry → Type}
    (f : {i j : I} → {K : Intf L} → (x : R i j K) → (e : K.Entry) → A x e → B x e) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) → (p : Chain.Pos b) →
      Chain.At A b p → Chain.At B b p
  | _, _, _, .nil _, _, h => h.elim
  | _, _, _, .cons x _ b, p, h =>
    Joined.At.map (f x) (fun p₂ h₂ => Chain.At.map f b p₂ h₂) p h

end Sonatina
