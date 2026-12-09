import Sonatina.LabelRoute
import Sonatina.Bytecode

/-!
# Open fragments of code and their link

An open fragment of code at a label interface `K` has entries and exits. An entry is its start
or one of its binders (`Intf.Entry`), and an exit is its end or one of its references
(`Intf.Exit`). The runs of a fragment are a relation from an entry with a state to a response:
a stop, or an exit with a state (`Fragment`).

`Fragment.link σ F₁ F₂` is the link of two fragments along a composition `σ` of their
interfaces. A point of the link is an entry of one part with a state. One round is a run of one
part and the route of its response: the end of the first part is the start of the second part,
a reference that the composition binds is the entry at its binder in the other part, and each
other response is a response of the link. The link is the loop of the rounds (`Prelude.Loop`).
A jump to a label that the composition binds continues the loop, so a jump to an earlier
binder has no count of rounds in the runs.

A label has a condition, and it is the condition at each jump to the label and at its binder
(`Fragment.Pre`, `Fragment.Post`). `Fragment.Sound P Q F` is the evidence that each run of `F`
from an entry with its condition has a response with its condition. The rule of the link gives
this evidence for the link of two fragments, for each composition of their interfaces
(`Fragment.Sound.link`): it is the initial property of the loop (`Loop.elim`), with the
conditions at the entries of the two parts as the invariant.

The runs of a chain of points (`IStar`) are the link of its first point and the rest at each
composition (`Fragment.chain`), and the rule of the link at each composition gives the evidence
of the chain from the evidence of each point (`Fragment.Sound.chain`).

A `Runner` is a search for a run from each input. The search of a loop takes a count of rounds
(`Runner.loop`), in the form of `Prelude.Loop.fuel` for a body with a search.
`Fragment.found` is the evidence of the condition of the response at the run that a search
finds.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for the interfaces and their composition. G. Tan,
A. W. Appel, "A Compositional Logic for Control Flow", VMCAI 2006, for fragments with several
entries and exits, the conditions of their labels, and the rule of their composition.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

variable {L : Type}

/-! ### Entries, exits, and responses -/

/-- A label with one of its positions in a label context. -/
abbrev LabelIn (xs : List L) : Type := (ℓ : L) × Elem ℓ xs

/-- An entry of a fragment at the interface `K`: its start, or one of its binders. -/
abbrev Intf.Entry (K : Intf L) : Type := Option (LabelIn K.exp)

/-- An exit of a fragment at the interface `K`: its end, or one of its references. -/
abbrev Intf.Exit (K : Intf L) : Type := Option (LabelIn K.imp)

/-- The response of a fragment: a stop, or an exit with a state. -/
abbrev Response (St E : Type) (K : Intf L) : Type := E ⊕ (K.Exit × St)

/-- The runs of an open fragment at the interface `K`, from an entry with a state. -/
abbrev Fragment (St E : Type) (K : Intf L) : Type 1 :=
  Rel.{0, 0, 0} (K.Entry × St) (Response St E K)

namespace Fragment

/-! ### The link of two fragments -/

section Link

variable {St E : Type} {K₁ K₂ K : Intf L}

/-- The response at the end of a fragment with the state of the entry. -/
def toEnd : K.Entry × St → Response St E K := fun a => .inr (none, a.2)

/-- A point of a link of two fragments: an entry of one part with a state. -/
abbrev Mid (St : Type) (K₁ K₂ : Intf L) : Type := (K₁.Entry ⊕ K₂.Entry) × St

/-- The route of a reference of the first part: a reference of the link, or the entry at its
binder in the second part. -/
def afterLeftAt {ℓ : L} (s : St) :
    Elem ℓ K.imp ⊕ Elem ℓ K₂.exp → Response St E K ⊕ Mid St K₁ K₂
  | .inl q => .inl (.inr (some ⟨ℓ, q⟩, s))
  | .inr k => .inr (.inr (some ⟨ℓ, k⟩), s)

/-- The route of a response of the first part: its end is the start of the second part. -/
def afterLeft (σ : Comp K₁ K₂ K) : Response St E K₁ → Response St E K ⊕ Mid St K₁ K₂
  | .inl stop => .inl (.inl stop)
  | .inr (none, s) => .inr (.inr none, s)
  | .inr (some ⟨_, p⟩, s) => afterLeftAt s (σ.exitLeft p)

/-- The route of a reference of the second part: a reference of the link, or the entry at its
binder in the first part. -/
def afterRightAt {ℓ : L} (s : St) :
    Elem ℓ K.imp ⊕ Elem ℓ K₁.exp → Response St E K ⊕ Mid St K₁ K₂
  | .inl q => .inl (.inr (some ⟨ℓ, q⟩, s))
  | .inr k => .inr (.inl (some ⟨ℓ, k⟩), s)

/-- The route of a response of the second part: its end is the end of the link. -/
def afterRight (σ : Comp K₁ K₂ K) : Response St E K₂ → Response St E K ⊕ Mid St K₁ K₂
  | .inl stop => .inl (.inl stop)
  | .inr (none, s) => .inl (.inr (none, s))
  | .inr (some ⟨_, p⟩, s) => afterRightAt s (σ.exitRight p)

/-- The runs of the two parts at a point of the link. -/
def parts (F₁ : Fragment St E K₁) (F₂ : Fragment St E K₂) :
    Rel.{0, 0, 0} (Mid St K₁ K₂) (Response St E K₁ ⊕ Response St E K₂)
  | (.inl e, s), .inl r => F₁ (e, s) r
  | (.inr e, s), .inr r => F₂ (e, s) r
  | (.inl _, _), .inr _ => Empty
  | (.inr _, _), .inl _ => Empty

/-- The route of a response of one part. -/
def route (σ : Comp K₁ K₂ K) :
    Response St E K₁ ⊕ Response St E K₂ → Response St E K ⊕ Mid St K₁ K₂
  | .inl r => afterLeft σ r
  | .inr r => afterRight σ r

/-- One round of a link: a run of one part, and the route of its response. -/
abbrev round (σ : Comp K₁ K₂ K) (F₁ : Fragment St E K₁) (F₂ : Fragment St E K₂) :
    Rel.{0, 0, 0} (Mid St K₁ K₂) (Response St E K ⊕ Mid St K₁ K₂) :=
  Rel.seq (parts F₁ F₂) (Rel.graph (route σ))

/-- The point of the link at a binder of the composite, from its part. -/
def startAt {ℓ : L} (s : St) : Elem ℓ K₁.exp ⊕ Elem ℓ K₂.exp → Mid St K₁ K₂
  | .inl a => (.inl (some ⟨ℓ, a⟩), s)
  | .inr b => (.inr (some ⟨ℓ, b⟩), s)

/-- The point of the link at an entry of the composite: its start is the start of the first
part. -/
def start (σ : Comp K₁ K₂ K) : K.Entry × St → Mid St K₁ K₂
  | (none, s) => (.inl none, s)
  | (some ⟨_, p⟩, s) => startAt s (σ.entry p)

/-- The link of two fragments along a composition of their interfaces: the loop of the
rounds. -/
def link (σ : Comp K₁ K₂ K) (F₁ : Fragment St E K₁) (F₂ : Fragment St E K₂) :
    Fragment St E K :=
  fun a r => Loop (round σ F₁ F₂) (start σ a) r

end Link

/-! ### The conditions of labels, and the rule of the link -/

section Sound

variable {St E A : Type}
variable (holds : A → St → Type) (specOf : L → A) (Stop : E → Type)

/-- The condition at an entry: the condition `P` at the start, and the condition of the label
at a binder. -/
def Pre (P : A) {K : Intf L} : K.Entry × St → Type
  | (none, s) => holds P s
  | (some ⟨ℓ, _⟩, s) => holds (specOf ℓ) s

/-- The condition at a response: the condition `Q` at the end, the condition of the label at a
reference, and `Stop` at a stop. -/
def Post (Q : A) {K : Intf L} : Response St E K → Type
  | .inl stop => Stop stop
  | .inr (none, s) => holds Q s
  | .inr (some ⟨ℓ, _⟩, s) => holds (specOf ℓ) s

/-- The evidence that a fragment has the conditions `P` and `Q`: each run from an entry with
its condition has a response with its condition. -/
abbrev Sound (P Q : A) {K : Intf L} (F : Fragment St E K) : Type :=
  (a : K.Entry × St) → (r : Response St E K) → Pre holds specOf P a → F a r →
    Post holds specOf Stop Q r

variable {K₁ K₂ K : Intf L}

/-- The condition at a point of a link: the condition at the entry of its part. -/
def MidPre (P R : A) : Mid St K₁ K₂ → Type
  | (.inl e, s) => Pre holds specOf P (e, s)
  | (.inr e, s) => Pre holds specOf R (e, s)

/-- The condition after one round of a link. -/
def RoundPost (P R Q : A) : Response St E K ⊕ Mid St K₁ K₂ → Type
  | .inl r => Post holds specOf Stop Q r
  | .inr m => MidPre holds specOf P R (K₁ := K₁) (K₂ := K₂) m

variable {holds specOf Stop}
variable {P R Q : A}

/-- The condition at the point of the link at a binder of the composite. -/
def startAtPre {ℓ : L} (s : St) (h : holds (specOf ℓ) s) :
    (x : Elem ℓ K₁.exp ⊕ Elem ℓ K₂.exp) → MidPre holds specOf P R (startAt s x)
  | .inl _ => h
  | .inr _ => h

/-- The condition at the point of the link at an entry of the composite. -/
def startPre (σ : Comp K₁ K₂ K) : (a : K.Entry × St) → Pre holds specOf P a →
    MidPre holds specOf P R (start σ a)
  | (none, _), h => h
  | (some ⟨_, p⟩, s), h => startAtPre s h (σ.entry p)

/-- The condition after the route of a reference of the first part. -/
def afterLeftAtPost {ℓ : L} (s : St) (h : holds (specOf ℓ) s) :
    (x : Elem ℓ K.imp ⊕ Elem ℓ K₂.exp) →
      RoundPost holds specOf Stop P R Q (afterLeftAt (E := E) (K₁ := K₁) s x)
  | .inl _ => h
  | .inr _ => h

/-- The condition after the route of a response of the first part. -/
def afterLeftPost (σ : Comp K₁ K₂ K) : (r : Response St E K₁) → Post holds specOf Stop R r →
    RoundPost holds specOf Stop P R Q (afterLeft σ r)
  | .inl _, h => h
  | .inr (none, _), h => h
  | .inr (some ⟨_, p⟩, s), h => afterLeftAtPost s h (σ.exitLeft p)

/-- The condition after the route of a reference of the second part. -/
def afterRightAtPost {ℓ : L} (s : St) (h : holds (specOf ℓ) s) :
    (x : Elem ℓ K.imp ⊕ Elem ℓ K₁.exp) →
      RoundPost holds specOf Stop P R Q (afterRightAt (E := E) (K₂ := K₂) s x)
  | .inl _ => h
  | .inr _ => h

/-- The condition after the route of a response of the second part. -/
def afterRightPost (σ : Comp K₁ K₂ K) : (r : Response St E K₂) → Post holds specOf Stop Q r →
    RoundPost holds specOf Stop P R Q (afterRight σ r)
  | .inl _, h => h
  | .inr (none, _), h => h
  | .inr (some ⟨_, p⟩, s), h => afterRightAtPost s h (σ.exitRight p)

/-- One round of a link keeps the conditions. -/
def roundPost (σ : Comp K₁ K₂ K) {F₁ : Fragment St E K₁} {F₂ : Fragment St E K₂}
    (h₁ : Sound holds specOf Stop P R F₁) (h₂ : Sound holds specOf Stop R Q F₂) :
    (m : Mid St K₁ K₂) → (x : Response St E K ⊕ Mid St K₁ K₂) → round σ F₁ F₂ m x →
      MidPre holds specOf P R m → RoundPost holds specOf Stop P R Q x
  | (.inl e, s), _, ⟨.inl r, run, same⟩, pre =>
    Identity.transport (RoundPost holds specOf Stop P R Q) same
      (afterLeftPost σ r (h₁ (e, s) r pre run))
  | (.inr e, s), _, ⟨.inr r, run, same⟩, pre =>
    Identity.transport (RoundPost holds specOf Stop P R Q) same
      (afterRightPost σ r (h₂ (e, s) r pre run))
  | (.inl _, _), _, ⟨.inr _, run, _⟩, _ => run.elim
  | (.inr _, _), _, ⟨.inl _, run, _⟩, _ => run.elim

/-- The rule of the link: the link of two fragments with their conditions has the conditions
of the composite, for each composition of the interfaces. -/
def Sound.link (σ : Comp K₁ K₂ K) {F₁ : Fragment St E K₁} {F₂ : Fragment St E K₂}
    (h₁ : Sound holds specOf Stop P R F₁) (h₂ : Sound holds specOf Stop R Q F₂) :
    Sound holds specOf Stop P Q (Fragment.link σ F₁ F₂) :=
  fun a _ pre run =>
    Loop.elim (R := fun m r => MidPre holds specOf P R m → Post holds specOf Stop Q r)
      (fun m r p inv => roundPost σ h₁ h₂ m (.inl r) p inv)
      (fun m m' _ p ih inv => ih (roundPost σ h₁ h₂ m (.inr m') p inv))
      run (startPre σ a pre)

/-- The runs to the end with the state of the entry have the conditions `P` and `Q` at an
interface with no binder, when `P` gives `Q`. -/
def Sound.toEnd (P Q : A) (e : PRSA.Emp K) (v : (s : St) → holds P s → holds Q s) :
    Sound holds specOf Stop P Q (Rel.graph (toEnd (E := E) (K := K)))
  | (none, s), _, pre, run => Identity.transport (Post holds specOf Stop Q) run (v s pre)
  | (some ⟨_, p⟩, _), _, _, _ => (Perm.noElem e.exp p).elim

end Sound

/-! ### The runs of a chain of points -/

section Chain

variable {St E : Type} {I : Type} {R : I → I → Intf L → Type}

/-- The runs of a chain of points: the link of its first point and the rest, along the
composition of the two interfaces. -/
def chain (pd : {i j : I} → {K : Intf L} → R i j K → Fragment St E K) :
    {i k : I} → {K : Intf L} → IStar R i k K → Fragment St E K
  | _, _, _, .nil _ => Rel.graph toEnd
  | _, _, _, .cons x σ b => link σ (pd x) (chain pd b)

variable {J : Type} {S : J → J → Intf L → Type}

/-- The runs of the image of a chain are the runs of the chain with the runs of the image of
each point. -/
def chainMap (f : I → J) (g : {i j : I} → {K : Intf L} → R i j K → S (f i) (f j) K)
    (pd : {i j : J} → {K : Intf L} → S i j K → Fragment St E K) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) →
      chain pd (IStar.map f g b) ≡ chain (fun x => pd (g x)) b
  | _, _, _, .nil _ => .refl
  | _, _, _, .cons x σ b => Identity.cong (link σ (pd (g x))) (chainMap f g pd b)

variable {A : Type} {holds : A → St → Type} {specOf : L → A} {Stop : E → Type}

/-- The rule of a chain whose indices have conditions: the runs of the chain have the
conditions of its two indices, from the evidence of each point. -/
def Sound.chain (cond : I → A) {pd : {i j : I} → {K : Intf L} → R i j K → Fragment St E K}
    (ps : {i j : I} → {K : Intf L} → (x : R i j K) →
      Sound holds specOf Stop (cond i) (cond j) (pd x)) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) →
      Sound holds specOf Stop (cond i) (cond k) (Fragment.chain pd b)
  | _, _, _, .nil e => Sound.toEnd (cond _) (cond _) e (fun _ h => h)
  | _, _, _, .cons x σ b => Sound.link σ (ps x) (Sound.chain cond ps b)

end Chain

end Fragment

/-! ### The search for a run -/

/-- A search for a run of a computation from each input. -/
abbrev Runner {X Y : Type} (F : Rel.{0, 0, 0} X Y) : Type := (a : X) → Option ((b : Y) × F a b)

namespace Runner

/-- The run of the graph of a function. -/
def graph {X Y : Type} (f : X → Y) : Runner (Rel.graph f) :=
  fun a => some ⟨f a, .refl⟩

/-- The search for a run of a loop with at most `n` rounds, from the search of its body. -/
def loop {X Y : Type} {F : Rel.{0, 0, 0} X (Y ⊕ X)} (run : Runner F) : Nat → Runner (Loop F)
  | 0, _ => none
  | n + 1, a =>
    match run a with
    | none => none
    | some ⟨.inl b, p⟩ => some ⟨b, .exit p⟩
    | some ⟨.inr a', p⟩ =>
      match loop run n a' with
      | none => none
      | some ⟨b, l⟩ => some ⟨b, .next p l⟩

variable {St E : Type} {K₁ K₂ K : Intf L}

/-- The search for one round of a link, from the searches of the two parts. -/
def round (σ : Comp K₁ K₂ K) {F₁ : Fragment St E K₁} {F₂ : Fragment St E K₂}
    (r₁ : Runner F₁) (r₂ : Runner F₂) : Runner (Fragment.round σ F₁ F₂)
  | (.inl e, s) =>
    match r₁ (e, s) with
    | none => none
    | some ⟨r, p⟩ => some ⟨Fragment.route σ (.inl r), .inl r, p, .refl⟩
  | (.inr e, s) =>
    match r₂ (e, s) with
    | none => none
    | some ⟨r, p⟩ => some ⟨Fragment.route σ (.inr r), .inr r, p, .refl⟩

/-- The search for a run of a link with at most `n` rounds. -/
def link (σ : Comp K₁ K₂ K) {F₁ : Fragment St E K₁} {F₂ : Fragment St E K₂}
    (r₁ : Runner F₁) (r₂ : Runner F₂) (n : Nat) : Runner (Fragment.link σ F₁ F₂) :=
  fun a => loop (round σ r₁ r₂) n (Fragment.start σ a)

variable {I : Type} {R : I → I → Intf L → Type}

/-- The search for a run of a chain of points with at most `n` rounds of each link. -/
def chain {pd : {i j : I} → {K : Intf L} → R i j K → Fragment St E K}
    (pr : {i j : I} → {K : Intf L} → (x : R i j K) → Runner (pd x)) (n : Nat) :
    {i k : I} → {K : Intf L} → (b : IStar R i k K) → Runner (Fragment.chain pd b)
  | _, _, _, .nil _ => graph Fragment.toEnd
  | _, _, _, .cons x σ b => link σ (pr x) (chain pr n b) n

end Runner

namespace Fragment

variable {St E A : Type} {holds : A → St → Type} {specOf : L → A} {Stop : E → Type}

/-- The condition of the response of the run that a search finds, and no condition when the
search finds no run.

`Found` is irreducible for the elaborator after `found`. The type of an application of `found`
has the search as an argument, and the elaborator reduces the type of each application as far
as its definitions unfold. With `Found` irreducible the elaborator does not run the search, and
the kernel runs it when it compares this type with the condition of a response
(`kernel_exact`). -/
def Found {K : Intf L} {F : Fragment St E K} (Q : A) (a : K.Entry × St) :
    Option ((r : Response St E K) × F a r) → Type
  | none => Unit
  | some x => Post holds specOf Stop Q x.1

/-- The evidence of the condition of the response at the run that a search finds, from the
evidence of the fragment. -/
def found {K : Intf L} {F : Fragment St E K} {P Q : A} (h : Sound holds specOf Stop P Q F)
    (run : Runner F) (a : K.Entry × St) (pre : Pre holds specOf P a) :
    Found (holds := holds) (specOf := specOf) (Stop := Stop) Q a (run a) :=
  Option.casesOn (motive := Found (holds := holds) (specOf := specOf) (Stop := Stop) Q a)
    (run a) () (fun x => h a x.1 pre x.2)

attribute [irreducible] Found

end Fragment

end Sonatina
