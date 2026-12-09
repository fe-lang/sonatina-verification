import Prelude.Container.Runtime
import Prelude.Relation
import Prelude.Separation

/-!
# The frame rule of specifications with a runtime

A specification of an interface with a runtime, where the runtime has a proof-relevant
separation algebra, has a frame for each condition `F` of the runtime. `t.frame F` is the
specification `t ∗ F`: a witness of its precondition is a composition of the runtime of the
call into a part with the precondition of `t` and a part with `F`. Its postcondition is the
postcondition of `t` for that witness at a part of the next runtime that composes with the
same frame part. The postcondition is a function of the witness of the precondition, so the
frame part and its evidence of `F` stay, and no condition on the frame is stated again.

The frame rule has three forms.

* `FreeDep.frame`: the evidence of a computation from a part of the runtime gives its evidence
  for `t ∗ F` from each composition of that part with a frame. The calls are assumptions of the
  evidence, so this form has no condition on a machine.
* `ImplDep.frame`: a verified implementation with a runtime is a verified implementation
  between the two specifications with the frame.
* `Evidence.frame`: a local machine with the evidence of `t` has the evidence of `t ∗ F`. A
  machine is local when its response on a part gives its response on each composition of that
  part with a frame: a returned value is the same value with a composition of the next part
  and the frame, and a stop is the same stop. A stop in a class `Bad` on the part has no
  condition on the whole: this is the stop of a call on a part that does not own what the call
  needs. The run of a computation on a local machine has the same relation of its two results
  (`Machine.Local.run`), so the machine of an implementation on a local machine is local
  (`Machine.Local.impl`).

A loop has the same rule. For a body that is local, a run of the loop from a part of the
runtime is a run from each composition of that part with a frame, and the part of the last
runtime composes with the frame (`Loop.frame`). The recursion is on the run.

The conditions of a frame are at `Type`, the level of the conditions of `PRSA.Star`.

## References

P. O'Hearn, J. Reynolds, H. Yang, "Local Reasoning about Programs that Alter Data Structures",
CSL 2001, for the frame rule and locality. C. Calcagno, P. O'Hearn, H. Yang, "Local Action and
Abstract Separation Logic", LICS 2007, for local actions on a separation algebra. A. Rouvoet,
R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels", POPL 2021, §4,
for the proof-relevant algebra and its conjunction. C.B. Aberlé, "Compositional Program
Verification with Polynomial Functors in Dependent Type Theory", arXiv:2604.01303, 2026, for the
specifications and the evidence that the rule moves. -/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' e u v w

namespace Prelude.Container

open PRSA (Sep Star)

section Frame

variable {C : Container.{s, p}} {D : Container.{s', p'}} {R : Type} [PRSA R] {E : Type e}
  {α : Type u}

/-- The condition at a result on the whole runtime, for the frame part `s₂`. A stop keeps its
condition. A returned value has a part of the last runtime that composes with `s₂`, with the
condition at that part. -/
def Framed {β : Type u} (Q : E ⊕ (β × R) → Type) (s₂ : R) : E ⊕ (β × R) → Type
  | .inl stopped => Q (.inl stopped)
  | .inr y => (s₁' : R) × Sep s₁' s₂ y.2 × Q (.inr (y.1, s₁'))

/-- `t ∗ F`. A call has a composition of its runtime into a part with the precondition of `t`
and a part with `F`. The postcondition is the postcondition of `t` for that witness, with the
frame part of the witness. -/
def DepPoly.frame (t : DepPoly (C.runtime R E)) (F : R → Type) : DepPoly (C.runtime R E) where
  Pre a := Star (fun s₁ => t.Pre (a.1, s₁)) F a.2
  Post a pre := Framed (t.Post (a.1, pre.left) pre.px) pre.right

/-- The frame rule of computations: the evidence from a part of the runtime gives the evidence
from each runtime that is a composition of that part and a frame with `F`. -/
def FreeDep.frame {t : DepPoly (C.runtime R E)} {F : R → Type} {Q : E ⊕ (α × R) → Type} :
    (x : Free C α) → {s₁ s₂ s : R} → Sep s₁ s₂ s → F s₂ →
      FreeDep t Q (x.thread s₁) → FreeDep (t.frame F) (Framed Q s₂) (x.thread s)
  | .pure _, _, _, _, σ, _, h => .pure ⟨_, σ, h.result⟩
  | .request a k, _, _, s, σ, f, h =>
      FreeDep.request (r := t.frame F) (shape := (a, s))
        (next := Sum.elim (fun stopped => .pure (.inl stopped))
          (fun next => (k next.1).thread next.2))
        { px := h.parts.1, sep := σ, qx := f }
        fun b =>
          match b with
          | .inl stopped => fun post => .pure (h.parts.2 (.inl stopped) post).result
          | .inr next => fun post =>
              FreeDep.frame (k next.1) post.2.1 f (h.parts.2 (.inr (next.1, post.1)) post.2.2)

/-- The frame rule of implementations with a runtime: a verified implementation is a verified
implementation between the two specifications with the frame. -/
def ImplDep.frame {r : DepPoly (C.runtime R E)} {t : DepPoly (D.runtime R E)} {g : Impl C D}
    (F : R → Type) (gg : ImplDep r t g.thread) : ImplDep (r.frame F) (t.frame F) g.thread :=
  fun a pre => FreeDep.frame (g a.1) pre.sep pre.qx (gg (a.1, pre.left) pre.px)

/-- The relation of the response on a part to the response on the whole, for the frame part
`s₂`. A returned value on the part is the same value on the whole, with a composition of the
next part and `s₂`. A stop on the part is the same stop on the whole, or it is in `Bad`. -/
def LocalAt {β : Type u} (Bad : E → Type) (s₂ : R) : E ⊕ (β × R) → E ⊕ (β × R) → Type (max e u)
  | .inl stopped, big => Bad stopped ⊕ (big ≡ .inl stopped)
  | .inr y, big => (s' : R) × Sep y.2 s₂ s' × (big ≡ .inr (y.1, s'))

/-- A local machine: at each composition of a part and a frame, the response on the part gives
the response on the whole. -/
def Machine.Local (m : Machine C R E) (Bad : E → Type) : Type (max s p e) :=
  {s₁ s₂ s : R} → Sep s₁ s₂ s → (a : C.Shape) → LocalAt Bad s₂ (m (a, s₁)) (m (a, s))

namespace Machine.Local

variable {m : Machine C R E} {Bad : E → Type} {β : Type v}

/-- The rest of a run keeps the relation of the two responses. -/
def resume {f : β → Free C α}
    (rest : {s₁ s₂ s : R} → Sep s₁ s₂ s → (b : β) →
      LocalAt Bad s₂ (m.run (f b) s₁) (m.run (f b) s))
    {s₂ : R} :
    (small big : E ⊕ (β × R)) → LocalAt Bad s₂ small big →
      LocalAt Bad s₂ ((Free.resume f small).run m) ((Free.resume f big).run m)
  | .inl _, _, .inl bad => .inl bad
  | .inl _, _, .inr same => .inr (Identity.cong (fun out => (Free.resume f out).run m) same)
  | .inr y, _, ⟨_, σ', same⟩ =>
      Identity.transport
        (fun out => LocalAt Bad s₂ (m.run (f y.1) y.2) ((Free.resume f out).run m)) same.symm
        (rest σ' y.1)

/-- The run of a computation on a local machine: the result on a part gives the result on each
composition of that part with a frame. -/
def run (loc : m.Local Bad) : (x : Free C α) → {s₁ s₂ s : R} → Sep s₁ s₂ s →
    LocalAt Bad s₂ (m.run x s₁) (m.run x s)
  | .pure _, _, _, s, σ => ⟨s, σ, .refl⟩
  | .request a k, s₁, _, s, σ =>
      resume (f := k) (fun τ b => run loc (k b) τ) (m (a, s₁)) (m (a, s)) (loc σ a)

/-- The machine of an implementation on a local machine is local. -/
def impl {G : Container.{s', p'}} (loc : m.Local Bad) (g : Impl G C) : (m.impl g).Local Bad :=
  fun σ a => run loc (g a) σ

end Machine.Local

/-- The condition on the whole, from the condition on the part and the relation of the two
responses. No stop of `Bad` has the condition. -/
def Framed.ofLocal {β : Type u} {Bad : E → Type} {Q : E ⊕ (β × R) → Type} {s₂ : R}
    (safe : (stopped : E) → Q (.inl stopped) → Bad stopped → Empty) :
    (small big : E ⊕ (β × R)) → Q small → LocalAt Bad s₂ small big → Framed Q s₂ big
  | .inl stopped, _, q, .inl bad => (safe stopped q bad).elim
  | .inl _, _, q, .inr same => Identity.transport (Framed Q s₂) same.symm q
  | .inr y, _, q, ⟨_, σ', same⟩ => Identity.transport (Framed Q s₂) same.symm ⟨y.2, σ', q⟩

/-- The frame rule of machines: a local machine with the evidence of `t` has the evidence of
`t ∗ F`, when no postcondition of `t` holds at a stop of `Bad`. -/
def Evidence.frame {t : DepPoly (C.runtime R E)} {m : Machine C R E} {Bad : E → Type}
    (F : R → Type) (loc : m.Local Bad)
    (safe : (a : (C.runtime R E).Shape) → (pre : t.Pre a) → (stopped : E) →
      t.Post a pre (.inl stopped) → Bad stopped → Empty)
    (ev : Evidence t m) : Evidence (t.frame F) m :=
  fun a pre =>
    Framed.ofLocal (safe (a.1, pre.left) pre.px) (m (a.1, pre.left)) (m a)
      (ev (a.1, pre.left) pre.px) (loc pre.sep a.1)

end Frame

/-! ### The frame rule of a loop -/

section LoopFrame

variable {R : Type} [PRSA R] {A B : Type}

/-- The relation of the result of one round on a part to its result on the whole, for the
frame part `s₂`: the same exit value or the same next input, and a composition of the part of
the next runtime with `s₂`. -/
def RoundFramed (s₂ : R) : (B × R) ⊕ (A × R) → (B × R) ⊕ (A × R) → Type
  | .inl y₁, .inl y => (y₁.1 ≡ y.1) × Sep y₁.2 s₂ y.2
  | .inr x₁, .inr x => (x₁.1 ≡ x.1) × Sep x₁.2 s₂ x.2
  | .inl _, .inr _ => Empty
  | .inr _, .inl _ => Empty

/-- A local body, for the frame part `s₂`: a round on a part of the runtime is a round on each
composition of that part with `s₂`. -/
def Rel.LocalBody (G : Rel.{0, 0, w} (A × R) ((B × R) ⊕ (A × R))) (s₂ : R) : Type w :=
  {s₁ s : R} → Sep s₁ s₂ s → (a : A) → (out₁ : (B × R) ⊕ (A × R)) → G (a, s₁) out₁ →
    (out : (B × R) ⊕ (A × R)) × G (a, s) out × RoundFramed s₂ out₁ out

/-- The runs of a loop on the whole runtime, for the frame part `s₂` and an input and a result
on a part: from each composition of the first part with `s₂`, a run of the loop to the same
value, and a composition of the last part with `s₂`. -/
def Loop.Framed (G : Rel.{0, 0, w} (A × R) ((B × R) ⊕ (A × R))) (s₂ : R) (x : A × R) (y : B × R) :
    Type w :=
  {s : R} → Sep x.2 s₂ s → (s' : R) × Loop G (x.1, s) (y.1, s') × Sep y.2 s₂ s'

/-- The exit round on the whole runtime. -/
def Loop.Framed.exit {G : Rel.{0, 0, w} (A × R) ((B × R) ⊕ (A × R))} {s₂ : R} {x : A × R}
    {y : B × R} {s : R} :
    (out : (B × R) ⊕ (A × R)) → G (x.1, s) out → RoundFramed s₂ (.inl y) out →
      (s' : R) × Loop G (x.1, s) (y.1, s') × Sep y.2 s₂ s'
  | .inl y', g, fo =>
      ⟨y'.2, .exit (Identity.transport (fun b => G (x.1, s) (.inl (b, y'.2))) fo.1.symm g), fo.2⟩
  | .inr _, _, fo => fo.elim

/-- The next round on the whole runtime, and the rest of the loop. -/
def Loop.Framed.next {G : Rel.{0, 0, w} (A × R) ((B × R) ⊕ (A × R))} {s₂ : R} {x x' : A × R}
    {y : B × R} (rest : Loop.Framed G s₂ x' y) {s : R} :
    (out : (B × R) ⊕ (A × R)) → G (x.1, s) out → RoundFramed s₂ (.inr x') out →
      (s' : R) × Loop G (x.1, s) (y.1, s') × Sep y.2 s₂ s'
  | .inl _, _, fo => fo.elim
  | .inr x'', g, fo =>
      let tail := rest fo.2
      ⟨tail.1,
        .next g (Identity.transport (fun a => Loop G (a, x''.2) (y.1, tail.1)) fo.1 tail.2.1),
        tail.2.2⟩

/-- The frame rule of a loop: a run of the loop of a local body from a part of the runtime is a
run from each composition of that part with the frame, and the part of the last runtime
composes with the frame. -/
def Loop.frame {G : Rel.{0, 0, w} (A × R) ((B × R) ⊕ (A × R))} {s₂ : R} (loc : Rel.LocalBody G s₂)
    {x : A × R} {y : B × R} (run : Loop G x y) : Loop.Framed G s₂ x y :=
  Loop.elim (R := Loop.Framed G s₂)
    (fun x y p {_} σ =>
      let big := loc σ x.1 (.inl y) p
      Loop.Framed.exit big.1 big.2.1 big.2.2)
    (fun x x' _ p rest {_} σ =>
      let big := loc σ x.1 (.inr x') p
      Loop.Framed.next rest big.1 big.2.1 big.2.2)
    run

end LoopFrame

end Prelude.Container
