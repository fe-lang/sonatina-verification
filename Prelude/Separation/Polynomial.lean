import Prelude.Separation
import Prelude.Container.Section

/-!
# One interaction over a proof-relevant separation algebra

A dependent polynomial over resource indices describes commands and responses.
Expanding it with an issue split and a resumption split gives the polynomial
whose action implements the impure layer of a command tree.

A. J. Rouvoet, Correct by Construction Language Implementations, TU Delft, 2021,
pp. 95–96, Fig. 4.8 gives the command rule. C. B. Aberlé, Compositional Program
Verification with Polynomial Functors in Dependent Type Theory, arXiv:2604.01303v1
(2026), §5.1 and p. 25, gives the dependent action. The derivation over resources
is in docs/notes/resource-polynomials.md.
-/

set_option autoImplicit false
set_option genInjectivity false

universe r c b x y p q v w

namespace Prelude.PRSA

/-- The input and output indices can differ. -/
abbrev indices (R : Type r) : Container := ⟨R, fun _ => R⟩

/-- At the sent index the fibre is a command. At the received index the
fibre over that command is its response. -/
abbrev Poly (R : Type r) := Container.DepPoly.{r,r,c,b} (indices R)

namespace Poly

variable {R : Type r} (P : Poly.{r,c,b} R)

/-- A local contract sees only the command and the resources it exchanges. -/
abbrev Contract := (a : R) → Container.DepPoly.{_,_,p,q} (P.atIndex a)

abbrev Cmd := P.Pre
abbrev Resp {a : R} (cmd : P.Cmd a) := P.Post a cmd

variable [PRSA R]

/-- The impure layer of a command tree with continuation results in X. -/
abbrev Step (X : R → Type x) (t : R) :=
  Conj P.Cmd (fun cmd => Wand (P.Resp cmd) X) t

structure Issue (t : R) where
  {sent : R}
  {frame : R}
  cmd : P.Cmd sent
  split : Sep sent frame t

/-- A response must actually combine with the retained frame. -/
structure Reply {t : R} (s : P.Issue t) (u : R) where
  {received : R}
  split : Sep s.frame received u
  value : P.Resp s.cmd received

/-- The caller observes the issue at its initial index and the reply at
its resumption index. Both compositions are part of the interaction. -/
abbrev expanded : Poly R := ⟨P.Issue, fun _ => P.Reply⟩

abbrev signature (t : R) := P.expanded.atIndex t

abbrev Layer (X : R → Type x) (t : R) := P.expanded.act t X

/-- Currying the return split and response gives the separating implication. -/
def expose (X : R → Type x) (t : R) : Iso (P.Step X t) (P.Layer X t) where
  to m := ⟨⟨m.px, m.sep⟩, fun _ d => m.qx d.split d.value⟩
  inv z := ⟨z.1.cmd, z.1.split, fun {_ u} σ y => z.2 u ⟨σ, y⟩⟩
  invTo _ := .refl
  toInv _ := .refl

section
variable {X : R → Type x} {Y : R → Type y} {t : R} (g : (u : R) → X u → Y u)

def mapStep (m : P.Step X t) : P.Step Y t :=
  { px := m.px, sep := m.sep, qx := fun e v => g _ (m.qx e v) }

def mapLayer (z : P.Layer X t) : P.Layer Y t :=
  ⟨z.1, fun u d => g u (z.2 u d)⟩

def natural (m : P.Step X t) :
    (P.expose Y t).to (P.mapStep g m) ≡ P.mapLayer g ((P.expose X t).to m) := .refl
end

/-- A contract on the expanded interface can inspect both splits. -/
abbrev Spec := Contract.{r,_,_,p,q} P.expanded

variable {P}

/-- A local specification holds in every compatible frame. -/
def Contract.framed (A : Contract P) : P.Spec := fun _ =>
  { Pre := fun s => (A s.sent).Pre s.cmd
    Post := fun s h d => (A s.sent).Post s.cmd h ⟨d.2.received, d.2.value⟩ }

variable (S : P.Spec) {X : R → Type x} (D : (u : R) → X u → Type v) {t : R}

/-- The dependent action on the actual issue and continuation. -/
abbrev Check (m : P.Step X t) :=
  (S t).act ⟨m.px, m.sep⟩ (fun d => D d.1 (m.qx d.2.split d.2.value))

/-- At the retained resource the continuation must accept each reply
with the postcondition for the chosen admission. -/
def Verify (m : P.Step X t) :=
  (h : (S t).Pre ⟨m.px, m.sep⟩) ×
    DWand.At m.right (P.Resp m.px) (fun {_ u} σ y =>
      (S t).Post ⟨m.px, m.sep⟩ h ⟨u, σ, y⟩ → D u (m.qx σ y))

def verifyIso (m : P.Step X t) : Iso (Verify S D m) (Check S D m) where
  to w := ⟨w.1, fun d => w.2 d.2.split d.2.value⟩
  inv w := ⟨w.1, fun e y => w.2 ⟨_, e, y⟩⟩
  invTo _ := .refl
  toInv _ := .refl

/-- Execute one interaction with a total returning provider. -/
def run (m : P.Step X t) (p : Container.Section (P.signature t)) : (u : R) × X u :=
  let d := p ⟨m.px, m.sep⟩
  ⟨d.1, m.qx d.2.split d.2.value⟩

variable {S D}

def Check.run {m : P.Step X t} {p : Container.Section (P.signature t)}
    (w : Check S D m) (ok : Container.Evidence (S t) p) :
    D (Poly.run m p).1 (Poly.run m p).2 :=
  w.2 _ (ok _ w.1)

variable {a f : R} {Y : R → Type y}

/-- Carry the continuation's resource alongside the step's own retained
resource. On return the outer split feeds k and the inner one feeds m. -/
def Step.under (m : P.Step X a) (σ : Sep a f t) (k : Wand X Y f) : P.Step Y t :=
  let issue := assoc m.sep σ
  ⟨m.px, issue.2.1, fun j reply =>
    let resume := assoc (comm issue.2.2) j
    k resume.2.1 (m.qx resume.2.2 reply)⟩

/-- A local contract keeps its admission when the continuation is added.
The continuation's proof acts on the very split received by its code. -/
def Verify.under {A : Contract P} {E : (u : R) → Y u → Type w}
    {m : P.Step X a} (h : Verify A.framed D m) (σ : Sep a f t) {k : Wand X Y f}
    (ok : DWand.At f X (fun {_ u} j x => D _ x → E u (k j x))) :
    Verify A.framed E (m.under σ k) :=
  ⟨h.1, fun j reply post =>
    let resume := assoc (comm (assoc m.sep σ).2.2) j
    ok resume.2.1 _ (h.2 resume.2.2 reply post)⟩

end Poly
end Prelude.PRSA
