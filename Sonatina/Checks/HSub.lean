import Sonatina.Dialects.WordArith

/-!
# Substitution at exact supports

The syntax equalities test the resulting term itself. Evaluating it would
miss redundant cuts, or a thinning that retains a dead input.
-/

set_option autoImplicit false
namespace Sonatina.Checks.Substitution
open Binding Sequent

theorem passive {L : Sig} {Γ Δ : Ctx L.Base} (d : Command L Γ Δ) :
    hsubC d (.identity Γ) = .full d := by cases d <;> rfl

private abbrev T : Ty Structural.Base := .one
private abbrev Pair := Ty.tensor T T
private abbrev C := Ctx Structural.Base
private abbrev Term := Command.onInputs Structural [T]

private def done : Term [] := .cut .unit .nil .covar
private def use : Term [T] := .cut .var (.left .nil) .covar
private def inputs : Producer Structural Pair [T,T] := .pair .var (.left (.right .nil)) .var

/-- The surviving field is selected by occurrence, even at equal types. -/
theorem projected :
    (Command.cut inputs (.left (.left .nil)) (.splitFst use)).reduce =
      ⟨[T], .keep (.skip .nil), [T], .keep .nil, use⟩ ∧
    (Command.cut inputs (.left (.left .nil)) (.splitSnd use)).reduce =
      ⟨[T], .skip (.keep .nil), [T], .keep .nil, use⟩ ∧
    (Command.cut inputs (.left (.left .nil)) (.drop done)).reduce =
      ⟨[], .skip (.skip .nil), [T], .keep .nil, done⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- A dead projection never demands that its sibling be a value. -/
theorem deadPrimitive :
    let W := Ty.base ()
    let L := WordArith.sig ()
    let p : Producer L W [W] := .prim .pred .var
    let use : Command L [W] [W] := .cut .var (.left .nil) .covar
    let w : Cover [W] [W] [W,W] := .left (.right .nil)
    (Command.cut (.pair .var w p) (.left (.left .nil)) (.splitFst use)).reduce =
      ⟨[W], .keep (.skip .nil), [W], .keep .nil, use⟩ ∧
    (Command.cut (.pair p w .var) (.left (.left .nil)) (.splitSnd use)).reduce =
      ⟨[W], .skip (.keep .nil), [W], .keep .nil, use⟩ :=
  ⟨rfl, rfl⟩

/-- Substitute through a partial binder. The second component and the
free variable are both live in the body. The first field stays absent. -/
theorem underSplit :
    let body : Term [T,T] := .cut inputs (.left (.left .nil)) (.drop done)
    let k : Consumer Structural Pair [T] [T] := .splitSnd body
    let result : Term [T] :=
      .cut (.pair .var (.left .nil) .unit) (.left .nil) (.drop done)
    hsubK k (.ofCut .unit .nil) = .full (.splitSnd result) := rfl

/-! Fixtures for the substitution probe. The first keeps all input and binder
occurrences live. The second rotates a fixed window of live variables. -/

private def alternate : (Γ : C) → (A : C) × (B : C) × Cover A B Γ
  | [] => ⟨[], [], .nil⟩
  | [x] => ⟨[x], [], .left .nil⟩
  | x :: y :: Γ =>
    let r := alternate Γ
    ⟨x :: r.1, y :: r.2.1, .left (.right r.2.2)⟩

private def spine : (Γ : C) → (A : Ty Structural.Base) × Producer Structural A Γ
  | [] => ⟨.one, .unit⟩
  | _ :: Γ =>
    let r := spine Γ
    ⟨_, .pair .var (.left (.allRight _)) r.2⟩

private def tuple : Nat → (Γ : C) → (A : Ty Structural.Base) × Producer Structural A Γ
  | 0, Γ => spine Γ
  | _ + 1, [] => ⟨.one, .unit⟩
  | _ + 1, [x] => ⟨x, .var⟩
  | n + 1, x :: y :: Γ =>
    let h := alternate (x :: y :: Γ)
    let l := tuple n h.1
    let r := tuple n h.2.1
    ⟨_, .pair l.2 h.2.2 r.2⟩

private def sink (Γ : C) : Term Γ :=
  .cut (tuple 64 Γ).2 (Cover.allRight Γ).flip (.drop done)

def inputsOf : Nat → C
  | 0 => []
  | n + 1 => T :: inputsOf n

def chain : Nat → (Γ : C) → Term Γ
  | 0, Γ => sink Γ
  | n + 1, Γ => .cut .unit (.allRight Γ) (.muTilde (chain n (T :: Γ)))

private def oldest : (w : Nat) → Cover [T] (inputsOf w) (T :: inputsOf w)
  | 0 => .left .nil
  | w + 1 => .right (oldest w)

private def rotate (w : Nat) : Nat → Term (T :: inputsOf w)
  | 0 => sink _
  | n + 1 => .cut .var (oldest w) (.muTilde (rotate w n))

def band (w n : Nat) : Term (inputsOf w) :=
  .cut .unit (.allRight _) (.muTilde (rotate w n))

end Sonatina.Checks.Substitution
