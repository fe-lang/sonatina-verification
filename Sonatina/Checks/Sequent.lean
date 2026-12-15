import Sonatina.Sequent

/-!
# Tensor cut reduction with repeated types

Only the two split witnesses identify the operands of each pair.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v o a b

namespace Sonatina.Checks

open Prelude Sonatina.Sequent Sonatina.Binding
open scoped Prelude

local infixr:65 " ∗ " => PRSA.Star

variable {Atom : Type u} {A : Ty Atom}
variable (V : Atom → Type v) (O : Type o)

open Port Sub

-- Congruence at one occurrence lets the checks reduce a split in stages.
private def divideLeft {x : Port Atom} {Γ Δ Θ X Y Z : Ctx Atom}
    (p : Term x X) (z : Split X Y Z) (w : Split Γ Δ Θ)
    {s : Sub Θ Y} {r : (Sub Γ ∗ Sub Δ) Y} (e : divide w s ≡ r) :
    divide (.left (x := x) w) (Ω := Z) ⟨p, z, s⟩ ≡
      PRSA.Star.assocLeft (P := Term x) ⟨p, z, r⟩ :=
  Identity.cong (fun d => PRSA.Star.assocLeft (P := Term x) (Q := Sub Γ) (R := Sub Δ)
    ⟨p, z, d⟩) e

private def divideRight {x : Port Atom} {Γ Δ Θ X Y Z : Ctx Atom}
    (p : Term x X) (z : Split X Y Z) (w : Split Γ Δ Θ)
    {s : Sub Θ Y} {r : (Sub Γ ∗ Sub Δ) Y} (e : divide w s ≡ r) :
    divide (.right (x := x) w) (Ω := Z) ⟨p, z, s⟩ ≡
      (PRSA.Star.assocLeft (P := Term x) ⟨p, z, r.comm⟩).comm :=
  Identity.cong (fun d : (Sub Γ ∗ Sub Δ) Y => (PRSA.Star.assocLeft (P := Term x)
    (Q := Sub Δ) (R := Sub Γ) ⟨p, z, d.comm⟩).comm) e

/-! ## Two occurrences of the same type

In ⟨(x,y) | split (u,v).⟨(v,u) | κ⟩⟩ only the split witnesses
distinguish x from y and u from v. Swapping both pairs cancels.
-/
namespace Exchange

abbrev Inputs (A : Ty Atom) := [prd A, prd A, cns (.tensor A A)]

abbrev Order (A : Ty Atom) := Split [prd A] [prd A] [prd A, prd A]

def first (A : Ty Atom) : Order A := .left (.right .nil)
def second (A : Ty Atom) : Order A := .right (.left .nil)

def connect (A : Ty Atom) : Split [prd A, prd A] [cns (.tensor A A)] (Inputs A) :=
  .left (.left (.right .nil))

def send (s : Order A) : Command (Inputs A) :=
  .cut (.pair .var s .var) (connect A) .covar

def program (w s : Order A) : Command (Inputs A) :=
  .cut (.pair .var w .var) (connect A) (.split (send s))

private def two (w : Order A) : Sub [prd A, prd A] [prd A, prd A] :=
  ⟨Producer.var, w, Sub.identity [prd A]⟩

private def oneLeft : Sub.divide (Split.left .nil) (Sub.identity [prd A]) ≡
    ⟨Sub.identity [prd A], .left .nil, Sub.identity []⟩ := .refl

private def swapVars : Sub.divide (second A) (two (first A)) ≡
    ⟨Sub.identity [prd A], second A, Sub.identity [prd A]⟩ :=
  (divideRight (x := prd A) Producer.var (first A) (.left .nil)
    (oneLeft (A := A))).trans .refl

private def cancelVars : Sub.divide (second A) (two (second A)) ≡
    ⟨Sub.identity [prd A], first A, Sub.identity [prd A]⟩ :=
  (divideRight (x := prd A) Producer.var (second A) (.left .nil)
    (oneLeft (A := A))).trans .refl

private def inner :
    Sub.divide (Split.left (.right .nil)) (Sub.identity [prd A, cns (.tensor A A)]) ≡
      ⟨Sub.identity [prd A], .left (.right .nil), Sub.identity [cns (.tensor A A)]⟩ :=
  (divideLeft (x := prd A) Producer.var (.left (.right .nil)) (.right .nil)
    (show Sub.divide (Split.right .nil) (Sub.identity [cns (.tensor A A)]) ≡
      ⟨Sub.identity [], .right .nil, Sub.identity [cns (.tensor A A)]⟩ from .refl)).trans .refl

private def env (w : Order A) : Sub (Inputs A) (Inputs A) :=
  let parts : ((Producer A ∗ Producer A) ∗ Sub [cns (.tensor A A)]) (Inputs A) :=
    ⟨⟨.var, w, .var⟩, connect A, Sub.identity _⟩
  parts.assoc

private def outsideFirst : Sub.divide (connect A) (env (first A)) ≡
    ⟨two (first A), connect A, Sub.identity [cns (.tensor A A)]⟩ :=
  (divideLeft (x := prd A) Producer.var (.left (.right (.right .nil)))
    (.left (.right .nil)) (inner (A := A))).trans .refl

private def outsideSecond : Sub.divide (connect A) (env (second A)) ≡
    ⟨two (second A), connect A, Sub.identity [cns (.tensor A A)]⟩ :=
  (divideLeft (x := prd A) Producer.var (.right (.left (.right .nil)))
    (.left (.right .nil)) (inner (A := A))).trans .refl

private def composed (s r : Order A)
    (outer : Sub.divide (connect A) (env s) ≡
      ⟨two s, connect A, Sub.identity [cns (.tensor A A)]⟩)
    (fields : Sub.divide (second A) (two s) ≡
      ⟨Sub.identity [prd A], r, Sub.identity [prd A]⟩) :
    (program s (second A)).reduce ≡ send r :=
  let inside := fun d : (Sub [prd A] ∗ Sub [prd A]) [prd A, prd A] =>
    pair (A := A) (B := A) ⟨Producer.var.subst d.px, d.sep, Producer.var.subst d.qx⟩
  let applyCut := fun d : (Sub [prd A, prd A] ∗ Sub [cns (.tensor A A)]) (Inputs A) =>
    Command.cut ((Producer.pair .var (second A) .var).subst d.px) d.sep (Consumer.covar.subst d.qx)
  (Identity.cong applyCut outer).trans
    (Identity.cong (fun p => Command.cut p (connect A) (.covar (A := .tensor A A)))
      (Identity.cong inside fields))

def once : (program (first A) (second A)).reduce ≡ send (second A) :=
  composed _ _ outsideFirst swapVars

def twice : (program (second A) (second A)).reduce ≡ send (first A) :=
  composed _ _ outsideSecond cancelVars

def onceSound (ρ : Env V O (Inputs A)) :
    (program (first A) (second A)).run V O ρ ≡ (program (first A) (second A)).reduce.run V O ρ :=
  (Identity.cong (fun c => Command.run V O c ρ) once).symm

def twiceSound (ρ : Env V O (Inputs A)) :
    (program (second A) (second A)).run V O ρ ≡ (program (second A) (second A)).reduce.run V O ρ :=
  (Identity.cong (fun c => Command.run V O c ρ) twice).symm

open Container

/-- Keep the same admission and transport its dependent postcondition. -/
def preserve (S : DepPoly.{max v o, o, a, b} (interaction V O (Inputs A)))
    (good : Evidence S ((program (first A) (second A)).run V O)) :
    Evidence S ((program (first A) (second A)).reduce.run V O) :=
  Evidence.reindex (onceSound V O) good

abbrev word : Ty Unit := .atom ()
abbrev values (_ : Unit) := Nat
def sample : Env values Nat (Inputs word) := ⟨⟨(0 : Nat)⟩, ⟨(7 : Nat)⟩, Prod.fst, ⟨⟩⟩

def wrongOrder (h : (program (first word) (second word)).reduce.run values Nat sample ≡
    (send (first word)).run values Nat sample) : Empty :=
  let e : (7 : Nat) ≡ 0 := (onceSound values Nat sample).trans h
  Nat.noConfusion e.toEq

end Exchange

/-- Activation on both sides of a cut. The producer binds a continuation
and the consumer binds a value. Both original occurrences reach the result. -/
def activated (A : Ty Atom) : Command [prd A, cns A] :=
  .cut (.mu (.cut .var (.right (.left .nil)) .covar)) (.left (.right .nil))
    (.muTilde (.cut .var (.left (.right .nil)) .covar))

def activatedRun (x : Val V A) (k : Val V A → O) :
    (activated A).run V O ⟨⟨x⟩, k, ⟨⟩⟩ ≡ k x := .refl

end Sonatina.Checks
