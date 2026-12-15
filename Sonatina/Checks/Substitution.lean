import Sonatina.Checks.Enclosing

/-! Check substitution at a two-level cut with both orientations. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Substitution

open Prelude Sonatina.Binding Sonatina.Checks.Enclosing PRSA PRSA.Poly
open scoped Prelude

def selection : whole.Position localGrade OpenBinding.root := .right (.left .here)

def extracted : selection.focus.2.original ≡ localTree := .refl

def reconstructed : selection.focus.1.plug localTree ≡ whole :=
  selection.focus.2.rebuild

def high : Context Body midGrade middle total closed :=
  .right (.pair _ _) far ancestorTree .here

def low : Context Body localGrade OpenBinding.root midGrade middle :=
  .left (.pair _ _) near .here siblingTree

def nested : selection.focus.1 ≡ high.compose low := .refl

def observations : Contextual.Tests (Tree Body total closed) Nat where
  Test := Input
  observe i d := observed d i

def pulled (i : Input) (d : Tree Body localGrade OpenBinding.root) :
    (observations.pull selection.focus.1.plug).observe i d ≡
      ((observations.pull high.plug).pull low.plug).observe i d :=
  high.pullCompose low observations i d

/-- Use the pass at the selected occurrence. Its two ancestors remain unchanged. -/
def change : whole.Rewrite := Tree.Pass.rotate.within selection

def refilled : change.term ≡ plug (Tree.Pass.rotate.run localTree).term :=
  selection.replaceTerm (Tree.Pass.rotate.run localTree)

def sameWord (j : Output) : word j ≡ wordAt change.term j :=
  match j with
  | .inl i => Identity.cong (fun s => s.2.1) (change.binders () i)
  | .inr i => i.ofNil

/-- Resolve the new wiring and read the binder from the new tree. -/
def lookup (i : Input) : word (f () i) ≡ wordAt change.term (change.term.route () i) :=
  (Identity.cong word (change.same.route () i)).trans (sameWord _)

def moved := change.transport request original

def verified (i : Input) :
    let old := run ((request.wire f).apply (caller i)) provider
    let new := run ((request.wire change.term.route).apply (caller i)) provider
    (⟨old.1, old.2, answer i⟩ : (u : Option Nat) × (n : Nat) × result i u n) ≡
      ⟨new.1, new.2, (moved.1.check (checked i)).run ok⟩ :=
  Lens.Lift.Above.run moved.2 ok (checked i)

def reuse (i : Input) : Verify (request.group f spec) (result i)
    ((request.wire change.term.route).apply (caller i)) :=
  change.verify request original (valid i)

def rejects (p : whole.Rewrite) (e : p.term ≡ swappedWhole) : Empty :=
  noLensLift (Identity.transport
    (fun t : Tree Body total closed => (request.wire t.route).Lift spec (request.group f spec))
    e (p.transport request original).1)

/-- An admission inspecting the syntax can distinguish the two trees. -/
def leftNested : {F : Frontier Unit} → {K : Interface Unit} → Tree Body F K → Type
  | _, _, .join _ _ (.join _ _ _ _) _ => Unit
  | _, _, .join _ _ (.leaf _) _ => Empty
  | _, _, .leaf _ => Empty

def syntaxSensitive (reuseShape :
    leftNested localTree → leftNested (Tree.Pass.rotate.run localTree).term) : Empty :=
  reuseShape ()

/-- A traversal can rotate a parent after rotating its child. Both the
edited sibling connection and the public-facing connection are exercised. -/
def traversal : Tree.Pass Body := Tree.Pass.rotate.bottomUp
def batch := (traversal.sequence traversal).run whole

def batchRoutes (i : Input) : f () i ≡ batch.term.route () i := batch.same.route () i

def allBodies : whole.leaves [] ≡ batch.term.leaves [] := batch.bodies []

/-- No port observation can detect this proposed change. -/
def silent (n : Nat) : Tree Body (.single closed) closed := .leaf n

def noPorts (x : Unit) (i : Tree.Source (.single closed) closed x) :
    (silent 0).route x i ≡ (silent 1).route x i :=
  Sum.elim (fun j => j.ofNil) (fun j => j.ofNil) i

def rejectSilent (p : (silent 0).Rewrite) (e : p.term ≡ silent 1) : Empty :=
  let h := (p.bodies []).trans (Identity.cong (fun t => t.leaves []) e)
  let first : List ((k : Interface Unit) × Body k) → Nat
    | [] => 0
    | l :: _ => l.2
  let impossible : (0 : Nat) ≡ 1 := Identity.cong first h
  Identity.transport (Nat.rec Unit (fun _ _ => Empty)) impossible ()

end Sonatina.Checks.Substitution
