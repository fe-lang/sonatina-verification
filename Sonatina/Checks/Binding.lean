import Sonatina.Binding

/-! Contraction, re-export and an inconsistent use of a permutation. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Binding

open Prelude Prelude.PRSA Prelude.PRSA.Poly Sonatina.Binding
open scoped Prelude

universe u

/-- One entry remains visible, one is used and re-exported, one is hidden. -/
def mixed {S : Type u} (x y z : S) : Cover [x,y] [y,z] [x,y,z] [x,y,z] :=
  ⟨.ordered (.left (.both (.right .nil))), .refl _⟩

def sharedEntry {S : Type u} (x y z : S) :
    let tree := (mixed x y z).reexport (.refl _)
    tree.resolve y (.inl (.there .here)) ≡ tree.resolve y (.inr .here) := .refl

abbrev labels := [(), ()]
abbrev Caller := Site labels labels ()
def swap : Elem.Same labels labels := .swap () () []

/-- Both entries have identical signatures. -/
def cover : Cover labels labels labels labels :=
  ⟨.ordered (.both (.both .nil)), swap⟩

/-- Permute A's residual imports and the matching at the next join.
These permutations cancel for A. Only the second acts on B. -/
def left : Contracted labels labels labels labels :=
  let t := cover.contract
  let w := t.inner.bindRight
  let v := t.outer.bindRight
  let reindex := { w with imports := w.imports.renameOut swap }
  { inner := { t.inner with bindRight := reindex }
    outer := { t.outer with bindRight := { v with imports := v.imports.renameOut swap } } }

abbrev right := left.reassociate swap
def consistent : SameRoute left right := left.preserves swap

def sameOffset (i : Caller) :
    (left.resolve () i).toFin.val ≡ (right.resolve () i).toFin.val :=
  consistent.address (Addr := fun _ => Nat) (fun _ j => j.toFin.val) () i

/-- The inner join still re-exports in the new order. The outer join uses
the original order. All interfaces agree with the correct derivation. -/
def wrong : Reexported labels labels labels labels :=
  { right with outer := .hide (.refl _) }

def redirect (h : SameRoute left wrong) : Empty :=
  Identity.transport Elem.IsHere (h () (.inl .here)).symm ()

abbrev call : Protocol (Option Nat) Unit where
  payload := { Cmd := fun r => Nat × (r ≡ none), Resp := fun _ r => Nat × (r ≡ none) }
  sig _ := ()

abbrev source := call.ports (Site labels labels)
abbrev target := call.ports (fun x => Elem x labels)
abbrev frame := some 9

/-- The provider sees just the selected entry and the payload. -/
def answer : Container.Section (target.signature frame) := fun s =>
  ⟨frame, comm s.split, s.cmd.1.1 + s.cmd.2.toFin.val, s.cmd.1.2⟩

def jump (i : Caller) : source.Step (fun _ => Nat) frame :=
  { left := none, right := frame, px := ⟨(40, .refl), i⟩, sep := .refl
    qx := fun _ response => response.1 + 9 }

def observe (tree : Reexported labels labels labels labels) (i : Caller) : Nat :=
  (run ((call.wire tree.resolve).apply (jump i)) answer).2

def firstA : observe right (.inl .here) ≡ 50 := .refl
def firstB : observe right (.inr .here) ≡ 49 := .refl
def secondB : observe right (.inr (.there .here)) ≡ 50 := .refl
def secondA : observe right (.inl (.there .here)) ≡ 49 := .refl
def wrongA : observe wrong (.inl .here) ≡ 49 := .refl
def unchangedB : observe wrong (.inr (.there .here)) ≡ 50 := .refl

/-- Each caller can require evidence of a different type for the same response. -/
def Receipt : Caller → Type := Sum.elim (fun _ => Unit) (fun _ => Bool)

def issueReceipt : (i : Caller) → Receipt i
  | .inl _ => ()
  | .inr _ => true

def offset (i : Caller) := (left.resolve () i).toFin.val

abbrev requires : source.Spec := fun t =>
  { Pre := fun s => (n : Nat) × (s.cmd.1.1 ≡ n)
    Post := fun s h d =>
      (d.1 ≡ t) × (d.2.value.1 ≡ h.1 + offset s.cmd.2) × Receipt s.cmd.2 }

def provider : Container.Evidence (call.group left.resolve requires frame) answer :=
  fun _ h =>
    ⟨.refl, Identity.cong₂ (fun n (j : Elem () labels) => n + j.toFin.val)
      h.2.2.2 h.2.1.symm, issueReceipt h.1⟩

def result (i : Caller) (u : Option Nat) (y : Nat) :=
  (u ≡ frame) × (y ≡ 40 + offset i + 9) × Receipt i

def valid (i : Caller) : Verify requires (result i) (jump i) :=
  ⟨⟨40, .refl⟩, fun _ _ post => ⟨post.1, Identity.cong (· + 9) post.2.1, post.2.2⟩⟩

def checked (i : Caller) := (verifyIso requires (result i) (jump i)).to (valid i)
def original := call.admit left.resolve left.resolve requires (fun _ _ => .refl)
def changed := call.admit left.resolve right.resolve requires consistent

def verifiedRun (i : Caller) :
    let a := run ((call.wire left.resolve).apply (jump i)) answer
    let b := run ((call.wire right.resolve).apply (jump i)) answer
    (⟨a.1, a.2, (original.check (checked i)).run provider⟩ :
      (u : Option Nat) × (y : Nat) × result i u y) ≡
      ⟨b.1, b.2, (changed.check (checked i)).run provider⟩ :=
  Lens.Lift.Above.run (consistent.above call requires) provider (checked i)

/-- Even an alternative translation of evidence cannot verify the redirect
against this caller and shared provider. It would prove that 49 is 50. -/
def noLift (bad : (call.wire wrong.resolve).Lift requires (call.group left.resolve requires)) :
    Empty :=
  let runBad := (bad.check (checked (.inl .here))).run provider
  let impossible : (49 : Nat) ≡ 50 := runBad.2.1
  Identity.transport (fun n => Bool.rec (motive := fun _ => Type) Empty Unit (Nat.beq n 49))
    impossible ()

end Sonatina.Checks.Binding
