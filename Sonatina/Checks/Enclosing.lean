import Sonatina.Checks.OpenBinding
import Sonatina.Binding.Tree

/-!
# A re-exported entry with two external users

The sibling jumps to B and supplies the destination for the three escaping
jumps. The ancestor uses B and C in order. Swapping the two public entries
is invisible to jumps originating in the filler but changes both external
users. The caller retains an exclusive cell across the transfer.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Enclosing

open Prelude Sonatina.Binding PRSA PRSA.Poly
open scoped Prelude

abbrev Body (_ : Interface Unit) := Nat
abbrev localGrade :=
  let l := Frontier.single OpenBinding.leaf
  (l.pair l).pair l

abbrev sibling : Interface Unit := ⟨[()], [()]⟩
abbrev ancestor : Interface Unit := need [(),()]
abbrev middle : Interface Unit := offer [(),()]
abbrev midGrade := localGrade.pair (.single sibling)
abbrev total := (Frontier.single ancestor).pair midGrade

def localTree : Tree Body localGrade OpenBinding.root :=
  .join (.pair _ _) OpenBinding.outer
    (.join (.pair _ _) OpenBinding.inner (.leaf 0) (.leaf 1)) (.leaf 2)

def swappedLocal : Tree Body localGrade OpenBinding.root :=
  .join (.pair _ _) OpenBinding.swapped
    (.join (.pair _ _) OpenBinding.inner (.leaf 0) (.leaf 1)) (.leaf 2)

def siblingTree : Tree Body (.single sibling) sibling := .leaf 3
def ancestorTree : Tree Body (.single ancestor) ancestor := .leaf 4

def near : Comp OpenBinding.root sibling middle :=
  ⟨.keep (.ordered (.both (.left .nil))), .consume (.refl _),
    .ordered (.allLeft false _), .ordered .nil⟩

def far : Comp ancestor middle closed := .hide (.refl _)

def plug (d : Tree Body localGrade OpenBinding.root) : Tree Body total closed :=
  .join (.pair _ _) far ancestorTree (.join (.pair _ _) near d siblingTree)

def whole := plug localTree
def swappedWhole := plug swappedLocal

abbrev Input := Tree.Source total closed ()
abbrev Output := Tree.Target total closed ()
abbrev f := whole.route
abbrev swappedRoute := swappedWhole.route

def siblingJump : Input := .inl (.inr (.inr .here))
def ancestorFirst : Input := .inl (.inl .here)
def ancestorSecond : Input := .inl (.inl (.there .here))
def fromLocal (i : localGrade.uses ()) : Input := .inl (.inr (.inl i))
def escapeA := fromLocal (.inl (.inl (.there (.there .here))))
def escapeB := fromLocal (.inl (.inr (.there (.there .here))))
def escapeC := fromLocal (.inr (.there (.there .here)))

def atB : Output := .inl (.inr (.inl (.inl (.inr .here))))
def atC : Output := .inl (.inr (.inl (.inr .here)))
def atSibling : Output := .inl (.inr (.inr .here))

def siblingUsesB : f () siblingJump ≡ atB := .refl
def ancestorUsesB : f () ancestorFirst ≡ atB := .refl
def ancestorUsesC : f () ancestorSecond ≡ atC := .refl
def escapesA : f () escapeA ≡ atSibling := .refl
def escapesB : f () escapeB ≡ atSibling := .refl
def escapesC : f () escapeC ≡ atSibling := .refl

def unchanged (i : localGrade.uses ()) : swappedRoute () (fromLocal i) ≡ f () (fromLocal i) := .refl
def redirectedSibling : swappedRoute () siblingJump ≡ atC := .refl
def redirectedFirst : swappedRoute () ancestorFirst ≡ atC := .refl
def redirectedSecond : swappedRoute () ancestorSecond ≡ atB := .refl

/-- Read a leaf's return word by its stable binder occurrence. -/
def wordAt (d : Tree Body total closed) : Output → Nat :=
  Sum.elim (fun j => (d.binder () j).2.1) Elem.ofNil

def word : Output → Nat := wordAt whole

def noAgreement (h : (i : Input) → f () i ≡ swappedRoute () i) : Empty :=
  let e : (1 : Nat) ≡ 2 := Identity.cong word (h siblingJump)
  Identity.transport (fun n => Bool.rec (motive := fun _ => Type) Empty Unit (Nat.beq n 1)) e ()

abbrev request := OpenBinding.request
abbrev frame := OpenBinding.frame
abbrev src := request.ports (Tree.Source total closed)
abbrev dst := request.ports (Tree.Target total closed)

def caller (i : Input) : src.Step (fun _ => Nat) frame :=
  { left := none, right := frame, px := ⟨.refl, i⟩, sep := .refl
    qx := fun _ reply => reply.1 + 7 }

def serve (d : Tree Body total closed) : Container.Section (dst.signature frame) :=
  fun s => ⟨frame, comm s.split, wordAt d s.cmd.2, s.cmd.1⟩

def provider := serve whole

/-- The active source is retained only by the caller's verification. -/
def Receipt (i : Input) := (j : Input) × (j ≡ i)

abbrev spec : src.Spec := fun t =>
  { Pre := fun s => (i : Input) × (s.cmd.2 ≡ i)
    Post := fun _ h d => (d.1 ≡ t) × (d.2.value.1 ≡ word (f () h.1)) × Receipt h.1 }

def original := request.admit f f spec (fun _ _ => .refl)

def ok : Container.Evidence (request.group f spec frame) provider :=
  fun _ h => ⟨.refl, Identity.cong word (h.2.1.symm.trans (Identity.cong (f ()) h.2.2.2)),
    h.1, h.2.2.2⟩

def result (i : Input) (u : Option Nat) (n : Nat) :=
  (u ≡ frame) × (n ≡ word (f () i) + 7) × Receipt i

def valid (i : Input) : Verify spec (result i) (caller i) :=
  ⟨⟨i, .refl⟩, fun _ _ post => ⟨post.1, Identity.cong (· + 7) post.2.1, post.2.2⟩⟩

def checked (i : Input) := (verifyIso spec (result i) (caller i)).to (valid i)

def answer (i : Input) :
    result i frame (run ((request.wire f).apply (caller i)) provider).2 :=
  (original.check (checked i)).run ok

def observed (d : Tree Body total closed) (i : Input) :=
  (run ((request.wire d.route).apply (caller i)) (serve d)).2

def beforeSwap : observed whole siblingJump ≡ 8 := .refl
def afterSwap : observed swappedWhole siblingJump ≡ 9 := .refl

/-- No alternative evidence translation can justify this replacement at
the fixed contract of the enclosing program. -/
def noLensLift (h : (request.wire swappedRoute).Lift spec (request.group f spec)) : Empty :=
  let impossible : (9 : Nat) ≡ 8 := ((h.check (checked siblingJump)).run ok).2.1
  Identity.transport (fun n => Bool.rec (motive := fun _ => Type) Empty Unit (Nat.beq n 9))
    impossible ()

end Sonatina.Checks.Enclosing
