import Sonatina.Binding

/-!
# A rotation with cyclic jumps, a hidden binder and an open root

Each leaf offers a single entry. All signatures coincide. The third
import of each leaf escapes. A and B both jump to C, whose first two
jumps reach B and A in that order. Only B and C remain public.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.OpenBinding

open Prelude Sonatina.Binding PRSA PRSA.Poly
open scoped Prelude

abbrev leaf : Interface Unit := ⟨[()], [(),(),()]⟩
abbrev pair : Interface Unit := ⟨[(),()], [(),()]⟩
abbrev root : Interface Unit := ⟨[(),()], [()]⟩
abbrev Input := Sources leaf leaf leaf root ()

def first : Binds [()] [(),(),()] [()] [(),()] :=
  ⟨.ordered (.right (.left (.left .nil))), .ordered (.both .nil)⟩

def inner : Comp leaf leaf pair :=
  ⟨first, first, .ordered (.left (.right .nil)), .ordered (.both (.both .nil))⟩

def outer : Comp pair leaf root :=
  ⟨⟨(BagSplit.ordered (.right (.right (.left .nil)))).renameOut (.swap () () [()]),
     .ordered (.right (.both .nil))⟩,
    ⟨.ordered (.right (.left .nil)), .ordered (.both .nil)⟩,
    .ordered (.left (.right .nil)), .ordered (.both .nil)⟩

def rotated := inner.reassociate outer
abbrev tags := Boundary.tag leaf leaf leaf root
abbrev f := tags.before inner outer
abbrev g := tags.after rotated.outer rotated.inner

def a (i : Elem () leaf.imports) : Input := .inl i
def b (i : Elem () leaf.imports) : Input := .inr (.inl i)
def c (i : Elem () leaf.imports) : Input := .inr (.inr (.inl i))
def entry (i : Elem () root.exports) : Input := .inr (.inr (.inr i))

def number (i : Input) := (g () i).toFin.val

def sameNumber (i : Input) : (f () i).toFin.val ≡ number i :=
  rotated.address (Addr := fun _ => Nat) (fun _ j => j.toFin.val) () i

def toB : number (a .here) ≡ 1 := (sameNumber _).symm
def toA : number (b .here) ≡ 0 := (sameNumber _).symm
def sharedA : number (a (.there .here)) ≡ 2 := (sameNumber _).symm
def sharedB : number (b (.there .here)) ≡ 2 := (sameNumber _).symm
def visible : number (c .here) ≡ 1 := (sameNumber _).symm
def hidden : number (c (.there .here)) ≡ 0 := (sameNumber _).symm
def escapesA : number (a (.there (.there .here))) ≡ 3 := (sameNumber _).symm
def escapesB : number (b (.there (.there .here))) ≡ 3 := (sameNumber _).symm
def escapesC : number (c (.there (.there .here))) ≡ 3 := (sameNumber _).symm
def publicB : number (entry .here) ≡ 1 := (sameNumber _).symm
def publicC : number (entry (.there .here)) ≡ 2 := (sameNumber _).symm

/-- The provider sees the selected port. The source site remains available
only in the admission to its grouped contract. -/
abbrev request : Protocol (Option Nat) Unit where
  payload := { Cmd := fun r => r ≡ none, Resp := fun _ r => Nat × (r ≡ none) }
  sig _ := ()

abbrev frame := some 7
abbrev src := request.ports (Sources leaf leaf leaf root)
abbrev dst := request.ports (fun x => Elem x (Destinations leaf leaf leaf root))

def provider : Container.Section (dst.signature frame) :=
  fun s => ⟨frame, comm s.split, s.cmd.2.toFin.val, s.cmd.1⟩

def caller (i : Input) : src.Step (fun _ => Nat) frame :=
  { left := none, right := frame, px := ⟨.refl, i⟩, sep := .refl
    qx := fun _ reply => reply.1 + 7 }

abbrev spec : src.Spec := fun t =>
  { Pre := fun s => (i : Input) × (s.cmd.2 ≡ i)
    Post := fun _ h d => (d.1 ≡ t) × (d.2.value.1 ≡ (f () h.1).toFin.val) × Input }

def ok : Container.Evidence (request.group f spec frame) provider :=
  fun _ h => ⟨.refl, Identity.cong (fun j => j.toFin.val)
    (h.2.1.symm.trans (Identity.cong (f ()) h.2.2.2)), h.1⟩

def result (i : Input) (u : Option Nat) (n : Nat) :=
  (u ≡ frame) × (n ≡ (f () i).toFin.val + 7) × Input

def valid (i : Input) : Verify spec (result i) (caller i) :=
  ⟨⟨i, .refl⟩, fun _ _ post => ⟨post.1, Identity.cong (· + 7) post.2.1, post.2.2⟩⟩

def checked (i : Input) := (verifyIso spec (result i) (caller i)).to (valid i)

def verified (i : Input) :
    let l := run ((request.wire f).apply (caller i)) provider
    let r := run ((request.wire g).apply (caller i)) provider
    let left := request.admit f f spec (fun _ _ => .refl)
    let right := request.admit f g spec rotated.same
    (⟨l.1, l.2, (left.check (checked i)).run ok⟩ :
      (u : Option Nat) × (n : Nat) × result i u n) ≡
      ⟨r.1, r.2, (right.check (checked i)).run ok⟩ :=
  Lens.Lift.Above.run (rotated.above request spec) ok (checked i)

/-- Change only the order of public exports. All original jumps still work. -/
def swapped : Comp pair leaf root :=
  { outer with exports := outer.exports.renameOut (.swap () () []) }

abbrev bad := tags.before inner swapped

def jumpsUnaffected (i : Elem () leaf.imports) :
    (bad () (a i) ≡ f () (a i)) × (bad () (b i) ≡ f () (b i)) ×
      (bad () (c i) ≡ f () (c i)) := ⟨.refl, .refl, .refl⟩

/-- The public entry returns 9 instead of the required 8. -/
def rejects (h : (request.wire bad).Lift spec (request.group f spec)) : Empty :=
  let impossible : (9 : Nat) ≡ 8 := ((h.check (checked (entry .here))).run ok).2.1
  Identity.transport (fun n => Bool.rec (motive := fun _ => Type) Empty Unit (Nat.beq n 9))
    impossible ()

end Sonatina.Checks.OpenBinding
