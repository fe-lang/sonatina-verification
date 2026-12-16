import Sonatina.Sequent
import Sonatina.Resources.HeapMachine

/-!
# Lowering sequent requests to the owned heap

A cell carries the type of its stored value. A successful return includes
the observable publications in order. An absent key is the machine's unit
trap, which exposes neither the heap nor a preceding publication prefix.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent
open Prelude Prelude.Container

/-- Addresses are data. A literal and an open occurrence have the same type. -/
abbrev Key : Ty Unit := .base ()

inductive HeapOp : Ty Unit → Ty Unit → Type where
  | load (A : Ty Unit) : HeapOp Key (.sum A .one)
  | store {A} : HeapOp (.tensor Key A) .one
  | publish {A} : HeapOp A .one

abbrev HeapSig : Sig.{0,0,0} := ⟨Unit, fun _ => Nat, HeapOp⟩
abbrev Cell := Sigma (Val HeapSig)

def Producer.key (i : Nat) : Producer HeapSig Key [] := Producer.lit (L := HeapSig) (a := ()) i

deriving instance DecidableEq for Ty

/-- The right tag reports an owned cell with the wrong payload type. -/
def Cell.read (A : Ty Unit) (x : Cell) : Val HeapSig (.sum A .one) :=
  if e : x.1 = A then Sum.inl (Eq.rec (motive := fun B _ => Val HeapSig B) x.2 e)
  else Sum.inr ()

theorem Cell.read_same {A : Ty Unit} (x : Val HeapSig A) : Cell.read A ⟨A, x⟩ = Sum.inl x := by
  unfold Cell.read
  rw [dif_pos (Eq.refl A)]

universe u

set_option backward.match.sparseCases false in
/-- Accumulate publications in reverse, without issuing heap operations. -/
def lowerRequests {X : Type u} :
    Free (Eff HeapSig) X → List Cell → Free (Heap.container Nat Cell) (X × List Cell)
  | .pure x, log => .pure (x, log.reverse)
  | .request ⟨HeapOp.load A, i⟩ k, log =>
    .request (.load i) fun c => lowerRequests (k (Cell.read A c)) log
  | .request ⟨HeapOp.store (A := A), x⟩ k, log =>
    .request (.store x.1 ⟨A, x.2⟩) fun _ => lowerRequests (k ()) log
  | .request ⟨HeapOp.publish (A := A), v⟩ k, log =>
    lowerRequests (k ()) (⟨A, v⟩ :: log)

def Command.lower {D Γ : Ctx Unit} (d : Command HeapSig .eff D Γ) (ρ : Env HeapSig Γ) :
    Free (Heap.container Nat Cell) (ExitVal HeapSig D × List Cell) :=
  lowerRequests (d.eval ρ) []

end Sonatina.Sequent
