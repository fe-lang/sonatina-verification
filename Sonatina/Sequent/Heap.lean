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

inductive HeapPure : Ty Unit → Ty Unit → Type where
  | key (n : Nat) : HeapPure .one Key

inductive HeapEff : Ty Unit → Ty Unit → Type where
  | load (A : Ty Unit) : HeapEff Key (.sum A .one)
  | store {A} : HeapEff (.tensor Key A) .one
  | publish {A} : HeapEff A .one

abbrev HeapSig : Sig.{0,0,0} := ⟨Unit, HeapPure, HeapEff⟩

def Producer.key (n : Nat) : Producer HeapSig Key [] := Producer.const (.key n)

/-- The heap machine interprets addresses as natural numbers. -/
abbrev HeapVal : Unit → Type := fun _ => Nat

def HeapPure.eval : {A B : Ty Unit} → HeapPure A B → Val HeapVal A → Val HeapVal B
  | _, _, .key n, _ => n

abbrev HeapModel := LawfulModel.free HeapSig HeapVal HeapPure.eval

abbrev Cell := Sigma (Val HeapVal)

/-- The right tag reports an owned cell with the wrong payload type. -/
def Cell.read (A : Ty Unit) (x : Cell) : Val HeapVal (.sum A .one) :=
  if e : x.1 = A then Sum.inl (Eq.rec (motive := fun B _ => Val HeapVal B) x.2 e)
  else Sum.inr ()

theorem Cell.read_same {A : Ty Unit} (x : Val HeapVal A) : Cell.read A ⟨A, x⟩ = Sum.inl x := by
  unfold Cell.read
  rw [dif_pos (Eq.refl A)]

universe u

set_option backward.match.sparseCases false in
/-- Accumulate publications in reverse, without issuing heap operations. -/
def lowerRequests {X : Type u} :
    Free (Eff HeapSig HeapVal) X → List Cell → Free (Heap.container Nat Cell) (X × List Cell)
  | .pure x, log => .pure (x, log.reverse)
  | .request ⟨HeapEff.load A, i⟩ k, log =>
    .request (.load i) fun c => lowerRequests (k (Cell.read A c)) log
  | .request ⟨HeapEff.store (A := A), x⟩ k, log =>
    .request (.store x.1 ⟨A, x.2⟩) fun _ => lowerRequests (k ()) log
  | .request ⟨HeapEff.publish (A := A), v⟩ k, log =>
    lowerRequests (k ()) (⟨A, v⟩ :: log)

def Command.lower {D Γ : Ctx Unit} (d : Command HeapSig D Γ) (ha : d.isAcyclic) (ρ : Env HeapVal Γ) :
    Free (Heap.container Nat Cell) (ExitVal HeapVal D × List Cell) :=
  lowerRequests (d.evalFree HeapVal HeapPure.eval ha ρ) []

private theorem lowerCongr {X : Type u} {x y : Free (Eff HeapSig HeapVal) X}
    (h : Free.Agreement x y) (log : List Cell) :
    Free.Agreement (lowerRequests x log) (lowerRequests y log) := by
  induction h generalizing log with
  | pure e => cases e; exact .pure rfl
  | request q _ ih =>
    cases q with
    | mk op v =>
      cases op with
      | load A => exact .request _ fun c => ih (Cell.read A c) log
      | store => exact .request _ fun _ => ih () log
      | publish =>
        rw [lowerRequests, lowerRequests]
        exact ih () (⟨_, v⟩ :: log)

/-- Agreement in the free model survives lowering, including the order
of publications on each successful exit. -/
theorem Command.lowerAgreement {D Γ : Ctx Unit} {d e : Command HeapSig D Γ} {ρ : Env HeapVal Γ}
    {ha : d.isAcyclic} {hb : e.isAcyclic}
    (h : HeapModel.Rel (d.evalFree HeapVal HeapPure.eval ha ρ) (e.evalFree HeapVal HeapPure.eval hb ρ)) :
    Free.Agreement (d.lower ha ρ) (e.lower hb ρ) :=
  lowerCongr h []

end Sonatina.Sequent

namespace Sonatina.Binding.Thinned
open Sonatina.Sequent

/-- A pass may shrink the input support while preserving the caller's interface. -/
def lower {D Γ : Ctx Unit} (d : Thinned (Acyclic HeapSig D) Γ) (ρ : Env HeapVal Γ) :=
  d.term.val.lower d.term.property (d.thin.select ρ)

end Sonatina.Binding.Thinned
