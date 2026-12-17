import Sonatina.Driver

/-! # Ranking a list of addends on a target with two operand slots -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Driver

open Sonatina.Driver

/-- A nonempty sum lowers to a certified constant. The encoding accepts
at most two addends and its cost counts the occupied operand slots. -/
def target : Target (List Nat) Nat Nat where
  Lowered xs := {n : Nat // xs.sum = n}
  Err := Unit
  lower xs := if xs.isEmpty then .error () else .ok ⟨xs.sum, rfl⟩
  finish {xs} p := if xs.length ≤ 2 then .ok p.val else .error ()
  measure {xs} _ _ := xs.length

def tests : Contextual.Tests (List Nat) Nat :=
  .ofEq Nat fun arg xs => arg + xs.sum

def base := (target.prepare [3, 4]).toOption.get (by decide +kernel)

def pool := (target.admit tests base.property ⟨[7], fun _ => rfl⟩).toOption.toList

theorem selected :
    let winner := (Candidate.choose (fun a => a.metrics) pool).winner.term
    winner.source = [7] ∧ winner.code = 7 ∧ winner.metrics = 1 :=
  by decide +kernel

theorem emitted (cost : Artifact target → Nat) :
    let winner := (Candidate.choose cost pool).winner.term
    target.emit winner.source = .ok winner.code :=
  (Candidate.choose cost pool).winner.term.ready

theorem emptyFails : (target.prepare []).isOk = false := rfl

theorem tooWide :
    (target.admit tests base.property ⟨[2, 3, 2], fun _ => rfl⟩).isOk = false := rfl

theorem excluded (cost : Artifact target → Nat)
    (others : List (Eligible tests base.val)) :
    (Candidate.choose cost others).winner.term.source ≠ [2, 3, 2] :=
  failedUnselectable others cost _ (err := ()) rfl

end Sonatina.Checks.Driver
