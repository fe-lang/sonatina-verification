import Sonatina.Core
import Backend.Evm

/-!
# Ranking two ways to return the all-ones word

The experiment starts with an empty stack and memory, arbitrary calldata and
arbitrary storage. The machine has a step limit and reports a gas bound.
The comparison has no external calls or subsequent code that can inspect gas.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Alternatives

open Prelude Contextual Hole
open scoped Prelude

abbrev Storage := Nat → Nat
abbrev Input := CallData × Storage
abbrev Outcome := Option (List Nat × Storage)

def execute (fuel : Nat) (code : List Opcode) (i : Input) :=
  Machine.run i.1 code fuel ⟨0, [], [], 0, i.2⟩

/-- Admission requires a constant one-word return, a constant gas bound and
unchanged storage for every input. It leaves the value of the word open. -/
structure ReturnsWord (code : List Opcode) where
  word : Nat
  gas : Nat
  runs : (i : Input) → execute 8 code i ≡ some (gas, some ([word], i.2))

def programs : Assembly Unit where
  Context _ := List Opcode
  Filler _ _ := List Opcode
  Fits _ z := ReturnsWord (z.qx ++ z.px)

abbrev Program := programs.Term ()

def emit (d : Program) : List Opcode := List.append d.parts.qx d.parts.px

def suffix : List Opcode := [.push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret]

abbrev Choice := programs.Choices (r := ()) suffix (PRSA.idLeft ())

def literal : Choice :=
  ⟨[.push ⟨31, by decide⟩ (wordMod - 1)], wordMod - 1, 16, fun _ => by with_unfolding_all exact .refl⟩

def subtract : Choice :=
  ⟨[.push ⟨0, by decide⟩ 1, .push0, .sub], wordMod - 1, 21, fun _ => by with_unfolding_all exact .refl⟩

def zero : Choice := ⟨[.push0], 0, 15, fun _ => by with_unfolding_all exact .refl⟩

def fill := programs.insert (r := ()) suffix (PRSA.idLeft ())

def source := fill literal

def results (fuel : Nat) : Tests Program (Option Outcome) where
  Test := Input
  observe i d := (execute fuel (emit d) i).map Prod.snd

def metered : Tests Program (Option (Nat × Outcome)) :=
  ⟨Input, fun i d => execute 8 (emit d) i⟩

def returned (d : Program) (i : Input) :
    (results 8).observe i d ≡ some (some ([d.fits.word], i.2)) :=
  Identity.cong (Option.map Prod.snd) (d.fits.runs i)

def shorter : Candidate (results 8) source :=
  Candidate.refill (programs.focus source) subtract
    (fun i => (returned source i).trans (returned (fill subtract) i).symm)

def pool := [shorter]

def bytes (d : Program) := (encode (emit d)).length

def bound (d : Program) := d.fits.gas

def sizes : (bytes source, bytes shorter.term, bytes (fill zero)) ≡ (39, 10, 7) := .refl

def bySize : (Candidate.choose bytes pool).winner.term ≡ fill subtract := .refl

def byGas : (Candidate.choose bound pool).winner.term ≡ source := .refl

def sample : Input := (⟨0, 0, fun _ => 0⟩, fun _ => 0)

/-- Admitted and cheaper under both scores, but returns a different word. -/
def wrongWord : Refute (Equivalent (results 8) source (fill zero)) :=
  fun h =>
    let p := (returned source sample).symm.trans ((h sample).trans (returned (fill zero) sample))
    Bool.noConfusion (Identity.cong
      (fun r : Option Outcome => r.map (fun v => v.map Prod.fst) == some (some [0])) p).toEq

def gasVisible : Refute (Equivalent metered source shorter.term) :=
  fun h =>
    let p := (source.fits.runs sample).symm.trans ((h sample).trans (shorter.term.fits.runs sample))
    Bool.noConfusion (Identity.cong (fun v => v.1 == 16) (Identity.someInject p)).toEq

def sixSteps : Refute (Equivalent (results 6) source shorter.term) :=
  fun h => by with_unfolding_all exact Identity.someNotNone (h sample)

end Sonatina.Checks.Alternatives
