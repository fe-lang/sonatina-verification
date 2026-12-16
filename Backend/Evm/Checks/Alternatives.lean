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
  runs : ∀ i : Input, execute 8 code i = some (gas, some ([word], i.2))

abbrev Program := (code : List Opcode) × ReturnsWord code

def suffix : List Opcode := [.push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret]

/-- Each prefix is checked together with the fixed return sequence. -/
abbrev Choice := (ops : List Opcode) × ReturnsWord (ops ++ suffix)

def literal : Choice :=
  ⟨[.push ⟨31, by decide⟩ (wordMod - 1)], wordMod - 1, 16, fun _ => by with_unfolding_all rfl⟩

def subtract : Choice :=
  ⟨[.push ⟨0, by decide⟩ 1, .push0, .sub], wordMod - 1, 21, fun _ => by with_unfolding_all rfl⟩

def zero : Choice := ⟨[.push0], 0, 15, fun _ => by with_unfolding_all rfl⟩

def fill (c : Choice) : Program := ⟨c.1 ++ suffix, c.2⟩

def source := fill literal

def factor : Factor fill source := ⟨literal, rfl⟩

def results (fuel : Nat) : Tests Program (Option Outcome) where
  Test := Input
  observe i d := (execute fuel d.1 i).map Prod.snd

def metered : Tests Program (Option (Nat × Outcome)) :=
  ⟨Input, fun i d => execute 8 d.1 i⟩

theorem returned (d : Program) (i : Input) :
    (results 8).observe i d = some (some ([d.2.word], i.2)) :=
  congrArg (Option.map Prod.snd) (d.2.runs i)

def shorter : Candidate (results 8) source :=
  Candidate.refill factor subtract
    (fun i => (returned source i).trans (returned (fill subtract) i).symm)

def pool := [shorter]

def bytes (d : Program) := (encode d.1).length

def bound (d : Program) := d.2.gas

theorem sizes : (bytes source, bytes shorter.term, bytes (fill zero)) = (39, 10, 7) := rfl

theorem bySize : (Candidate.choose bytes pool).winner.term = fill subtract := rfl

theorem byGas : (Candidate.choose bound pool).winner.term = source := rfl

def sample : Input := (⟨0, 0, fun _ => 0⟩, fun _ => 0)

/-- Admitted and cheaper under both scores, but returns a different word. -/
theorem wrongWord : ¬ Equivalent (results 8) source (fill zero) :=
  fun h =>
    let p := (returned source sample).symm.trans ((h sample).trans (returned (fill zero) sample))
    Bool.noConfusion (congrArg
      (fun r : Option Outcome => r.map (fun v => v.map Prod.fst) == some (some [0])) p)

theorem gasVisible : ¬ Equivalent metered source shorter.term :=
  fun h =>
    let p := (source.2.runs sample).symm.trans ((h sample).trans (shorter.term.2.runs sample))
    Bool.noConfusion (congrArg (fun v => v.1 == 16) (Option.some.inj p))

theorem sixSteps : ¬ Equivalent (results 6) source shorter.term :=
  fun h => by with_unfolding_all exact Bool.noConfusion (congrArg Option.isSome (h sample))

end Sonatina.Checks.Alternatives
