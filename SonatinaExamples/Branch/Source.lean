import Sonatina.Sequent
import Sonatina.Core.Choice

/-! # A conditional byte return as an intrinsic sequent

Each arm returns a single word. Only its low byte is observable.
The sole input is a flag and the computation cannot request any effects.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Branch

open Prelude Prelude.Container Sonatina.Sequent
open scoped Prelude

structure Source where
  onZero : Nat
  onNonzero : Nat

def Source.eval (s : Source) (nonzero : Bool) : Nat :=
  (if nonzero then s.onNonzero else s.onZero) % 256

inductive SortCode where
  | flag
  | word

open SortCode

abbrev Value : SortCode → Type
  | flag => Bool
  | word => Nat

abbrev branches : Ports SortCode := [[], []]
abbrev output := [[word]]
abbrev Result := Message Value output

def answer (n : Nat) : Result := ⟨⟨[word], .here⟩, n, ⟨⟩⟩

def operand : Result → Nat
  | ⟨⟨_, .here⟩, xs⟩ => xs.1
  | ⟨⟨_, .there i⟩, _⟩ => i.ofNil

def exact {X Y : Type} (f : X → Y) : Contract X Y where
  Pre _ := Unit
  Post x _ y := f x ≡ y

inductive Op : Unit → List SortCode → Ports SortCode → Type where
  | test : Op () [flag] branches
  | const {Γ} (n : Nat) : Op () Γ output

def applyOp : {i Γ P : _} → Op i Γ P → All Value Γ → Message Value P
  | _, _, _, .test, x =>
    if (show Bool from x.1) then ⟨⟨[], .there .here⟩, ⟨⟩⟩ else ⟨⟨[], .here⟩, ⟨⟩⟩
  | _, _, _, .const n, _ => answer n

def lang : Language Unit Value where
  Requests := Call Empty Empty
  assumes := exact id
  Op := Op
  spec op := exact (applyOp op)
  perform op x := .pure (applyOp op x)
  correct _ _ _ := .pure .refl

def returns (s : Source) : Contract (All Value [flag]) Result where
  Pre _ := Unit
  Post x _ m := s.eval x.1 ≡ operand m % 256

abbrev Program (s : Source) := Command lang () [flag] output (returns s)

def armResult (s : Source) : Message Value branches → Result
  | ⟨⟨_, .here⟩, _⟩ => answer s.onZero
  | ⟨⟨_, .there .here⟩, _⟩ => answer s.onNonzero
  | ⟨⟨_, .there (.there i)⟩, _⟩ => i.ofNil

def arm (s : Source) : (i : Tag branches) →
    Command lang () i.1 output (restrict (exact (armResult s)) (fun xs => ⟨i, xs⟩))
  | ⟨_, .here⟩ => .op (Op.const s.onZero) (.id _)
  | ⟨_, .there .here⟩ => .op (Op.const s.onNonzero) (.id _)
  | ⟨_, .there (.there i)⟩ => i.ofNil

def initial (s : Source) : Program s :=
  .connect (PRSA.idLeft ()) (.op (L := lang) Op.test)
    (.cases (B := exact (armResult s)) (arm s))
    ⟨fun _ _ => (), fun x _ _ h => ⟨(), fun _ e => by
      cases h
      cases e
      cases x with | mk b xs => cases b <;> exact .refl⟩⟩

variable {s : Source}

def provider : Section lang.Requests := id

def value (p : Program s) (b : Bool) : Nat :=
  operand ((p.exec ⟨b, ⟨⟩⟩).run provider)

def result (p : Program s) (b : Bool) := value p b % 256

def implements (p : Program s) (b : Bool) : s.eval b ≡ result p b :=
  p.sound.run (provider := provider) (fun _ _ => .refl) ⟨b, ⟨⟩⟩ ()

def tests (s : Source) : Contextual.Tests (Program s) Nat := ⟨Bool, fun b p => result p b⟩

/-- The input flag is exhaustive. A constant is legal exactly when both
inputs have the same observable result. -/
def fold (p : Program s) (same : result p false ≡ result p true) : Candidate (tests s) p :=
  let agree : (b : Bool) → result p b ≡ result p false
    | false => .refl
    | true => same.symm
  let d : Program s := .op (Op.const (value p false)) (fun x _ => ⟨(), fun _ h => by
      cases h
      exact (implements p (Input.only x).1).trans (agree _)⟩)
  ⟨d, fun b => agree b⟩

def alternatives (p : Program s) : List (Candidate (tests s) p) :=
  if h : result p false = result p true then [fold p (h ▸ .refl)] else []

def select (s : Source) (cost : Program s → Nat) :=
  Candidate.choose cost (alternatives (initial s))

end Sonatina.Examples.Branch
