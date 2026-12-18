import Backend.Evm.Checks.Spill.Inputs
import Backend.Evm.Dialects.WordArith
import Sonatina.Dialects.KVStorage
import Backend.Evm.Lower

/-! # Static traps after placing a wide environment -/

set_option autoImplicit false
namespace Sonatina.Checks.Spill.Monitor
open Prelude Sequent Binding Typed Typed.Lower

private abbrev L : Sig := ⟨Bool,WordArith true,KVStorage true true⟩
private def ops : PureOp L V := WordArith.nat (V := V) (w := true) rfl
private def rt : Runtime L Unit Unit where
  machine _ := .inl ()
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines _ _ _ := True
  Change _ _ _ _ := True
  Reverts _ _ := False
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := True.intro
  trans _ _ := True.intro

private theorem safe : SpillSafe rt 64 := ⟨fun h _ _ => ⟨h, True.intro⟩⟩

private def observers : Observers (rt.protect 64) (fun _ => True) := by
  intro A B op h
  cases op with
  | load => exact none
  | store =>
    refine some ⟨.returning .sstore (some 22100) ?_ ?_,?_⟩
    · intro _ _ _ _ _ _ _ eq; cases eq
    · intro _ _ _ _ _ h; cases h
    · rintro _ ⟨k,x⟩ _ _ _ _ _ _ _ l rfl _ _ _ p
      exact AtForbidden.store p

private def write : Command L (env 12) [.one] :=
  .perform .store (.pair .var (.left (.allRight _)) (reduceWords .zero .add 11))
    (Cover.allRight _).flip .covar

private def compile (budget : Nat) :=
  (compilePlacedWatching.{0,0,0,0,0,0} (rt := rt) (ops := ops)
    (fun op h => (compileWord true op h).map (fun p => ⟨p.code,p.gas,p.sound⟩))
    observers safe budget ⟨1,by decide⟩ (inputs 12) write (.unit,⟨⟩)).toOption

def emitted (budget : Nat) : Option (Nat × List Opcode) := do
  let p ← compile budget
  let code ← assemble p.2.fragment
  return (p.1,code)

/-- The prefix may perform memory operations but no contract accesses. -/
def Traps (budget n : Nat) : Prop :=
  ∃ code, emitted budget = some (n,code) ∧
    ∀ cd w, AtForbidden cd code (fun _ => False) ⟨0,[],w⟩

private theorem trapped {budget n : Nat} (e : (emitted budget).map Prod.fst = some n) :
    Traps budget n := by
  unfold emitted at e
  cases eq : compile budget with
  | none => rw [eq] at e; cases e
  | some p =>
    rw [eq] at e
    change ((assemble p.2.fragment).bind _).map _ = _ at e
    cases asm : assemble p.2.fragment with
    | none => rw [asm] at e; cases e
    | some code =>
      rw [asm] at e
      cases e
      refine ⟨code,?_,fun cd w => p.2.trap asm cd (sent := ()) (e := ())
        (Command.Verify.trivial ops write _ ()) ?_ True.intro True.intro⟩
      · unfold emitted
        rw [eq]
        change (assemble p.2.fragment).bind _ = _
        rw [asm]
        rfl
      · exact ⟨⟨rfl⟩⟩

theorem mixed : Traps 10 4 := trapped (by decide +kernel)

theorem evacuated : Traps 0 12 := trapped (by decide +kernel)

end Sonatina.Checks.Spill.Monitor
