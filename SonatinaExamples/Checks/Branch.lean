import SonatinaExamples.Branch

/-! # Whole pipeline checks for conditional byte returns -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.CompiledBranch

open Prelude Branch BranchCompiler
open scoped Prelude

def sizeChoice : share .bytes ≡ true := .refl
def gasChoice : share .gas ≡ false := .refl

def small (s : Source) : emit .bytes (initial s) ≡ BranchCode.emit true s.onZero s.onNonzero := .refl
def fast (s : Source) : emit .gas (initial s) ≡ BranchCode.emit false s.onZero s.onNonzero := .refl

def sizes (s : Source) :
    (codeSize (emit .bytes (initial s)), codeSize (emit .gas (initial s))) ≡ (20, 22) :=
  (Identity.cong₂ (fun a b => (codeSize a, codeSize b)) (small s) (fast s)).trans .refl

def bounds : (worst (share .bytes), worst (share .gas)) ≡ (46, 35) := .refl

def targets (s : Source) :
    (jumpTarget (emit .bytes (initial s)) 10, jumpTarget (emit .bytes (initial s)) 13,
      jumpTarget (emit .gas (initial s)) 13) ≡ (some 7, some 9, some 10) :=
  (Identity.cong₂ (fun a b => (jumpTarget a 10, jumpTarget a 13, jumpTarget b 13))
    (small s) (fast s)).trans .refl

def program : Source := ⟨7, 42⟩

def keep (o : Objective) : chosen o program ≡ initial program := .refl

/-- Different literals, identical low byte. Both objectives eliminate the test. -/
def straight (o : Objective) : compile o ⟨7, 263⟩ ≡ BranchCode.plain 7 := by
  cases o <;> exact .refl

def foldedBytes (o : Objective) : bytes o ⟨7, 263⟩ ≡
    [0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] :=
  (Identity.cong encode (straight o)).trans .refl

def sharedBytes : bytes .bytes program ≡
    [0x5f, 0x35, 0x60, 0x0a, 0x57, 0x60, 0x07, 0x60, 0x0d, 0x56,
     0x5b, 0x60, 0x2a, 0x5b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] :=
  (Identity.cong (fun p => encode (emit .bytes p)) (keep .bytes)).trans .refl

def copiedBytes : bytes .gas program ≡
    [0x5f, 0x35, 0x60, 0x0d, 0x57, 0x60, 0x07, 0x5f, 0x52, 0x60, 0x20,
     0x5f, 0xf3, 0x5b, 0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] :=
  (Identity.cong (fun p => encode (emit .gas p)) (keep .gas)).trans .refl

def call (x : Nat) : CallData := ⟨0, 32, fun i => if i = 0 then x else 0⟩

def onZero (st : Nat → Nat) :
    Machine.run (call 0) (compile .bytes program) 16 ⟨0, [], [], 0, st⟩ ≡
      some (46, some ([7], st)) := by
  with_unfolding_all exact BranchCompiler.correct .bytes program (call 0) st

def onNonzero (st : Nat → Nat) :
    Machine.run (call 1) (compile .gas program) 16 ⟨0, [], [], 0, st⟩ ≡
      some (35, some ([42], st)) := by
  with_unfolding_all exact BranchCompiler.correct .gas program (call 1) st

/-- The source certificates alone imply equivalence under the byte observer. -/
def sameSourceEquivalence {s : Source} (p q : Program s) : Contextual.Equivalent (tests s) p q :=
  fun b => (implements p b).symm.trans (implements q b)

/-- The machine result follows for any program, independently of the optimizer's proof. -/
def emitWithoutSelection {s : Source} (o : Objective) (p : Program s) (cd : CallData)
    (st : Nat → Nat) :
    Machine.run cd (emit o p) 16 ⟨0, [], [], 0, st⟩ ≡
      some (gas o p (BranchCode.flag cd), some ([s.eval (BranchCode.flag cd)], st)) :=
  let b := BranchCode.flag cd
  (BranchCompiler.run o p cd st).trans
    (Identity.cong (fun v => some (gas o p b, some ([v], st))) (implements p b).symm)

end Sonatina.Examples.Checks.CompiledBranch
