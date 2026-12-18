import Backend.Reg.Checks.Diagnostic
import Backend.Reg.Checks.Framed
import Backend.Reg.Checks.Writer
import Backend.Reg.Calls
import Backend.Reg.Exec

/-! # Stateful execution through compiled register blocks -/

set_option autoImplicit false
namespace Sonatina.Reg.Checks
open Prelude Sequent Cells

namespace Counter

def program : Compiled :=
  (compile (rt := provider) (ops := Cells.ops) (lib := empty)
    tags compilePure compileEffects input counter).toOption.get (by decide +kernel)

/-- The receipt accounts for all iterations, including on an arbitrary frame. -/
def incremented {sent frame whole : Mem} {old : Nat} (n : Nat) (own : Heap.PointsTo 0 old sent)
    (σ : PRSA.Sep sent frame whole) (w : World) (ref : Refines whole w) :=
  delivered program n own σ w ref

theorem aborts {sent frame whole : Mem} {old : Nat} (n : Nat) (own : Heap.PointsTo 0 old sent)
    (σ : PRSA.Sep sent frame whole) (w : World) (ref : Refines whole w) :
    ∃ g, EndsIn (args n false) program.code (Allows sent) w g (.abort 1) :=
  rolledBack program n own σ w ref

theorem dead : counter = countdown := rfl

/-- A program with no return occurrence still has a target abort path. -/
theorem abortOnly :
    let d : Command Lang [] [] := .perform (.inr .revert) .unit .nil .absurd
    let src : Input tags [] := .load tags fun _ => ⟨⟩
    (compile.{0,0,0,0,0,0,0} (rt := provider) (ops := Cells.ops) (lib := empty)
      tags compilePure compileEffects src d).isOk = true := by decide +kernel

/-- Distinct top-level exits remain distinguishable even for identical payload types. -/
private def branch : Command Lang [.sum .one .one] [.one,.one] :=
  .cut .var (.left .nil) (.caseSum .covar .nil (.left (.right .nil)) .covar)

private def branchAt (right : Bool) : Option (Nat × RegVal) := do
  let src : Input tags [.sum .one .one] :=
    .load tags fun _ => (if right then .inr ⟨⟩ else .inl ⟨⟩,⟨⟩)
  let p ← (compile.{0,0,0,0,0,0,0} (rt := provider) (ops := Cells.ops) (lib := empty)
    tags compilePure compileEffects src branch).toOption
  let hit ← exec (argument .unit) p.code (fun _ => False) (fun _ => 0) 8
  match hit.2.val with
  | .ret i x _ => some (i,x)
  | .abort _ => none

theorem exits : branchAt false = some (0,.unit) ∧ branchAt true = some (1,.unit) :=
  by decide +kernel

private def caller : Mem := PMap.single 1 77

private def world (old : Nat) : World := fun i => if i = 0 then old else 77

private theorem initial (old : Nat) : Refines (caller.set 0 old) (world old) := by
  intro i x own
  cases i with
  | zero =>
    rw [PMap.set_same] at own
    cases own
    rfl
  | succ i =>
    rw [PMap.set_other caller (Nat.ne_of_gt (Nat.succ_pos i))] at own
    unfold caller at own
    cases i with
    | zero =>
      rw [PMap.single_same] at own
      cases own
      rfl
    | succ i =>
      rw [PMap.single_other (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_pos i)))] at own
      cases own

def witness (old n : Nat) :=
  incremented n (Heap.PointsTo.single 0 old) (PMap.singleSep 0 old caller rfl)
    (world old) (initial old)

private def key : Access → Nat
  | .load k | .store k => k

def sample (n : Nat) (b : Bool) : Option (List Nat) :=
  (exec (args n b) program.code (fun a => key a = 0) (world wordMod) 64).map fun r =>
    match r.2.val with
    | .ret _ x t => [r.1,x.num,t 0,t 1]
    | .abort code => [r.1,code]

/-- The same proof-relevant result computes on a nonempty caller frame. -/
theorem receipt : (witness 44 5).val = 49 := by decide +kernel

/-- The input already exceeds the word range. Three writes update the
unbounded register value. The abort also runs all three iterations. -/
theorem metrics :
    program.code.main.size = 39 ∧ program.code.main.regs = 7 ∧
    sample 3 true = some [32,wordMod+3,wordMod+3,77] ∧
    sample 3 false = some [28,1] := by decide +kernel

theorem denied :
    (exec (args 1 true) program.code (fun _ => False) (world 44) 64).isSome = false :=
  by decide +kernel

end Counter

namespace Writer

private def entry (lib : Library) : Entry tags rt table () lib :=
  (callEntry (rt := rt) (lib := lib) tags compileScalar effects table ()).toOption.get (by rfl)

/-- Exactly one library slot is populated. -/
def shared : Library
  | 0 => some (entry empty).block
  | _ + 1 => none

private def calls : EffectCompiler tags service shared :=
  compileCalls (rt := rt) (T := table) (enc := tags) (lib := shared) Writer.provider L.Pure (fun _ => entry shared) (fun _ => 0) (fun _ => rfl)

def program : Compiled :=
  (compile (rt := service) (ops := Writer.ops)
    tags (fun op => nomatch op) calls input caller).toOption.get (by decide +kernel)

theorem twoWrites (x : Nat) {sent held whole : Mem}
    (σ : PRSA.Sep sent held whole) (w : World) (ref : Refines whole w)
    (first : sent x ≠ none) (second : sent (x+1) ≠ none) :
    ∃ g t u, EndsIn (argument (.nat x)) program.code (Allows sent) w g
      (.ret 0 (.pair (.nat (x+2)) (.nat x)) t) ∧
      t x = x+1 ∧ t (x+1) = x+2 ∧
      Refines u t ∧ Nonempty (PRSA.Sep (update x sent) held u) ∧
      ∀ i, sent i = none → t i = w i :=
  framed program x σ w ref first second

private def key : Access → Nat
  | .load k | .store k => k

set_option backward.match.sparseCases false in
def sample (hi : Nat) : Option (List Nat) :=
  (exec (argument (.nat 7)) program.code (fun a => 7 ≤ key a ∧ key a ≤ hi) (fun _ => 77) 24).bind
    fun r => match r.2.val with
      | .ret 0 (.pair (.nat y) (.nat x)) w => some [r.1,y,x,w 7,w 8,w 9]
      | _ => none

/-- The second write needs its own permission. The saved caller argument
is 7, even though the second callee receives 8 in register zero. -/
theorem metrics :
    program.code.main.size = 9 ∧ program.code.main.regs = 4 ∧
    (shared 0).map (fun b => (b.size,b.regs)) = some (9,2) ∧
    sample 8 = some [10,9,7,8,9,77] ∧ sample 7 = none := by decide +kernel

end Writer

end Sonatina.Reg.Checks
