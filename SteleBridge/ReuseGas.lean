import SteleBridge.Gas
import SonatinaExamples.Stele.Execution

/-! # Symbolic gas bounds for Reuse

All paths use the compiler's dispatcher and a single arithmetic routine.
A storage sentinel distinguishes an executed write from a skipped write.
The cost of reverting is below the backend's fee for a single SSTORE.
-/

namespace SteleBridge

open Sonatina SonatinaExamples.Stele

variable {cd : CallData} {g : Nat} {out : Outcome}

private def code : List Opcode := by
  run_tac do
    (← Lean.Elab.Tactic.getMainGoal).assign (quoteCode Reuse.artifact.val.code)
    Lean.Elab.Tactic.replaceMainGoal []

private theorem code_eq : Reuse.artifact.val.code = code := by decide +kernel

private def w := World.entry (fun _ => wordMod)

private theorem resume (x : Nat) (path : Machine.Ends cd code ⟨60,[x],w⟩ g out) :
    g = 22102 ∧ out ≠ .reverted [] := by
  obtain ⟨e,rfl⟩ := path.det (Machine.run_sound 3 _ 22102
    (.returned [] (if cd.present then Machine.store w.storage 0 x else w.storage) []) (by exactRefl))
  exact ⟨e,by intro h; cases h⟩

private theorem publicReturn (x : Nat) (path : Machine.Ends cd code ⟨63,[x],w⟩ g out) :
    g = 14 ∧ out ≠ .reverted [] := by
  obtain ⟨e,rfl⟩ := path.det (Machine.run_sound 6 _ 14
    (.returned (memReadBytes (memWriteWord w.memory 0 x) 0 32) w.storage []) (by exactRefl))
  exact ⟨e,by intro h; cases h⟩

private theorem callee (v sel : Nat)
    (path : Machine.Ends cd code ⟨91,[v,144,sel],w⟩ g out) :
    g ≤ 22183 ∧ (out = .reverted [] → g ≤ 29) := by
  obtain ⟨_,a,bad|good⟩ := splitAny path 5 13 96 235 101 [v,144,sel] w
    ⟨if wrap256 v < 2^255 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
  · have h := costEq' bad 4 6 (by exactRefl)
    constructor <;> intros <;> omega
  · obtain ⟨_,b,store|ret⟩ := splitAny good 15 48 59 160 63
      [wrap256 (wrap256 (v*2) + 1)] w ⟨if wrap256 sel = 3017696395 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
    · obtain ⟨val,ne⟩ := resume _ store
      exact ⟨by omega, fun h => (ne h).elim⟩
    · obtain ⟨val,ne⟩ := publicReturn _ ret
      exact ⟨by omega, fun h => (ne h).elim⟩

private theorem invoke (sel : Nat) (path : Machine.Ends cd code ⟨46,[sel],w⟩ g out) :
    g ≤ 22231 ∧ (out = .reverted [] → g ≤ 77) := by
  obtain ⟨_,a,bad|good⟩ := splitAny path 13 38 86 191 91 [wrap256 (cd.word 4),144,sel] w
    ⟨if wrap256 (wrap256 cd.callvalue) = 0 then 1 else 0, by exactRefl⟩
    (by exactRefl) (by exactRefl)
  · have h := costEq' bad 4 6 (by exactRefl)
    constructor <;> intros <;> omega
  · obtain ⟨bounded,revert⟩ := callee _ _ good
    exact ⟨by omega, fun e => by have := revert e; omega⟩

private theorem checkLength (sel len : Nat)
    (path : Machine.Ends cd code ⟨30,[sel,len],w⟩ g out) :
    g ≤ 22279 ∧ (out = .reverted [] → g ≤ 125) := by
  obtain ⟨_,a,good|bad⟩ := splitAny path 5 13 35 167 69 [sel,len] w
    ⟨if wrap256 len < 36 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
  · obtain ⟨_,b,huge|fit⟩ := splitAny good 5 15 41 132 46 [sel] w
      ⟨if wrap256 len < 2^255 + 4 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
    · have h := costEq' huge 4 6 (by exactRefl)
      constructor <;> intros <;> omega
    · obtain ⟨bounded,revert⟩ := invoke _ fit
      exact ⟨by omega, fun e => by have := revert e; omega⟩
  · have h := costEq' bad 6 9 (by exactRefl)
    constructor <;> intros <;> omega

private theorem dispatch (sel len : Nat)
    (path : Machine.Ends cd code ⟨17,[sel,sel,len],w⟩ g out) :
    g ≤ 22313 ∧ (out = .reverted [] → g ≤ 159) := by
  obtain ⟨_,a,bad|good⟩ := splitAny path 4 12 21 72 25 [sel,len] w
    ⟨if wrap256 sel = 3827312202 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
  · have h := costEq' bad 3 4 (by exactRefl)
    constructor <;> intros <;> omega
  · obtain ⟨_,b,rest⟩ := prefixGas good 3 12 ⟨30,[sel,len],w⟩ (by exactRefl)
    obtain ⟨bounded,revert⟩ := checkLength _ _ rest
    exact ⟨by omega, fun e => by have := revert e; omega⟩

/-- The largest local charge is the successful storage route. -/
theorem reuseBounds (path : Machine.EndsIn cd Reuse.artifact.val.code (Reuse.allowed cd)
    ⟨0, [], World.entry (fun _ => wordMod)⟩ g out) :
    g ≤ 22378 ∧ (out = .reverted [] → g ≤ 224) := by
  rw [code_eq] at path
  let len := wrap256 cd.size
  let sel := wrap256 (wrap256 (cd.word 0)) / 2^224
  obtain ⟨_,a,good|bad⟩ := splitAny path.toEnds 5 14 5 173 75 [len] w
    ⟨if wrap256 len < 4 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
  · obtain ⟨_,b,other|first⟩ := splitAny good 10 31 16 77 28 [sel,sel,len] w
      ⟨if wrap256 sel = 3017696395 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
    · obtain ⟨bounded,revert⟩ := dispatch _ _ other
      exact ⟨by omega, fun e => by have := revert e; omega⟩
    · obtain ⟨_,c,rest⟩ := prefixGas first 2 3 ⟨30,[sel,len],w⟩ (by exactRefl)
      obtain ⟨bounded,revert⟩ := checkLength _ _ rest
      exact ⟨by omega, fun e => by have := revert e; omega⟩
  · have h := costEq' bad 5 7 (by exactRefl)
    constructor <;> intros <;> omega

theorem reuseGas (path : Machine.EndsIn cd Reuse.artifact.val.code (Reuse.allowed cd)
    ⟨0, [], World.entry (fun _ => wordMod)⟩ g out) :
    g ≤ 22378 ∧ (out = .reverted [] → g < 22100) :=
  ⟨(reuseBounds path).1, fun h => Nat.lt_of_le_of_lt ((reuseBounds path).2 h) (by decide)⟩

end SteleBridge
