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

private theorem forward (v : Nat) (path : Machine.Ends cd code ⟨54,[v],w⟩ g out) :
    g ≤ 22200 ∧ (out = .reverted [] → g ≤ 71) := by
  obtain ⟨_,a,bad|good⟩ := splitAny path 6 14 60 186 65 [v] w
    ⟨if wrap256 (wrap256 cd.callvalue) = 0 then 1 else 0, by exactRefl⟩
    (by exactRefl) (by exactRefl)
  · have h := costEq' bad 4 6 (by exactRefl)
    constructor <;> intros <;> omega
  · obtain ⟨_,b,over|fits⟩ := splitAny good 10 31 133 342 138 [v,195] w
      ⟨if wrap256 v < 2^255 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
    · have h := costEq' over 4 6 (by exactRefl)
      constructor <;> intros <;> omega
    · let y := wrap256 (wrap256 (v*2) + 1)
      obtain ⟨val,rfl⟩ := fits.det (Machine.run_sound 13 _ 22135
        (.returned [] (if cd.present then Machine.store w.storage 0 y else w.storage) [])
        (by exactRefl))
      exact ⟨by omega, fun h => by cases h⟩

private theorem writer (len : Nat) (path : Machine.Ends cd code ⟨27,[len],w⟩ g out) :
    g ≤ 22275 ∧ (out = .reverted [] → g ≤ 146) := by
  obtain ⟨_,a,good|bad⟩ := splitAny path 5 13 32 199 74 [len] w
    ⟨if wrap256 len < 36 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
  · obtain ⟨_,b,huge|fit⟩ := splitAny good 4 12 37 157 41 [] w
      ⟨if wrap256 len < 2^255 + 4 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
    · have h := costEq' huge 3 4 (by exactRefl)
      constructor <;> intros <;> omega
    · obtain ⟨_,c,paid|pass⟩ := splitAny fit 8 20 49 173 54 [wrap256 (cd.word 4)] w
        ⟨if wrap256 (wrap256 cd.callvalue) = 0 then 1 else 0, by exactRefl⟩
        (by exactRefl) (by exactRefl)
      · have h := costEq' paid 4 6 (by exactRefl)
        constructor <;> intros <;> omega
      · obtain ⟨bounded,revert⟩ := forward _ pass
        exact ⟨by omega, fun e => by have := revert e; omega⟩
  · have h := costEq' bad 5 7 (by exactRefl)
    constructor <;> intros <;> omega

private theorem reader (x len : Nat)
    (path : Machine.Ends cd code ⟨79,[x,len],w⟩ g out) : g ≤ 164 := by
  obtain ⟨_,a,good|bad⟩ := splitAny path 6 15 85 288 118 [len] w
    ⟨if wrap256 len < 36 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
  · obtain ⟨_,b,huge|fit⟩ := splitAny good 4 12 90 256 94 [] w
      ⟨if wrap256 len < 2^255 + 4 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
    · have h := costEq' huge 3 4 (by exactRefl)
      omega
    · let v := wrap256 (cd.word 4)
      obtain ⟨_,c,paid|pass⟩ := splitAny fit 8 20 102 272 107 [v] w
        ⟨if wrap256 (wrap256 cd.callvalue) = 0 then 1 else 0, by exactRefl⟩
        (by exactRefl) (by exactRefl)
      · have h := costEq' paid 4 6 (by exactRefl)
        omega
      · obtain ⟨_,d,over|fits⟩ := splitAny pass 10 31 133 342 138 [v,281] w
          ⟨if wrap256 v < 2^255 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
        · have h := costEq' over 4 6 (by exactRefl)
          omega
        · have h := costEq' fits 15 46 (by exactRefl)
          omega
  · have h := costEq' bad 5 7 (by exactRefl)
    omega

/-- The largest local charge is the successful storage route. -/
theorem reuseBounds (path : Machine.EndsIn cd Reuse.artifact.val.code (Reuse.allowed cd)
    ⟨0, [], World.entry (fun _ => wordMod)⟩ g out) :
    g ≤ 22367 ∧ (out = .reverted [] → g ≤ 238) := by
  rw [code_eq] at path
  let len := wrap256 cd.size
  let x := wrap256 (cd.word 0)
  let sel := wrap256 x / 2^224
  obtain ⟨_,a,good|bad⟩ := splitAny path.toEnds 5 14 5 293 123 [len] w
    ⟨if wrap256 len < 4 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
  · obtain ⟨_,b,other|first⟩ := splitAny good 8 25 14 204 79 [x,len] w
      ⟨if wrap256 sel = 3017696395 then 1 else 0, by exactRefl⟩ (by exactRefl) (by exactRefl)
    · obtain ⟨_,c,miss|hit⟩ := splitAny other 7 23 22 106 27 [len] w
        ⟨if wrap256 sel = 3827312202 then 1 else 0,by exactRefl⟩ (by exactRefl) (by exactRefl)
      · have h := costEq' miss 4 6 (by exactRefl)
        constructor <;> intros <;> omega
      · obtain ⟨bounded,revert⟩ := writer _ hit
        exact ⟨by omega, fun e => by have := revert e; omega⟩
    · have h := reader _ _ first
      constructor <;> intros <;> omega
  · have h := costEq' bad 5 7 (by exactRefl)
    constructor <;> intros <;> omega

theorem reuseGas (path : Machine.EndsIn cd Reuse.artifact.val.code (Reuse.allowed cd)
    ⟨0, [], World.entry (fun _ => wordMod)⟩ g out) :
    g ≤ 22367 ∧ (out = .reverted [] → g < 22100) :=
  ⟨(reuseBounds path).1, fun h => Nat.lt_of_le_of_lt ((reuseBounds path).2 h) (by decide)⟩

end SteleBridge
