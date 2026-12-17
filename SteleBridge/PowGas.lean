import SteleBridge.Gas
import SonatinaExamples.Stele.Pow

/-! Gas of the compiled Pow dispatcher. The loop header is instruction 62.
Its invariant for this bound only needs the counter and the exponent. -/

namespace SteleBridge
open Sonatina SonatinaExamples.Stele

private def code : List Opcode := by
  run_tac do
    (← Lean.Elab.Tactic.getMainGoal).assign (quoteCode Pow.artifact.val.code)
    Lean.Elab.Tactic.replaceMainGoal []
private theorem view_eq : Pow.artifact.val.code = code := by decide +kernel
private abbrev w := World.entry (fun _ => 0)

variable {cd : CallData} {g : Nat} {out : Outcome}

private theorem finalGas {n i r : Nat} (path : Machine.Ends cd code ⟨74,[i,r,n],w⟩ g out) :
    g = 41 := by
  exact costEq' path 14 41 (by exactRefl)

private theorem loopGas (n i r : Nat) (cap : n < 256) (steps : Nat) (rank : i + steps = n)
    (path : Machine.Ends cd code ⟨62, [i,r,n], w⟩ g out) :
    g = 82 + 85 * steps := by
  induction steps generalizing i r g with
  | zero =>
    have eq : i = n := rank
    subst i
    obtain ⟨_, h, branch⟩ := splitGas path 11 31 73 171 81
      (if wrap256 n < wrap256 n then 1 else 0) [n,r,n] w
      (by exactRefl) (by decide +kernel) (by decide +kernel)
    rcases branch with ⟨_, stop⟩ | ⟨lt, _⟩
    · have done := finalGas stop
      omega
    · simp at lt
  | succ steps ih =>
    obtain ⟨_, h, branch⟩ := splitGas path 11 31 73 171 81
      (if wrap256 i < wrap256 n then 1 else 0) [i,r,n] w
      (by exactRefl) (by decide +kernel) (by decide +kernel)
    have hi : i < n := by omega
    have small : n < wordMod := Nat.lt_trans cap (by decide)
    rcases branch with ⟨ge, _⟩ | ⟨_, go⟩
    · rw [wrap256_of_lt (Nat.lt_trans hi small), wrap256_of_lt small, if_pos hi] at ge
      contradiction
    · obtain ⟨_, spent, next⟩ := prefixGas go 13 44 ⟨62, [wrap256 (i+1), wrap256 (r*2), n], w⟩ (by exactRefl)
      rw [wrap256_of_lt (Nat.lt_of_le_of_lt hi small : i+1 < wordMod)] at next
      have it := ih (i+1) _ (by omega) next
      omega

private theorem checkedGas (path : Machine.Ends cd code ⟨47,[wrap256 (cd.word 4)],w⟩ g out) :
    g ≤ 117 + 85 * min (cd.word 4) 255 := by
  let n := wrap256 (cd.word 4)
  obtain ⟨_, cost, branch⟩ := splitGas path 5 13 52 142 57
    (if wrap256 n < 256 then 1 else 0) [n] w
    (by exactRefl) (by decide +kernel) (by decide +kernel)
  rcases branch with ⟨_, failure⟩ | ⟨ok, start⟩
  · have halt := costEq' failure 4 6 (by exactRefl)
    omega
  · obtain ⟨_, enter, loop⟩ := prefixGas start 5 12 ⟨62,[0,1,n],w⟩ (by exactRefl)
    have h : n < 256 := by
      rw [wrap256_idempotent] at ok
      by_contra big
      exact ok (if_neg big)
    have count := loopGas n 0 1 h n (Nat.zero_add _) loop
    have eq : n = cd.word 4 := wrap256_of_lt (readBE_lt 32 _)
    omega

private theorem argsGas (path : Machine.Ends cd code ⟨34,[],w⟩ g out) :
    g ≤ 147 + 85 * min (cd.word 4) 255 := by
  obtain ⟨_, cost, failure|paid⟩ := splitAny path 8 20 42 128 47 [wrap256 (cd.word 4)] w
    ⟨_, by with_unfolding_all rfl⟩ (by decide +kernel) (by decide +kernel)
  · have halt := costEq' failure 4 6 (by exactRefl)
    omega
  · have suffix := checkedGas paid
    omega

private theorem sizeGas (path : Machine.Ends cd code ⟨20,[wrap256 cd.size],w⟩ g out) :
    g ≤ 192 + 85 * min (cd.word 4) 255 := by
  obtain ⟨_, cost, long|short⟩ := splitAny path 5 13 25 196 101 [wrap256 cd.size] w
    ⟨_, by with_unfolding_all rfl⟩ (by decide +kernel) (by decide +kernel)
  · obtain ⟨_, cost', large|ok⟩ := splitAny long 4 12 30 112 34 [] w
      ⟨_, by with_unfolding_all rfl⟩ (by decide +kernel) (by decide +kernel)
    · have halt := costEq' large 3 4 (by exactRefl)
      omega
    · have suffix := argsGas ok
      omega
  · have halt := costEq' short 5 7 (by exactRefl)
    omega

/-- An input-sensitive budget for all paths, including short calldata and failed guards. -/
theorem powGasCap (path : Machine.EndsIn cd Pow.artifact.val.code (fun _ => False)
    ⟨0,[],World.entry (fun _ => 0)⟩ g out) : g ≤ 254 + 85 * min (cd.word 4) 255 := by
  rw [view_eq] at path
  obtain ⟨_, cost, long|short⟩ := splitAny path.toEnds 5 14 5 201 106 [wrap256 cd.size] w
    ⟨_, by with_unfolding_all rfl⟩ (by decide +kernel) (by decide +kernel)
  · obtain ⟨_, cost', miss|hit⟩ := splitAny long 9 28 15 61 20 [wrap256 cd.size] w
      ⟨_, by with_unfolding_all rfl⟩ (by decide +kernel) (by decide +kernel)
    · have halt := costEq' miss 4 6 (by exactRefl)
      omega
    · have suffix := sizeGas hit
      omega
  · have halt := costEq' short 5 7 (by exactRefl)
    omega

theorem powGas (path : Machine.EndsIn cd Pow.artifact.val.code (fun _ => False)
    ⟨0,[],World.entry (fun _ => 0)⟩ g out) : g ≤ 254 + 85 * cd.word 4 := by
  have cap := powGasCap path
  omega

end SteleBridge
