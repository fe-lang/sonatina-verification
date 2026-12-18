import SteleBridge.Message

/-! # Checked and unchecked continuations for default external ABI replies -/
namespace SteleBridge
open Sonatina Sequent Binding Frontend.Stele Frontend.Stele.Internal
open Elab Builder Sonatina.Frontend

variable {Γ D : Internal.Ctx}

private theorem branchSize (p : Bool) (ρ : Env V Γ) (a : P Γ)
    (n : Nat) (bound : n < wordMod) (yes no : C D Γ) :
    cmd (machineFor p) (branch (prim .lt (pair a (lit n))) yes no) ρ =
      if wrap256 (prod a ρ) < n then cmd (machineFor p) yes ρ else cmd (machineFor p) no ρ := by
  rw [cmd_branch,prod_prim,prod_pair,prod_lit,wrap256_of_lt bound]
  change Sum.elim _ _ (if wrap256 (prod a ρ) < wrap256 n then
    Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt bound]
  split <;> rfl

private theorem branchOk (p : Bool) (yes no : C D (ReplyScope Γ)) (ok : Bool)
    (bs : ByteArray) (ρ : Env V Γ) :
    cmd (machineFor p) (branch (prim .iszero (Sonatina.Frontend.var (.there (.there .here)))) no yes)
        (replyEnv (resultWords ok bs) ρ) =
      cmd (machineFor p) (if ok then yes else no) (replyEnv (resultWords ok bs) ρ) := by
  rw [cmd_branch,prod_prim,prod_var]
  cases ok <;> rfl

theorem decodeReply_ok (p : Bool) (yes no : C D (ReplyScope Γ)) (ok : Bool) (bs : ByteArray)
    (small : bs.size < wordMod) (ρ : Env V Γ) :
    cmd (machineFor p) (decodeReply yes no) (replyEnv (resultWords ok bs) ρ) =
      cmd (machineFor p)
        (if ok then if 32 ≤ bs.size ∧ bs.size < 2^255 then yes else fail else no)
        (replyEnv (resultWords ok bs) ρ) := by
  rw [decodeReply,branchOk]
  cases ok
  · rfl
  · simp only [↓reduceIte,enforce]
    rw [branchSize _ _ _ _ (by decide),branchSize _ _ _ _ (by decide),prod_var]
    change (if wrap256 bs.size < 32 then _ else
      if wrap256 bs.size < 2^255 then _ else _) = _
    rw [wrap256_of_lt small]
    split
    · rw [if_neg (by omega : ¬ (32 ≤ bs.size ∧ bs.size < 2^255))]
    · split
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]

end SteleBridge
