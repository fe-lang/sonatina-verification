import SteleBridge.ElabValue

/-! # Sequent simulation of packed loads and read-modify-write stores -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder Packed

private theorem selectSkip {A B : Internal.Ctx} {x : Sequent.Ty Unit} (i : Thin A B)
    (ρ : Env V (x :: B)) : (Thin.skip i).select ρ = i.select ρ.2 := rfl

private theorem selectKeep {A B : Internal.Ctx} {x : Sequent.Ty Unit} (i : Thin A B)
    (ρ : Env V (x :: B)) : (Thin.keep i).select ρ = (ρ.1,i.select ρ.2) := rfl

local instance : NeZero wordMod := ⟨by decide⟩

theorem scalar_val {a : Nat} (h : a < wordMod) : (Scalar.ofNat a).val = a :=
  Nat.mod_eq_of_lt h

theorem shr_ok {a b : Nat} (ha : a < wordMod) (hb : b < wordMod) :
    (Scalar.shr (Scalar.ofNat b) (Scalar.ofNat a)).val = if 256 ≤ b then 0 else a / 2^b := by
  rw [Scalar.shr]
  change (if (256 : Scalar.W).val ≤ (Scalar.ofNat b).val then (0 : Scalar.W) else _).val = _
  rw [scalar_val hb, show (256 : Scalar.W).val = 256 by decide]
  split
  · rfl
  · change (((Scalar.ofNat a).val >>> (Scalar.ofNat b).val) % wordMod) = _
    rw [scalar_val ha,scalar_val hb,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem shl_ok {a b : Nat} (ha : a < wordMod) (hb : b < wordMod) :
    (Scalar.shl (Scalar.ofNat b) (Scalar.ofNat a)).val =
      if 256 ≤ b then 0 else wrap256 (a * 2^b) := by
  rw [Scalar.shl]
  change (if (256 : Scalar.W).val ≤ (Scalar.ofNat b).val then (0 : Scalar.W) else _).val = _
  rw [scalar_val hb, show (256 : Scalar.W).val = 256 by decide]
  split
  · rfl
  · change (((Scalar.ofNat a).val <<< (Scalar.ofNat b).val) % wordMod) = _
    rw [scalar_val ha,scalar_val hb,Nat.shiftLeft_eq]
    rfl

variable {Γ Δ : Internal.Ctx} {p : Bool} {state : State} {fuel : Nat}
  {ρ : Env V Γ} {n : Nat}

private def compute (o : Frontend.Stele.Arithmetic) (a b : Nat) :=
  (o.apply (Scalar.ofNat a) (Scalar.ofNat b)).val

private theorem step_ok (o : Frontend.Stele.Arithmetic) (a b : P Γ) (k : C (W::Γ) Δ) :
    cmd (machineFor p) (bitStep o a b k) ρ state fuel =
      cmd (machineFor p) k (compute o (prod a ρ) (prod b ρ),ρ) state fuel := by
  rw [bitStep,cmd_call,prod_pair]
  cases p <;> rfl

private theorem compute_and (a b : Nat) (ha : a < wordMod) (hb : b < wordMod) :
    compute .bitAnd a b = a &&& b := by
  have eq := EvmBridge.Words.land_eq ⟨Scalar.ofNat a⟩ ⟨Scalar.ofNat b⟩
  change (Ethereum.UInt256.mk (Scalar.land (Scalar.ofNat a) (Scalar.ofNat b))).toNat = _
  rw [← eq]
  change wrap256 ((Scalar.ofNat a).val &&& (Scalar.ofNat b).val) = _
  rw [scalar_val ha,scalar_val hb,wrap256_of_lt (Nat.and_lt_two_pow _ hb)]

private theorem compute_or (a b : Nat) (ha : a < wordMod) (hb : b < wordMod) :
    compute .bitOr a b = a ||| b := by
  have eq := EvmBridge.Words.lor_eq ⟨Scalar.ofNat a⟩ ⟨Scalar.ofNat b⟩
  change (Ethereum.UInt256.mk (Scalar.lor (Scalar.ofNat a) (Scalar.ofNat b))).toNat = _
  rw [← eq]
  change wrap256 ((Scalar.ofNat a).val ||| (Scalar.ofNat b).val) = _
  rw [scalar_val ha,scalar_val hb,wrap256_of_lt (Nat.or_lt_two_pow ha hb)]

private theorem amount (s : Slice) : s.shift < 256 := by unfold Slice.shift; omega

private theorem compute_get (s : Slice) (lt : n < wordMod) :
    compute .bitAnd (compute .shr (wrap256 s.shift) n) (wrap256 s.mask) = Packed.extract s n := by
  have a : s.shift < wordMod := (amount s).trans (by decide)
  rw [wrap256_of_lt a,wrap256_of_lt (maskWord s),compute_and (compute .shr s.shift n) _ ((Arithmetic.apply _ _ _).isLt) (maskWord s)]
  change (Scalar.shr _ _).val &&& s.mask = _
  rw [shr_ok lt a, if_neg (Nat.not_le_of_lt (amount s)),Packed.extract,Nat.shiftRight_eq_div_pow]

private theorem compute_put (s : Slice) {old : Nat} (lt : n < wordMod) (ho : old < wordMod) :
    compute .bitOr (compute .bitAnd old (wrap256 (clearMask s)))
      (compute .shl (wrap256 s.shift) (compute .bitAnd n (wrap256 s.mask))) = merge s old n := by
  have a : s.shift < wordMod := (amount s).trans (by decide)
  rw [wrap256_of_lt a,wrap256_of_lt (maskWord s),wrap256_of_lt (clear_lt s),
    compute_and _ _ lt (maskWord s),compute_and _ _ ho (clear_lt s)]
  have shift : compute .shl s.shift (n &&& s.mask) = (n &&& s.mask) <<< s.shift := by
    unfold compute Arithmetic.apply
    rw [shl_ok (Nat.and_lt_two_pow n (maskWord s)) a, if_neg (Nat.not_le_of_lt (amount s)),
      ← Nat.shiftLeft_eq,wrap256_of_lt (part_lt s n)]
  rw [shift,compute_or _ _ (Nat.and_lt_two_pow _ (clear_lt s)) (part_lt s n)]
  rfl

private theorem canonical_ok (t : Frontend.Stele.Ty) (k : C (W :: Γ) Δ) (lt : n < wordMod) :
    cmd (machineFor p) (canonical t k) (n,ρ) state fuel =
      cmd (machineFor p) k (Packed.norm t n,ρ) state fuel := by
  cases t with
  | uint256 => rfl
  | address =>
    rw [canonical,cmd_letBind,prod_prim,prod_pair,prod_var,prod_lit,cmd_rename]
    have eq : ops .mod (n,wrap256 (2^160)) = n % 2^160 := by
      change (if wrap256 (wrap256 (2^160)) = 0 then 0 else wrap256 n % wrap256 (wrap256 (2^160))) = _
      rw [wrap256_of_lt lt]; rfl
    simp only [All.lookup, selectSkip,selectKeep,Thin.selectId,eq]
    rfl
  | bool =>
    rw [canonical,cmd_join,cmd_branch,prod_prim,prod_var]
    have test : ops .iszero n = if n = 0 then .inr ⟨⟩ else .inl ⟨⟩ := by
      change (if wrap256 n = 0 then _ else _) = _
      rw [wrap256_of_lt lt]
    simp only [All.lookup,test,Packed.norm]
    split <;> simp only [Sum.elim_inl,Sum.elim_inr,cmd_returnVal,prod_lit,
      Fuel.bind,Fuel.ret,Option.bind_some,Fuel.resume,cons_bind] <;>
      rw [cmd_rename] <;> simp only [selectSkip,selectKeep,Thin.selectId] <;> rfl

theorem unpackSlot_ok (d : Frontend.Stele.StorageDecl) (k : C (W :: Γ) Δ) (lt : n < wordMod) :
    cmd (machineFor p) (unpackSlot d k) (n,ρ) state fuel =
      cmd (machineFor p) k (Packed.get d n,ρ) state fuel := by
  rw [unpackSlot,Packed.get]
  split
  · rename_i h
    rw [entire _ h,extract_full lt,canonical_ok _ _ lt]
  · rw [step_ok,step_ok,prod_lit,prod_var,prod_var,prod_lit,cmd_rename]
    simp only [All.lookup,selectSkip,selectKeep,Thin.selectId,compute_get d.range lt]
    exact canonical_ok _ _ (extract_lt d.range n)

variable {load : L.Eff W W} {store : L.Eff Pair .one} {old : Nat} {key val : P Γ}

private def storeNow (p : Bool) (op : L.Eff Pair .one) (a v : Nat)
    (k : Fuel.Run State (Stop p) (ExitVal V Δ)) :=
  Fuel.request (R := State) (X := Val V .one) (E := Stop p)
    (fun t => machineFor p (⟨op,a,v⟩,t)) (fun _ => k)

private theorem store_eq (k : C Γ Δ) :
    cmd (machineFor p) (perform store (pair key val) (drop k)) ρ =
      storeNow p store (prod key ρ) (prod val ρ) (cmd (machineFor p) k ρ) := by
  rw [cmd_perform,prod_pair]
  rfl

theorem put_ok (s : Slice) (k : C Γ Δ) (lt : (show Nat from prod val ρ) < wordMod)
    (read : machineFor p (⟨load,prod key ρ⟩,state) = .inr (wrap256 old,state)) :
    cmd (machineFor p) (putSlot load store s key val k) ρ state fuel =
      Fuel.request (R := State) (X := Val V .one) (E := Stop p)
        (fun a => machineFor p (⟨store, prod key ρ,merge s (wrap256 old) (prod val ρ)⟩,a))
        (fun _ => cmd (machineFor p) k ρ) state fuel := by
  have small : wrap256 old < wordMod := Nat.mod_lt _ (by decide)
  rw [putSlot]
  split
  · rename_i h
    rw [entire _ h,merge_full small lt,cmd_perform,prod_pair]
    rfl
  · rw [cmd_call]
    simp only [Fuel.request,read,Fuel.resume]
    rw [step_ok,step_ok,step_ok,step_ok,store_eq]
    have clear : wordMod - 1 - (s.mask <<< s.shift) = clearMask s := rfl
    simp only [prod_lit,prod_var,All.lookup,clear]
    rw [prod_rename,cmd_rename,prod_rename]
    simp only [selectSkip,Thin.selectId]
    rw [compute_put s lt small]
    rfl

theorem putStorage (lt : (show Nat from prod val ρ) < wordMod) {s : Slice} {k : C Γ Δ} :
    cmd (machineFor p) (putSlot (.inr (.inl .load)) (.inr (.inl .store)) s key val k) ρ state fuel =
      Fuel.request (R := State) (X := Val V .one) (E := Stop p)
        (fun a => machineFor p (⟨.inr (.inl .store),prod key ρ,
          merge s (wrap256 (state.store (wrap256 (prod key ρ)))) (prod val ρ)⟩,a))
        (fun _ => cmd (machineFor p) k ρ) state fuel := by
  apply put_ok s k lt
  cases p <;> rfl

theorem putTransient (lt : (show Nat from prod val ρ) < wordMod) {s : Slice} {k : C Γ Δ} :
    cmd (machineFor p) (putSlot (.inr (.inr (.extra .tload)))
      (.inr (.inr (.extra .tstore))) s key val k) ρ state fuel =
      Fuel.request (R := State) (X := Val V .one) (E := Stop p)
        (fun a => machineFor p (⟨.inr (.inr (.extra .tstore)),prod key ρ,
          merge s (wrap256 (state.aux.transient (wrap256 (prod key ρ)))) (prod val ρ)⟩,a))
        (fun _ => cmd (machineFor p) k ρ) state fuel := by
  apply put_ok s k lt
  cases p <;> rfl

end SteleBridge.Elab
