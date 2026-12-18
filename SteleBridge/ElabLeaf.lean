import SteleBridge.FieldOps

/-! # Literals, local variables, environment and scalar storage reads -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

/- These equations expose exactly the source constructor used by each
simulation case without generating dependent splitters for unrelated cases. -/
theorem srcInt (n) : source (.intLit n) = .intLit n := rfl
theorem srcBool (b) : source (.boolLit b) = .boolLit b := rfl
theorem srcVar (v) : source (.var v) = .var v := rfl
theorem srcSender : source (.env .caller) = .env .caller := rfl
theorem srcValue : source (.env .callvalue) = .env .callvalue := rfl
theorem srcNot (x) : source (.unary .not x) = .unary .not (source x) := rfl
theorem srcBin (o x y) : source (.binary o x y) = .binary (bin o) (source x) (source y) := rfl
theorem srcRange (t e) : source (.inRange t e) = .inRange Reuse.uint256Int (source e) := rfl
theorem srcTemp (d ks) : source (.extra (.transient d) ks) =
    .transient ⟨d.name,sourceKeys ks⟩ := rfl
theorem srcEnv (f) : source (.extra (.env f) .nil) = .env (fieldName f) := rfl
theorem srcImm (d) : source (.extra (.immutable d) .nil) = .immutable d.name := rfl
theorem srcBitNot (a) : source (.extra .bitNot (.cons a .nil)) =
    .unary (.bitNot Reuse.uint256Int) (source a) := rfl
theorem srcCast (t a) : source (.extra (.cast t) (.cons a .nil)) =
    .cast (source a) (.elem (scalarName t)) := rfl

theorem readSim (w : Context) (op : L.Eff .one W) (ty : Frontend.Stele.Ty)
    (e : Stele.Expr) {n x} (rep : Represents ty n x)
    (step : machineFor w.p (⟨op,⟨⟩⟩,w.st) = .inr (n,w.st))
    (eval : Stele.evalExpr? w.cfg w.fr w.evm e = .ok x) : Sim w (request op ty) e := by
  intro Γ Δ s ρ sync k d fuel out ok run
  unfold request at ok
  dsimp only at ok
  cases ks : k (.skip (Thin.id _)) (.word ty (var .here)) <;> rw [ks] at ok <;> cases ok
  rename_i t
  rw [cmd_call,prod_unit] at run
  simp only [Fuel.request,step,Fuel.resume] at run
  refine .inr ⟨W :: Γ,.skip (Thin.id _),.word ty (var .here),t,(n,ρ),x,ks,
    Thin.selectId _,eval,?_,?_⟩
  · rw [Rep,prod_var]
    exact rep
  · obtain ⟨lt,rep⟩ := rep
    cases ty with
    | uint256 => exact run
    | bool | address =>
      rw [Decode.unpack] at rep
      split at rep
      next bound =>
        rw [decoded,enforce,cmd_branch,prod_prim,prod_pair,prod_lit,prod_var] at run
        have lt_test (a : Nat) (small : a < wordMod) (h : n < a) :
            ops .lt (n,wrap256 a) = .inr ⟨⟩ := by
          change (if wrap256 n < wrap256 (wrap256 a) then Sum.inr () else Sum.inl ()) = _
          rw [wrap256_of_lt small,wrap256_of_lt small,wrap256_of_lt lt,if_pos h]
          rfl
        rw [show All.lookup (P := Val V) (xs := W :: Γ) (a := W) (n,ρ) .here = n from rfl,lt_test _ (by decide) bound] at run
        exact run
      next => cases rep

theorem leafSim (w : Context) (e : Expr) (checked : Bool) (ok : Admission.checkedIn w.b e = true)
    (leaf : scalarLeaf e = true ∨ (∃ b, e = .boolLit b))
    (notRange : ∀ t x, e ≠ .inRange t x) (plain : ∀ n ks, e ≠ .mapped n ks) (basic : ∀ o ks, e ≠ .extra o ks) : Sim w (expr w.slots e checked) (source e) := by
  cases e with
  | extra => exact (basic _ _ rfl).elim
  | intLit n =>
    intro Γ Δ s ρ sync k d fuel out el run
    have lt : n < wordMod := of_decide_eq_true ok
    change (if checked && decide (n ≥ wordMod) then pure fail else
      k (.id _) (.word .uint256 (lit n))) = Except.ok d at el
    simp only [show decide (n ≥ wordMod) = false from decide_eq_false (Nat.not_le_of_lt lt),
      Bool.and_false,Bool.false_eq_true,↓reduceIte] at el
    refine .inr ⟨Γ,.id _,.word .uint256 (lit n),d,ρ,.int n,el,Thin.selectId _,?_,?_,run⟩
    · rw [srcInt,Stele.evalExpr?]; rfl
    · rw [Rep,prod_lit,wrap256_of_lt lt]
      exact ⟨lt,rfl⟩
  | boolLit b =>
    intro Γ Δ s ρ sync k d fuel out el run
    refine .inr ⟨Γ,.id _,.word .bool (lit (if b then 1 else 0)),d,ρ,.bool b,el,
      Thin.selectId _,?_,?_,run⟩
    · rw [srcBool,Stele.evalExpr?]; rfl
    · rw [Rep,prod_lit]
      cases b <;> exact ⟨by decide,rfl⟩
  | var name =>
    intro Γ Δ s ρ sync k d fuel out el run
    change (findVar s name >>= fun v => k (.id _) (.word v.1.ty (var v.2))) = .ok d at el
    cases h : findVar s name <;> rw [h] at el
    · cases el
    next a =>
      obtain ⟨x,found,rep⟩ := sync.find h
      have hn : secret name = false := by simpa using (show (!secret name) = true from ok)
      simp only [Data.ofFrame,Data.get?,hn,Bool.false_eq_true,↓reduceIte] at found
      refine .inr ⟨Γ,.id _,.word a.1.ty (var a.2),d,ρ,x,el,Thin.selectId _,?_,?_,run⟩
      · rw [srcVar,Stele.evalExpr?,found]; rfl
      · rw [Rep,prod_var]; exact rep
  | env a =>
    cases a with
    | caller =>
      exact readSim w (.inl .caller) .address _ w.sender
        (by cases hp : w.p <;> rfl) (by rw [srcSender,Stele.evalExpr?]; rfl)
    | callvalue =>
      exact readSim w (.inl .callvalue) .uint256 _ w.value
        (by cases hp : w.p <;> rfl) (by rw [srcValue,Stele.evalExpr?]; rfl)
  | storage name =>
    intro Γ Δ s ρ sync k d fuel out el run
    change (scalarSlot w.slots name >>= fun v =>
      k (.skip (Thin.id _)) (.word v.ty (var .here)) >>= fun t =>
        Except.ok (call (L := L) (.inr (.inl .load)) (lit v.slot) (unpackSlot v t))) = .ok d at el
    cases h : scalarSlot w.slots name <;> rw [h] at el
    · cases el
    next entry =>
      obtain ⟨atSlot,none⟩ := scalarSlot_ok h
      obtain ⟨lt,x,eq,rep⟩ := w.scalarRead atSlot none
      let n := wrap256 (w.st.store entry.slot)
      change (k (.skip (Thin.id _)) (.word entry.ty (var .here)) >>= fun t =>
        Except.ok (call (L := L) (.inr (.inl .load)) (lit entry.slot) (unpackSlot entry t))) = .ok d at el
      cases ks : k (.skip (Thin.id _)) (.word entry.ty (var .here)) <;>
        rw [ks] at el <;> cases el
      rename_i t
      rw [cmd_call,prod_lit,wrap256_of_lt lt] at run
      have req : machineFor w.p (⟨.inr (.inl .load),entry.slot⟩,w.st) = .inr (n,w.st) := by
        cases w.p <;> simp [machineFor,machine,Static.machine,step,Static.step,n,wrap256_of_lt lt] <;> rfl
      simp only [Fuel.request,req,Fuel.resume] at run
      rw [unpackSlot_ok entry _ (show n < wordMod from Nat.mod_lt _ (by decide))] at run
      refine .inr ⟨W :: Γ,.skip (Thin.id _),.word entry.ty (var .here),t,(Packed.get entry n,ρ),x,ks,
        Thin.selectId _,eq,?_,run⟩
      rw [Rep,prod_var]
      exact rep
  | mapped n ks => exact (plain n ks rfl).elim
  | inRange t a => exact (notRange t a rfl).elim
  | unary | binary => rcases leaf with h|⟨_,h⟩ <;> cases h

end SteleBridge.Elab
