import SteleBridge.ElabLeaf
import SteleBridge.Compare

/-! # Strict binary operators and checked word arithmetic -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

set_option backward.match.sparseCases false in
def arithmetic : BinaryOp → Bool
  | .add | .mul | .sub => true
  | _ => false

def binarySource (o : BinaryOp) (x y : Stele.Expr) : Stele.Expr :=
  let e := Stele.Expr.binary (bin o) x y
  if arithmetic o then .inRange Arithmetic.uint256 e else e

variable {Γ Δ Γ₁ : Internal.Ctx} {w : Context} {ρ : Env V Γ}
  {fuel : Nat} {d : C Γ Δ} {out : Relational.Out State (Stop w.p) (ExitVal V Δ)}
  {k : Next Γ Δ} {a b : P Γ} {x y : Stele.Expr}
  {X Y : Stele.Value} {r : Stele.EvalResult Stele.Value}
  {t u : Frontend.Stele.Ty} {checked : Bool}

theorem Outcome.emit {v : Value Γ} (h : k (.id _) v = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out)
    (val : Rep v ρ X) : Outcome w k ρ (.ok X) fuel out :=
  .inr ⟨_,.id _,v,d,ρ,X,h,Thin.selectId _,rfl,val,run⟩

theorem Outcome.weaken {ρ' : Env V Γ₁} {i : Thin Γ Γ₁} (hi : i.select ρ' = ρ)
    (h : Outcome w (fun j => k (i.comp j)) ρ' r fuel out) : Outcome w k ρ r fuel out := by
  rcases h with err | ⟨_,j,v,t,σ,z,kj,sel,hx,hv,run⟩
  · exact .inl err
  · exact .inr ⟨_,i.comp j,v,t,σ,z,kj,by rw [Thin.selectComp,sel,hi],hx,hv,run⟩

theorem Outcome.failed (run : cmd (machineFor w.p) (Δ := Δ) fail ρ w.st fuel = some out) :
    Outcome w k ρ .revert fuel out := by
  rw [fail_run] at run
  exact .inl ⟨rfl,(Option.some.inj run).symm⟩

theorem Outcome.uint {p : P Γ} {n : Nat}
    (h : k (.id _) (.word .uint256 p) = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out)
    (eq : prod p ρ = n) (lt : n < wordMod) : Outcome w k ρ (.ok (.int n)) fuel out := by
  apply Outcome.emit h run
  rw [Rep,eq]
  exact ⟨lt,rfl⟩

theorem flag (P : Prop) [Decidable P] (inv : Bool) :
    asBool inv (if P then .inr ⟨⟩ else .inl ⟨⟩) =
    if inv then !decide P else decide P := by
  cases inv <;> by_cases hp : P <;> simp [hp,asBool]

theorem branch_iff {p : B Γ} {yes no : C Γ Δ} {P : Prop} [Decidable P]
    (eq : prod p ρ = if P then .inr ⟨⟩ else .inl ⟨⟩) :
    cmd (machineFor w.p) (branch p yes no) ρ =
       if P then cmd (machineFor w.p) yes ρ else cmd (machineFor w.p) no ρ := by
  rw [cmd_branch,eq]
  split <;> rfl

theorem prod_lt (a b : P Γ) (ρ : Env V Γ) :
    prod (prim .lt (pair a b)) ρ =
    if wrap256 (prod a ρ) < wrap256 (prod b ρ) then .inr ⟨⟩ else .inl ⟨⟩ := by
  rw [prod_prim,prod_pair]; rfl

theorem prod_gt (a b : P Γ) (ρ : Env V Γ) :
    prod (prim .gt (pair a b)) ρ =
    if wrap256 (prod b ρ) < wrap256 (prod a ρ) then .inr ⟨⟩ else .inl ⟨⟩ := by
  rw [prod_prim,prod_pair]; rfl

theorem prod_eq (a b : P Γ) (ρ : Env V Γ) :
    prod (prim .eq (pair a b)) ρ =
    if wrap256 (prod a ρ) = wrap256 (prod b ρ) then .inr ⟨⟩ else .inl ⟨⟩ := by
  rw [prod_prim,prod_pair]; rfl

theorem prod_iszero (b : P Γ) (ρ : Env V Γ) :
    prod (prim .iszero b) ρ =
    if wrap256 (prod b ρ) = 0 then .inr ⟨⟩ else .inl ⟨⟩ := rfl

theorem prod_add (a b : P Γ) (ρ : Env V Γ) :
    prod (prim .add (pair a b)) ρ = wrap256 (@HAdd.hAdd Nat Nat Nat _ (prod a ρ) (prod b ρ)) := by
  rw [prod_prim,prod_pair]; rfl

theorem prod_mul (a b : P Γ) (ρ : Env V Γ) :
    prod (prim .mul (pair a b)) ρ = wrap256 (@HMul.hMul Nat Nat Nat _ (prod a ρ) (prod b ρ)) := by
  rw [prod_prim,prod_pair]; rfl

theorem prod_div (a b : P Γ) (ρ : Env V Γ) :
    prod (prim .div (pair a b)) ρ = wrap256 (prod a ρ) / wrap256 (prod b ρ) := by
  rw [prod_prim,prod_pair]; rfl

/-- Eager comparisons are disjoint from all checked arithmetic, division
and short-circuit boolean operators. -/
private structure Comparison (o : BinaryOp) : Prop where
  plain : arithmetic o = false
  noAnd : o ≠ .and
  noOr : o ≠ .or
  noDiv : o ≠ .div
  noMod : o ≠ .mod

private theorem compare_ok {o : BinaryOp} (op : Comparison o)
    (ha : Represents t (prod a ρ) X) (hb : Represents t (prod b ρ) Y)
    (ex : Stele.evalExpr? w.cfg w.fr w.evm x = .ok X)
    (ey : Stele.evalExpr? w.cfg w.fr w.evm y = .ok Y)
    (h : binary o checked t t a b k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm (binarySource o x y)) fuel out := by
  obtain ⟨no,and,or,div,mod⟩ := op
  have na : bin o ≠ .and := by cases o <;> first | contradiction | decide
  have nr : bin o ≠ .or := by cases o <;> first | contradiction | decide
  rw [binarySource, if_neg (by simp [no]), Stele.evalExpr?.eq_23 _ _ _ _ _ _ na nr,ex,ey]
  change Outcome w k ρ (Stele.evalBinaryOp? (bin o) X Y) fuel out
  have ch : check t t = .ok () := by simp [check]
  cases o <;> try contradiction
  all_goals rw [bin]
  case eq =>
    rw [(sameValue ha hb).1]
    apply Outcome.emit (v := .test false (prim .eq (pair a b))) _ run
    · rw [Rep,prod_eq,wrap256_of_lt ha.1,wrap256_of_lt hb.1,flag]; rfl
    rw [binary,ch] at h; exact h
  case ne =>
    rw [(sameValue ha hb).2]
    apply Outcome.emit (v := .test true (prim .eq (pair a b))) _ run
    · rw [Rep,prod_eq,wrap256_of_lt ha.1,wrap256_of_lt hb.1,flag]; rfl
    rw [binary,ch] at h; exact h
  all_goals
    have ne : t ≠ .bool := by intro h'; subst t; cases h
    obtain ⟨A,B,C,Δ⟩ := orderValue ha hb ne
    rw [binary,ch] at h
    simp only [Bind.bind,Except.bind,ne,↓reduceIte] at h
  case lt => rw [A]; apply Outcome.emit h run; rw [Rep,prod_lt,wrap256_of_lt ha.1,wrap256_of_lt hb.1,flag]; rfl
  case le => rw [B]; apply Outcome.emit h run; rw [Rep,prod_gt,wrap256_of_lt ha.1,wrap256_of_lt hb.1,flag]; rfl
  case gt => rw [C]; apply Outcome.emit h run; rw [Rep,prod_gt,wrap256_of_lt ha.1,wrap256_of_lt hb.1,flag]; rfl
  case ge => rw [Δ]; apply Outcome.emit h run; rw [Rep,prod_lt,wrap256_of_lt ha.1,wrap256_of_lt hb.1,flag]; rfl

private theorem wrapped_lt (n : Nat) : wrap256 n < wordMod := Nat.mod_lt _ (by decide)

private theorem mul_ok (ha : Represents .uint256 (prod a ρ) X)
    (hb : Represents .uint256 (prod b ρ) Y)
    (ex : Stele.evalExpr? w.cfg w.fr w.evm x = .ok X)
    (ey : Stele.evalExpr? w.cfg w.fr w.evm y = .ok Y)
    (h : binary .mul true .uint256 .uint256 a b k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm (binarySource .mul x y)) fuel out := by
  rw [ha.nat] at ex
  rw [hb.nat] at ey
  rw [binarySource, if_pos (by decide), bin, Arithmetic.checkedMul ex ey]
  let m := prim (L:=L) .mul (pair a b)
  simp only [binary, Bind.bind, Except.bind, check, ↓reduceIte] at h
  cases he : k (.id _) (.word .uint256 m) <;> unfold m at he <;> rw [he] at h <;> cases h
  rw [cmd_join,branch_iff (prod_iszero _ _),wrap256_of_lt hb.1] at run
  by_cases bz : @Eq Nat (prod b ρ) 0
  · rw [if_pos bz,cmd_returnVal] at run
    rw [if_pos (.inl bz)]
    exact Outcome.uint he run (prod_mul _ _ _) (wrapped_lt _)
  rw [if_neg bz,enforce,branch_iff (prod_eq _ _ _),prod_div,prod_mul,wrap256_idempotent,
      wrap256_of_lt hb.1,wrap256_of_lt ha.1,wrap256_of_lt (Nat.lt_of_le_of_lt
        (Nat.div_le_self _ _) (wrapped_lt _))] at run
  split at run
  · rename_i ok
    rw [cmd_returnVal] at run
    rw [if_pos (.inr ok)]
    exact Outcome.uint he run (prod_mul _ _ _) (wrapped_lt _)
  · rename_i bad
    rw [if_neg (fun h => h.elim bz bad)]
    left
    refine ⟨rfl,?_⟩
    have same : out = .inl (revert w.p) := by
      unfold Fuel.bind at run
      dsimp only at run
      rw [fail_run] at run
      cases run
      rfl
    exact same

private theorem number_ok {o : BinaryOp}
    (allowed : o = .add ∨ o = .sub ∨ o = .mul ∨ o = .div ∨ o = .mod)
    (guard : arithmetic o = true → checked = true)
    (ha : Represents .uint256 (prod a ρ) X) (hb : Represents .uint256 (prod b ρ) Y)
    (ex : Stele.evalExpr? w.cfg w.fr w.evm x = .ok X)
    (ey : Stele.evalExpr? w.cfg w.fr w.evm y = .ok Y)
    (h : binary o checked .uint256 .uint256 a b k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm (binarySource o x y)) fuel out := by
  rw [ha.nat] at ex
  rw [hb.nat] at ey
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · rw [binarySource, if_pos (by decide),bin, Arithmetic.checkedAdd ha.1 hb.1 ex ey]
    simp only [binary, Bind.bind, Except.bind, check,guard rfl,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .add (pair a b))) <;> rw [he] at h <;> cases h
    rw [branch_iff (prod_lt _ _ _),prod_add,wrap256_idempotent,wrap256_of_lt ha.1] at run
    split at run
    · next ov => rw [if_pos ov]; exact Outcome.failed run
    · next fits => rw [if_neg fits]; exact Outcome.uint he run (prod_add _ _ _) (wrapped_lt _)
  · rw [binarySource, if_pos (by decide),bin, Arithmetic.checkedSub ha.1 ex ey]
    simp only [binary, Bind.bind, Except.bind, check,guard rfl,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .sub (pair a b))) <;> rw [he] at h <;> cases h
    rw [branch_iff (prod_lt _ _ _),wrap256_of_lt hb.1,wrap256_of_lt ha.1] at run
    split at run
    · next ov => rw [if_pos ov]; exact Outcome.failed run
    · next fits =>
        rw [if_neg fits]
        refine Outcome.uint he run ?_ (wrapped_lt _)
        rw [prod_prim, prod_pair]
        change wrap256 (wordMod + wrap256 (prod a ρ) - wrap256 (prod b ρ)) = _
        rw [wrap256_of_lt ha.1,wrap256_of_lt hb.1]
  · rw [guard rfl] at h
    exact mul_ok ⟨ha.1,rfl⟩ ⟨hb.1,rfl⟩ ex ey h run
  · rw [binarySource, if_neg (by decide),bin, Arithmetic.div ex ey]
    simp only [binary, Bind.bind, Except.bind, check,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .div (pair a b))) <;> rw [he] at h <;> cases h
    rw [branch_iff (prod_iszero _ _), wrap256_of_lt hb.1] at run
    split at run
    · next z => rw [if_pos z]; exact Outcome.failed run
    · next nz =>
        rw [if_neg nz]
        exact Outcome.uint he run (by rw [prod_div,wrap256_of_lt hb.1,wrap256_of_lt ha.1])
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha.1)
  · rw [binarySource, if_neg (by decide),bin, Arithmetic.mod ex ey]
    simp only [binary, Bind.bind, Except.bind, check,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .mod (pair a b))) <;> rw [he] at h <;> cases h
    rw [branch_iff (prod_iszero _ _), wrap256_of_lt hb.1] at run
    split at run
    · next z => rw [if_pos z]; exact Outcome.failed run
    · next nz =>
        rw [if_neg nz]
        refine Outcome.uint he run ?_ (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero nz)) hb.1)
        rw [prod_prim, prod_pair]
        change (if wrap256 (prod b ρ) = 0 then 0 else wrap256 (prod a ρ) % wrap256 (prod b ρ)) = _
        rw [wrap256_of_lt ha.1,wrap256_of_lt hb.1,if_neg nz]

private theorem strictFail {o : BinaryOp}
    (and : o ≠ .and) (or : o ≠ .or)
    (fail : Stele.evalExpr? w.cfg w.fr w.evm x = .revert ∨
      (∃ v, Stele.evalExpr? w.cfg w.fr w.evm x = .ok v) ∧
      Stele.evalExpr? w.cfg w.fr w.evm y = .revert) :
    Stele.evalExpr? w.cfg w.fr w.evm (binarySource o x y) = .revert := by
  have na : bin o ≠ .and := by cases o <;> first | contradiction | decide
  have nr : bin o ≠ .or := by cases o <;> first | contradiction | decide
  have eq : Stele.evalExpr? w.cfg w.fr w.evm (.binary (bin o) x y) = .revert := by
    rw [Stele.evalExpr?.eq_23 _ _ _ _ _ _ na nr]
    rcases fail with e | ⟨⟨v,e⟩,f⟩
    · rw [e]; rfl
    · rw [e,f]; rfl
  unfold binarySource
  split
  · rw [Stele.evalExpr?.eq_26,eq]; rfl
  · exact eq

private theorem binary_ok {o : BinaryOp}
    (strict : o ≠ .and ∧ o ≠ .or)
    (guard : arithmetic o = true → checked = true)
    (ha : Represents t (prod a ρ) X) (hb : Represents u (prod b ρ) Y)
    (ex : Stele.evalExpr? w.cfg w.fr w.evm x = .ok X)
    (ey : Stele.evalExpr? w.cfg w.fr w.evm y = .ok Y)
    (h : binary o checked t u a b k = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm (binarySource o x y)) fuel out := by
  have same : t = u := by
    by_contra neq
    have ch : check t u = .error (.expected t u) := by simp [check,neq]
    rw [binary,ch] at h
    cases h
  subst u
  by_cases ar : o = .add ∨ o = .sub ∨ o = .mul ∨ o = .div ∨ o = .mod
  · have ui : t = .uint256 := by
      rcases ar with rfl|rfl|rfl|rfl|rfl <;> cases t <;> first | rfl | cases h
    subst t
    exact number_ok ar guard ha hb ex ey h run
  · have no : arithmetic o = false := by cases o <;> first | rfl | simp at ar
    exact compare_ok ⟨no, strict.1, strict.2, fun e => ar (by simp [e]), fun e => ar (by simp [e])⟩
      ha hb ex ey h run

theorem strictSimWith {o : BinaryOp} {f g : Eval} {z : Stele.Expr}
    (l : Sim w f x) (r : Sim w g y)
    (error : Stele.evalExpr? w.cfg w.fr w.evm x = .revert ∨
      (∃ v, Stele.evalExpr? w.cfg w.fr w.evm x = .ok v) ∧
        Stele.evalExpr? w.cfg w.fr w.evm y = .revert →
      Stele.evalExpr? w.cfg w.fr w.evm z = .revert)
    (ok : ∀ {Γ Δ : Internal.Ctx} {ρ : Env V Γ} {t u : Frontend.Stele.Ty}
        {k : Next Γ Δ} {a b : P Γ} {X Y : Stele.Value} {d fuel out},
      Represents t (prod a ρ) X → Represents u (prod b ρ) Y →
      Stele.evalExpr? w.cfg w.fr w.evm x = .ok X → Stele.evalExpr? w.cfg w.fr w.evm y = .ok Y →
      binary o checked t u a b k = .ok d →
      cmd (machineFor w.p) d ρ w.st fuel = some out →
      Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm z) fuel out) :
    Sim w (strictOp o checked f g) z := by
  intro Γ Δ s ρ sync k d fuel out h run
  unfold strictOp at h
  rcases l s ρ sync _ d fuel out h run with ⟨err,stop⟩ | ⟨A,i,v,_,ρ₁,X,kx,sx,ex,hx,rx⟩
  · exact .inl ⟨error (.inl err),stop⟩
  dsimp only at kx
  obtain ⟨B,j,t,p,_,ρ₂,ky,sy,hp,ry⟩ := asWord_ok (w := w) hx kx rx
  have si : (i.comp j).select ρ₂ = ρ := by rw [Thin.selectComp,sy,sx]
  rcases r _ ρ₂ (sync.shift _ si) _ _ fuel out ky ry with
    ⟨err,stop⟩ | ⟨A',m,v',_,ρ₃,Y,kz,sz,ey,hy,rz⟩
  · exact .inl ⟨error (.inr ⟨⟨_,ex⟩,err⟩),stop⟩
  dsimp only at kz
  obtain ⟨B',n,u,q,_,ρ₄,ko,so,hq,ro⟩ := asWord_ok (w := w) hy kz rz
  have sm : (m.comp n).select ρ₄ = ρ₂ := by rw [Thin.selectComp,so,sz]
  have hl : Represents t (prod (rename (m.comp n) p) ρ₄) X := by rw [prod_rename,sm]; exact hp
  have se : ((i.comp j).comp (m.comp n)).select ρ₄ = ρ := by rw [Thin.selectComp,sm,si]
  exact Outcome.weaken se (ok hl hq ex ey ko ro)

theorem strictSim {o : BinaryOp} {f g : Eval}
    (and : o ≠ .and) (or : o ≠ .or)
    (guard : arithmetic o = true → checked = true)
    (l : Sim w f x) (r : Sim w g y) :
    Sim w (strictOp o checked f g) (binarySource o x y) := by
  exact strictSimWith l r (strictFail and or) (fun a b c d e f => binary_ok ⟨and,or⟩ guard a b c d e f)

/-- A successful unsigned subtraction with a dominating comparison has
the same value in unbounded arithmetic and in the word representation. -/
theorem guardedSub {f g : Eval} (l : Sim w f x) (r : Sim w g y)
    (ge : ∀ a b : Nat, Stele.evalExpr? w.cfg w.fr w.evm x = .ok (.int a) →
      Stele.evalExpr? w.cfg w.fr w.evm y = .ok (.int b) → b ≤ a) :
    Sim w (strictOp .sub false f g) (.binary .sub x y) := by
  refine strictSimWith l r ?_ ?_
  · intro err
    rw [Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide)]
    rcases err with e | ⟨⟨v,e⟩,f⟩
    · rw [e]; rfl
    · rw [e,f]; rfl
  intro Γ Δ ρ t u k a b X Y d fuel out ha hb ex ey h run
  obtain ⟨rfl,rfl⟩ : t = .uint256 ∧ u = .uint256 := by
    cases t <;> cases u <;> first | exact ⟨rfl,rfl⟩ | cases h
  rw [ha.nat] at ex
  rw [hb.nat] at ey
  have fit := ge _ _ ex ey
  rw [Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),ex,ey]
  change Outcome w k ρ (.ok (.int ((↑(show Nat from prod a ρ) : Int) - ↑(show Nat from prod b ρ)))) fuel out
  rw [← Int.ofNat_sub fit]
  simp only [binary, Bind.bind, Except.bind, check, ↓reduceIte] at h
  cases he : k (.id _) (.word .uint256 (prim .sub (pair a b))) <;> rw [he] at h <;> cases h
  refine Outcome.uint he run ?_ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1)
  rw [prod_prim,prod_pair]
  change wrap256 (wordMod + wrap256 (prod a ρ) - wrap256 (prod b ρ)) = _
  rw [wrap256_of_lt ha.1,wrap256_of_lt hb.1,Arithmetic.subExact ha.1 fit]

end SteleBridge.Elab
