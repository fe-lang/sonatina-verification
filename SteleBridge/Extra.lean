import SteleBridge.ExtraMath
import SteleBridge.Calls

/-! # Source simulation of scalar conversions, frame reads and word operators -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {Γ Δ Γ₁ : Internal.Ctx} {w : Context} {ρ : Env V Γ}
  {fuel : Nat} {d : C Γ Δ} {out : Relational.Out State (Stop w.p) (ExitVal V Δ)}
  {k : Next Γ Δ} {a b : P Γ} {x y : Expr}

private theorem answer {d : C (W :: Γ) Δ} {A : Sequent.Ty Unit} (op : L.Eff A W) (p : TProd L A Γ)
    (r : Scalar.W) (step : machineFor w.p (⟨op, prod p ρ⟩,w.st) = .inr (r.val,w.st))
    (h : k (.skip (Thin.id _)) (.word .uint256 (var .here)) = .ok d)
    (run : cmd (machineFor w.p) (call op p d) ρ w.st fuel = some out) :
    Outcome w k ρ (.ok (.int r.val)) fuel out := by
  rw [cmd_call] at run
  simp only [Fuel.request,step,Fuel.resume] at run
  refine .inr ⟨_,.skip (Thin.id _),.word .uint256 (var .here),d,(r.val,ρ),.int r.val,h,
    Thin.selectId _,rfl,?_,run⟩
  rw [Rep,prod_var]
  exact ⟨r.isLt,rfl⟩

private theorem modFail {z : Stele.Expr}
    (h : Stele.evalExpr? w.cfg w.fr w.evm z = .revert) :
    Stele.evalExpr? w.cfg w.fr w.evm (modular z) = .revert := by
  rw [modular,Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),h]
  rfl

private theorem strictError {u v : Stele.Expr} {o : Stele.BinaryOp}
    (na : o ≠ .and) (nr : o ≠ .or)
    (err : Stele.evalExpr? w.cfg w.fr w.evm u = .revert ∨
      (∃ x, Stele.evalExpr? w.cfg w.fr w.evm u = .ok x) ∧
       Stele.evalExpr? w.cfg w.fr w.evm v = .revert) :
    Stele.evalExpr? w.cfg w.fr w.evm (.binary o u v) = .revert := by
  rw [Stele.evalExpr?.eq_23 _ _ _ _ _ _ na nr]
  rcases err with h|⟨⟨_,h⟩,h'⟩
  · rw [h]; rfl
  · rw [h,h']; rfl

private theorem mathFail {u v : Stele.Expr} (o : ArithOp)
    (err : Stele.evalExpr? w.cfg w.fr w.evm u = .revert ∨
      (∃ x, Stele.evalExpr? w.cfg w.fr w.evm u = .ok x) ∧
       Stele.evalExpr? w.cfg w.fr w.evm v = .revert) :
    Stele.evalExpr? w.cfg w.fr w.evm (mathSource o u v) = .revert := by
  unfold mathSource
  split
  · exact modFail (strictError (by decide) (by decide) err)
  · exact strictError (by cases o <;> decide) (by cases o <;> decide) err

set_option backward.match.sparseCases false in
private def operands (o : ArithOp) (a b : P Γ) : TProd L Pair Γ :=
  match o with
  | .shl | .shr | .sar => pair b a
  | _ => pair a b

private def mathBody (o : ArithOp) (a b : P Γ) (t : C (W :: Γ) Δ) : C Γ Δ :=
  let r := call (L := L) (.inr (.inr (.extra (.binary o)))) (operands o a b) t
  if divLike o then branch (prim .iszero b) fail r else r

private theorem mathRun {o : ArithOp}
    (ok : Admission.extraSafe (.binary o) (.cons x (.cons y .nil)) = true)
    (ha : (show Nat from prod a ρ) < wordMod) (hb : (show Nat from prod b ρ) < wordMod)
    (ex : Stele.evalExpr? w.cfg w.fr w.evm (source x) = .ok (.int (show Nat from prod a ρ)))
    (ey : Stele.evalExpr? w.cfg w.fr w.evm (source y) = .ok (.int (show Nat from prod b ρ)))
    (h : (k (.skip (Thin.id _)) (.word .uint256 (var .here)) >>= fun t =>
      Except.ok (mathBody o a b t)) = .ok d)
    (run : cmd (machineFor w.p) d ρ w.st fuel = some out) :
    Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm (mathSource o (source x) (source y))) fuel out := by
  cases he : k (.skip (Thin.id _)) (.word .uint256 (var .here)) <;> rw [he] at h <;> cases h
  rename_i t
  rw [math_ok w o ha hb ex ey ok]
  have step : machineFor w.p (⟨.inr (.inr (.extra (.binary o))), prod (operands o a b) ρ⟩,w.st) =
      .inr ((scalarResult o (prod a ρ) (prod b ρ)).val,w.st) := by
    cases o <;> unfold operands <;> rw [prod_pair] <;> cases w.p <;> rfl
  unfold mathBody at run
  dsimp only at run
  by_cases dz : divLike o = true
  · rw [if_pos dz,branch_iff (prod_iszero b ρ),wrap256_of_lt hb] at run
    simp only [dz,Bool.true_and,decide_eq_true_eq]
    split at run
    · next z => rw [if_pos z]; exact Outcome.failed run
    · next nz => rw [if_neg nz]; exact answer _ _ _ step he run
  · rw [if_neg dz] at run
    rw [if_neg (fun h => dz (Bool.and_eq_true_iff.mp h).1)]
    exact answer _ _ _ step he run

private theorem compId (t : Thin Γ Γ₁) : t.comp (.id Γ₁) = t := by
  induction t with
  | nil => rfl
  | keep _ ih => exact congrArg Thin.keep ih
  | skip _ ih => exact congrArg Thin.skip ih

private theorem compSkipId (t : Thin Γ Γ₁) :
    t.comp (.skip (x := W) (.id Γ₁)) = .skip t :=
  congrArg Thin.skip (compId t)

private theorem mathEq (o : ArithOp) (x y : Eval) (s : Locals Γ) (k : Next Γ Δ) :
    math o x y s k = (x s fun i v => asWord v fun j t a => do
      check .uint256 t
      let ij := i.comp j
      y (shift ij s) fun m w => asWord w fun n u b => do
        check .uint256 u
        let mn := m.comp n
        let d ← k (.skip (ij.comp mn)) (.word .uint256 (var .here))
        return mathBody o (rename mn a) b d) := by
  cases o <;> rfl

private theorem mathSim (o : ArithOp)
    (ok : Admission.extraSafe (.binary o) (.cons x (.cons y .nil)) = true)
    (l : Sim w (expr w.tables x false) (source x))
    (r : Sim w (expr w.tables y false) (source y)) :
    Sim w (math o (expr w.tables x false) (expr w.tables y false)) (mathSource o (source x) (source y)) := by
  intro Γ Δ s ρ sync k d fuel out h run
  change math o (expr w.tables x false) (expr w.tables y false) s k = .ok d at h
  rw [mathEq o (expr w.tables x false) (expr w.tables y false) s k] at h
  rcases l s ρ sync _ d fuel out h run with ⟨err,stop⟩ | ⟨A,i,v,_,ρ₁,X,kx,sx,ex,hx,rx⟩
  · exact .inl ⟨mathFail o (.inl err),stop⟩
  dsimp only at kx
  obtain ⟨B,j,t,p,_,ρ₂,ky,sy,hp,ry⟩ := asWord_ok (w := w) hx kx rx
  have si : (i.comp j).select ρ₂ = ρ := by rw [Thin.selectComp,sy,sx]
  obtain rfl : t = .uint256 := by cases t <;> first | rfl | cases ky
  simp only [check,↓reduceIte,Bind.bind,Except.bind] at ky
  rcases r _ ρ₂ (sync.shift _ si) _ _ fuel out ky ry with
    ⟨err,stop⟩ | ⟨A',m,v',_,ρ₃,Y,kz,sz,ey,hy,rz⟩
  · exact .inl ⟨mathFail o (.inr ⟨⟨_,ex⟩,err⟩),stop⟩
  dsimp only at kz
  obtain ⟨B',n,u,q,_,ρ₄,ko,so,hq,ro⟩ := asWord_ok (w := w) hy kz rz
  obtain rfl : u = .uint256 := by cases u <;> first | rfl | cases ko
  have sm : (m.comp n).select ρ₄ = ρ₂ := by rw [Thin.selectComp,so,sz]
  have hl : Represents .uint256 (prod (rename (m.comp n) p) ρ₄) X := by rw [prod_rename,sm]; exact hp
  have se : ((i.comp j).comp (m.comp n)).select ρ₄ = ρ := by rw [Thin.selectComp,sm,si]
  rw [hl.nat] at ex
  rw [hq.nat] at ey
  apply Outcome.weaken se
  apply mathRun ok hl.1 hq.1 ex ey _ ro
  dsimp only
  rw [compSkipId]
  exact ko

private theorem modOk {z : Stele.Expr} {n : Int}
    (h : Stele.evalExpr? w.cfg w.fr w.evm z = .ok (.int n)) :
    Stele.evalExpr? w.cfg w.fr w.evm (modular z) = .ok (.int (n % wordMod)) := by
  rw [modular,Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),h,Stele.evalExpr?]
  change Stele.evalBinaryOp? .mod (.int n) (.int wordMod) = _
  rfl

private theorem wrapSim {o : BinaryOp}
    (allowed : o = .add ∨ o = .sub ∨ o = .mul)
    (l : Sim w (expr w.tables x false) (source x))
    (r : Sim w (expr w.tables y false) (source y)) :
    Sim w (strictOp o false (expr w.tables x false) (expr w.tables y false))
      (modular (.binary (bin o) (source x) (source y))) := by
  have na : bin o ≠ .and := by rcases allowed with rfl|rfl|rfl <;> decide
  have nr : bin o ≠ .or := by rcases allowed with rfl|rfl|rfl <;> decide
  apply strictSimWith l r (fun err => modFail (strictError na nr err))
  intro Γ Δ ρ t u k a b X Y d fuel out ha hb ex ey h run
  obtain ⟨rfl,rfl⟩ : t = .uint256 ∧ u = .uint256 := by
    rcases allowed with rfl|rfl|rfl <;> cases t <;> cases u <;> first | exact ⟨rfl,rfl⟩ | cases h
  rw [ha.nat] at ex
  rw [hb.nat] at ey
  let i := (show Nat from prod a ρ)
  let j := (show Nat from prod b ρ)
  have eval : Stele.evalExpr? w.cfg w.fr w.evm (.binary (bin o) (source x) (source y)) =
      Stele.evalBinaryOp? (bin o) (.int i) (.int j) := by
    rw [Stele.evalExpr?.eq_23 _ _ _ _ _ _ na nr,ex,ey]; rfl
  rcases allowed with rfl|rfl|rfl
  · simp only [binary, Bind.bind, Except.bind, check,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .add (pair a b))) <;> rw [he] at h <;> cases h
    change Stele.evalExpr? _ _ _ _ = Stele.EvalResult.ok (Stele.Value.int ((i : Int) + j)) at eval
    rw [modOk eval,← Nat.cast_add,← Int.natCast_emod]
    exact Outcome.uint he run (prod_add _ _ _) (Nat.mod_lt _ (by decide))
  · simp only [binary, Bind.bind, Except.bind, check,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .sub (pair a b))) <;> rw [he] at h <;> cases h
    change Stele.evalExpr? _ _ _ _ = Stele.EvalResult.ok (Stele.Value.int ((i : Int) - j)) at eval
    have le : j ≤ wordMod + i := Nat.le_trans (Nat.le_of_lt hb.1) (Nat.le_add_right _ _)
    have sub : ((i : Int) - j) % wordMod = ↑((wordMod + i - j) % wordMod) := by
      rw [Int.natCast_emod,Int.ofNat_sub le,Nat.cast_add,add_sub_assoc,Int.add_emod_left]
    rw [modOk eval,sub]
    refine Outcome.uint (p := prim .sub (pair a b)) he run ?_ (Nat.mod_lt _ (by decide))
    rw [prod_prim,prod_pair]
    change wrap256 (wordMod + wrap256 (prod a ρ) - wrap256 (prod b ρ)) = _
    rw [wrap256_of_lt ha.1,wrap256_of_lt hb.1]; rfl
  · simp only [binary, Bind.bind, Except.bind, check,↓reduceIte] at h
    cases he : k (.id _) (.word .uint256 (prim .mul (pair a b))) <;> rw [he] at h <;> cases h
    change Stele.evalExpr? _ _ _ _ = Stele.EvalResult.ok (Stele.Value.int ((i : Int) * j)) at eval
    rw [modOk eval,← Nat.cast_mul,← Int.natCast_emod]
    exact Outcome.uint he run (prod_mul _ _ _) (Nat.mod_lt _ (by decide))

private theorem castBytes (w : EVM.Word) :
    Stele.castValue? (.fixedBytes ⟨31,by decide⟩ (EVM.Word.toBytesBE w))
      (.elem (.int Reuse.uint256Int)) = some (.int (Int.ofNat w.toNat)) := by
  have be : EVM.Word.toBytesBE w = beBytes 32 w.toNat := by
    have eq := congrArg (fun b => b.data.toList) (EvmBridge.word_bytes w)
    simpa [EVM.Word.toBytesBE,Ethereum.UInt256.toByteArray,BE,ByteArray.zeroes] using eq
  have bv : Stele.fixedBytesValid ⟨31,by decide⟩ (EVM.Word.toBytesBE w) = true := by
    rw [be,Stele.fixedBytesValid,length_beBytes]; rfl
  have val : Stele.fixedBytesToNat? ⟨31,by decide⟩ (EVM.Word.toBytesBE w) = some w.toNat := by
    rw [Stele.fixedBytesToNat?,if_pos bv,be,Ethereum.fromBytesBigEndian,Function.comp_apply,
      EvmBridge.fromBytes_readBE,length_beBytes,readBE_word,wrap256_of_lt (show w.toNat < wordMod from w.val.isLt)]
  change (match Stele.fixedBytesToNat? ⟨31,by decide⟩ (EVM.Word.toBytesBE w) with
    | some k => some (.int (Int.ofNat k))
    | none => none) = (some (.int (Int.ofNat w.toNat)) : Option Stele.Value)
  rw [val]

private theorem castHash {e : Stele.Expr} {v : EVM.Word}
    (h : Stele.evalExpr? w.cfg w.fr w.evm e =
      .ok (.fixedBytes ⟨31,by decide⟩ (EVM.Word.toBytesBE v))) :
    Stele.evalExpr? w.cfg w.fr w.evm (.cast e (.elem (.int Reuse.uint256Int))) =
      .ok (.int (Int.ofNat v.toNat)) := by
  rw [Stele.evalExpr?,h]; simp only [Bind.bind,Stele.EvalResult.bind,castBytes]
  rfl

private theorem queryOk (q : Query) {a : Nat} {v : Stele.Value} {e : Stele.Expr}
    (rep : Represents q.input a v) (h : Stele.evalExpr? w.cfg w.fr w.evm e = .ok v) :
    Stele.evalExpr? w.cfg w.fr w.evm (querySource q e) =
      .ok (.int (Int.ofNat (w.st.query q a))) := by
  rw [w.queries]
  have same : Calls.Aligned w.evm w.evm := ⟨rfl,rfl,rfl⟩
  cases q
  case blockhash =>
    rw [rep.nat] at h
    exact castHash (same.blockhash h)
  all_goals
    obtain ⟨lt,rfl⟩ := rep.address
    have ha : (Ethereum.AccountAddress.ofNat a).val = a := Nat.mod_eq_of_lt lt
  · have eq := (same.balanceOf h).2
    rw [ha] at eq; exact eq
  · have eq := (same.extCodeSize h).2
    rw [ha] at eq; exact eq
  · have eq := (same.extCodeHash h).2
    rw [ha] at eq; exact castHash eq

private theorem querySim (mode : Bool) (q : Query) (h : Sim w (expr w.tables x false) (source x)) :
    Sim w (expr w.tables (.extra (.query q) (.cons x .nil)) mode)
      (source (.extra (.query q) (.cons x .nil))) := by
  intro Γ Δ s ρ sync k d fuel out ok run
  change expr w.tables x false s (fun i v => asWord v fun j t p => do
    check q.input t
    return call (.inr (.inr (.extra (.query q)))) p
      (← k (.skip (i.comp j)) (.word .uint256 (var .here)))) = .ok d at ok
  change Outcome w k ρ (Stele.evalExpr? w.cfg w.fr w.evm (querySource q (source x))) fuel out
  rcases h s ρ sync _ d fuel out ok run with ⟨err,stop⟩ | ⟨A,i,v,_,ρ₁,X,kx,sx,ex,hx,rx⟩
  · refine .inl ⟨?_,stop⟩
    cases q <;> rw [querySource,Stele.evalExpr?]
    all_goals first | rw [err]; rfl | rw [Stele.evalExpr?,err]; rfl
  dsimp only at kx
  obtain ⟨B,j,t,p,_,ρ₂,ky,sy,hp,ry⟩ := asWord_ok (w := w) hx kx rx
  obtain rfl : t = q.input := by
    unfold check at ky
    split at ky
    · exact Eq.symm (by assumption)
    · cases ky
  have si : (i.comp j).select ρ₂ = ρ := by rw [Thin.selectComp,sy,sx]
  rw [queryOk (w := w) q hp ex]
  simp only [check,Bind.bind,Except.bind,↓reduceIte] at ky
  cases he : k (.skip (i.comp j)) (.word .uint256 (var .here)) <;> rw [he] at ky <;> cases ky
  apply Outcome.weaken si
  refine answer (.inr (.inr (.extra (.query q)))) p
    ⟨w.st.query q (prod p ρ₂),Nat.mod_lt _ (by decide)⟩ ?_ ?_ ry
  · cases w.p <;> rfl
  · rw [compSkipId]; exact he

private theorem notSim (mode : Bool) (h : Sim w (expr w.tables x false) (source x)) :
    Sim w (expr w.tables (.extra .bitNot (.cons x .nil)) mode)
      (source (.extra .bitNot (.cons x .nil))) := by
  intro Γ Δ s ρ sync k d fuel out ok run
  change expr w.tables x false s (fun i v => asWord v fun j t p => do
    check .uint256 t
    return call (.inr (.inr (.extra .bitNot))) p
      (← k (.skip (i.comp j)) (.word .uint256 (var .here)))) = .ok d at ok
  rw [srcBitNot,Stele.evalExpr?]
  rcases h s ρ sync _ d fuel out ok run with ⟨err,stop⟩ | ⟨A,i,v,_,ρ₁,X,kx,sx,ex,hx,rx⟩
  · rw [err]; exact .inl ⟨rfl,stop⟩
  dsimp only at kx
  obtain ⟨B,j,t,p,_,ρ₂,ky,sy,hp,ry⟩ := asWord_ok (w := w) hx kx rx
  obtain rfl : t = .uint256 := by cases t <;> first | rfl | cases ky
  have si : (i.comp j).select ρ₂ = ρ := by rw [Thin.selectComp,sy,sx]
  rw [hp.nat] at ex
  rw [ex]
  simp only [Bind.bind,Stele.EvalResult.bind,bitNot_ok hp.1,Stele.EvalResult.ofOption]
  simp only [check,Bind.bind,Except.bind,↓reduceIte] at ky
  cases he : k (.skip (i.comp j)) (.word .uint256 (var .here)) <;> rw [he] at ky <;> cases ky
  apply Outcome.weaken si
  refine answer (.inr (.inr (.extra .bitNot))) p _ ?_ ?_ ry
  · cases w.p <;> rfl
  · rw [compSkipId]; exact he

private theorem castSame {n : Nat} {t : Frontend.Stele.Ty} {x : Stele.Value}
    (h : Represents t n x) : Stele.castValue? x (.elem (scalarName t)) = some x := by
  cases t with
  | uint256 =>
    rw [h.nat]
    change some (Stele.Value.int (Stele.normalizeInt Reuse.uint256Int n)) = _
    rw [normal_small h.1]; rfl
  | address => rw [h.address.2]; rfl
  | bool => rcases h.bool with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

private theorem castAddr (i : Int) :
    Stele.castValue? (.int i) (.elem .address) =
      if i < 0 then none else some (.address (.ofNat i.toNat)) := rfl

private theorem castInt (a : Ethereum.AccountAddress) :
    Stele.castValue? (.address a) (.elem (.int Reuse.uint256Int)) =
      if a.toNat < EVM.twoPow 256 then some (.int (Int.ofNat a.toNat)) else none := rfl

private theorem castSim (mode : Bool) (target : Frontend.Stele.Ty)
    (h : Sim w (expr w.tables x false) (source x)) :
    Sim w (expr w.tables (.extra (.cast target) (.cons x .nil)) mode)
      (source (.extra (.cast target) (.cons x .nil))) := by
  intro Γ Δ s ρ sync k d fuel out ok run
  change castWord target (expr w.tables x false) s k = .ok d at ok
  unfold castWord at ok
  rw [srcCast,Stele.evalExpr?]
  rcases h s ρ sync _ d fuel out ok run with ⟨err,stop⟩ | ⟨A,i,v,_,ρ₁,X,kx,sx,ex,hx,rx⟩
  · rw [err]; exact .inl ⟨rfl,stop⟩
  dsimp only at kx
  obtain ⟨B,j,t,p,z,ρ₂,ky,sy,hp,ry⟩ := asWord_ok (w := w) hx kx rx
  have si : (i.comp j).select ρ₂ = ρ := by rw [Thin.selectComp,sy,sx]
  rw [ex]
  simp only [Bind.bind,Stele.EvalResult.bind]
  by_cases same : target = t
  · subst target
    rw [if_pos rfl] at ky
    rw [castSame hp]
    exact .inr ⟨B,_,_,z,ρ₂,X,ky,si,rfl,hp,ry⟩
  have either : (target = .address ∧ t = .uint256) ∨ (target = .uint256 ∧ t = .address) := by
    cases target <;> cases t <;> try contradiction
    all_goals first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  let n := (show Nat from prod p ρ₂)
  rcases either with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hp.nat,scalarName,castAddr,if_neg (by omega)]
    refine .inr ⟨B,i.comp j,.word .address (prim .mod (pair p (lit (2^160)))),z,ρ₂,
      .address (.ofNat n),ky,si,rfl,?_,ry⟩
    rw [Rep,prod_prim,prod_pair,prod_lit]
    change Represents .address
      (if wrap256 (wrap256 (2^160)) = 0 then 0 else wrap256 n % wrap256 (wrap256 (2^160))) _
    have bound : n % 2^160 < 2^160 := Nat.mod_lt _ (by decide)
    rw [wrap256_idempotent,wrap256_of_lt (by decide : 2^160 < wordMod),if_neg (by decide),
      wrap256_of_lt hp.1,Represents,Decode.unpack,if_pos bound]
    refine ⟨Nat.lt_trans bound (by decide),?_⟩
    have eq : Ethereum.AccountAddress.ofNat (n % 2^160) = .ofNat n :=
      Fin.ext (Nat.mod_mod _ _)
    rw [eq]
  · obtain ⟨lt,rfl⟩ := hp.address
    have eq : (Ethereum.AccountAddress.ofNat (prod p ρ₂)).toNat = n := Nat.mod_eq_of_lt lt
    rw [scalarName,castInt,eq,if_pos (show n < EVM.twoPow 256 from hp.1)]
    exact .inr ⟨B,i.comp j,.word .uint256 p,z,ρ₂,.int n,ky,si,rfl,⟨hp.1,rfl⟩,ry⟩

private theorem envSim (w : Context) (f : Frontend.Stele.Field) (mode : Bool) :
    Sim w (expr w.tables (.extra (.env f) .nil) mode) (source (.extra (.env f) .nil)) := by
  have h := w.extra.2.2.2 f
  have rep : Represents (addressField f) (wrap256 (w.st.aux.read f))
      (Stele.envValue w.evm (fieldName f)) := by cases f <;> exact h
  intro Γ Δ s ρ
  exact readSim w (.inr (.inr (.extra (.env f)))) (addressField f) _ rep
    (by cases w.p <;> rfl) (by rw [srcEnv,Stele.evalExpr?]; rfl) s ρ

theorem extraSim (w : Context) (o : ExtraOp) {ks : Keys}
    (ok : Admission.checkedIn w.b (.extra o ks) = true)
    (hs : KeySound w ks) (mode : Bool) (nt : ∀ d, o ≠ .transient d) :
    Sim w (expr w.tables (.extra o ks) mode) (source (.extra o ks)) := by
  cases o with
  | transient d => exact (nt d rfl).elim
  | env f =>
    cases ks with
    | nil => exact envSim w f mode
    | cons => intro Γ Δ s ρ sync k d fuel out bad; cases bad
  | ctorLocal name =>
    cases ks with
    | cons => intro Γ Δ s ρ sync k d fuel out bad; cases bad
    | nil =>
      intro Γ Δ s ρ sync k d fuel out el run
      change (findVar s (.immutable name) >>= fun v => k (.id _) (.word v.1.ty (var v.2))) = .ok d at el
      cases h : findVar s (.immutable name) <;> rw [h] at el
      · cases el
      next a =>
        obtain ⟨x,found,rep⟩ := sync.find h
        refine .inr ⟨Γ,.id _,.word a.1.ty (var a.2),d,ρ,x,el,Thin.selectId _,?_,?_,run⟩
        · change Stele.evalExpr? w.cfg w.fr w.evm (.immutable name) = .ok x
          change w.fr.immutables.get? name = some x at found
          rw [Stele.evalExpr?,found]; rfl
        · rw [Rep,prod_var]; exact rep
  | immutable name =>
    cases ks with
    | cons => intro Γ Δ s ρ sync k d fuel out bad; cases bad
    | nil =>
      have h := Bool.and_eq_true_iff.mp ok
      obtain ⟨ctor,mem⟩ := Bool.and_eq_true_iff.mp h.1
      obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp mem
      obtain ⟨v,eq,rep⟩ := w.extra.1 (by simpa using ctor) d (List.mem_of_find?_eq_some found)
      have nm := List.find?_some found
      simp only [beq_iff_eq] at nm
      subst name
      intro Γ Δ s ρ sync k z fuel out el run
      have runTime : w.b.ctor = false := by simpa using ctor
      conv at el => lhs; whnf
      simp only [Evaluation.tables,found,pure_bind] at el
      rw [runTime] at el
      exact readSim w (.inr (.inr (.extra (.immutable d.name)))) d.ty _ rep
        (by cases w.p <;> rfl) (by rw [srcImm,Stele.evalExpr?,eq]; rfl) s ρ sync k z fuel out el run
  | cast t =>
    rcases ks with _|⟨x,_|⟨_,_⟩⟩
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · exact castSim mode t hs.1
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
  | query q =>
    rcases ks with _|⟨x,_|⟨_,_⟩⟩
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · exact querySim mode q hs.1
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
  | bitNot =>
    rcases ks with _|⟨x,_|⟨_,_⟩⟩
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · exact notSim mode hs.1
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
  | binary op =>
    rcases ks with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · have h := Bool.and_eq_true_iff.mp (show (Admission.extraSafe (.binary op) (.cons x (.cons y .nil)) &&
        Admission.checkedKeysIn w.b (.cons x (.cons y .nil))) = true from ok)
      intro Γ Δ s ρ
      have result := mathSim op h.1 hs.1 hs.2.1 (Δ := Δ) s ρ
      cases op <;> exact result
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
  | wrapping op =>
    rcases ks with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · cases op <;> first
      | exact wrapSim (o := .add) (.inl rfl) hs.1 hs.2.1
      | exact wrapSim (o := .sub) (.inr (.inl rfl)) hs.1 hs.2.1
      | exact wrapSim (o := .mul) (.inr (.inr rfl)) hs.1 hs.2.1
      | intro Γ Δ s ρ sync k d fuel out bad; cases bad
    · intro Γ Δ s ρ sync k d fuel out bad; cases bad

end SteleBridge.Elab
