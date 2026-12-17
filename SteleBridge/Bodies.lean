import SteleBridge.ABI

/-! Source executions after successful ABI decoding. The arithmetic statements
use natural inputs and results, with no wrapping inside Stele's integer evaluator. -/

namespace SteleBridge.Bodies
open Stele ABI

noncomputable abbrev args (name : String) (n : Nat) := (∅ : Store).insert name (.int n)

private theorem intEq (x y : Int) : evalBinaryOp? .eq (.int x) (.int y) =
    .ok (.bool (Value.int x == Value.int y)) := rfl

private theorem intLt (x y : Int) : evalBinaryOp? .lt (.int x) (.int y) =
    .ok (.bool (x < y)) := rfl

private theorem intAdd (x y : Int) : evalBinaryOp? .add (.int x) (.int y) =
    .ok (.int (x + y)) := rfl

private theorem intMul (x y : Int) : evalBinaryOp? .mul (.int x) (.int y) =
    .ok (.int (x * y)) := rfl

private theorem nonpayable {cfg : Config} {frame : Frame} {evm : EVM.State}
    (h : evm.executionEnv.weiValue.toNat = 0) :
    ExecStmt cfg frame evm (.require (.binary .eq (.env .callvalue) (.intLit 0))) (.ok frame evm) := by
  apply ExecStmt.requireTrue
  have e : (Value.int (Int.ofNat evm.executionEnv.weiValue.val) == Value.int 0) = true := by
    change (Value.int (Int.ofNat evm.executionEnv.weiValue.toNat) == Value.int 0) = true
    rw [h]; rfl
  simp only [evalExpr?, EvalResult.bind, bind, pure, envValue, intEq, e]

private theorem paid {cfg : Config} {contract : ContractDecl} {evm : EVM.State}
    {locals : Store} {rest : List Stmt} (h : evm.executionEnv.weiValue.toNat ≠ 0) :
    ExecTransitionBody cfg contract evm locals
      (.require (.binary .eq (.env .callvalue) (.intLit 0)) :: rest) .reverted := by
  refine ExecFuncBody.execBlockRevert (.consRevert (.requireFalse ?_))
  have e : (Value.int (Int.ofNat evm.executionEnv.weiValue.val) == Value.int 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    exact h (Int.ofNat.inj (Value.int.inj eq))
  simp only [evalExpr?, EvalResult.bind, bind, pure, envValue, intEq, e]

theorem truth (evm : EVM.State) (h : evm.executionEnv.weiValue.toNat = 0) :
    ∃ frame, ExecTransitionBody truthConfig truthContract evm ∅ truthTransition.body
      (.returned frame evm (some [.bool true])) := by
  refine ⟨_, ExecFuncBody.execBlockRet (.consNormal (nonpayable h) (.consReturn (.return ?_)))⟩
  simp only [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]

theorem truthPaid (evm : EVM.State) (h : evm.executionEnv.weiValue.toNat ≠ 0) :
    ExecTransitionBody truthConfig truthContract evm ∅ truthTransition.body .reverted :=
  paid h

theorem powPaid (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat ≠ 0) :
    ExecTransitionBody powConfig Pow.powContract evm (args "n" n) Pow.powTransition.body .reverted :=
  paid h

theorem fPaid (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat ≠ 0) :
    ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.fTransition.body .reverted :=
  paid h

theorem gPaid (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat ≠ 0) :
    ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.gTransition.body .reverted :=
  paid h

private theorem unmodified (L : Store) {k a : Ident} (v : Value) (h : (k == a) = false) :
    (L.insert k v).get? a = L.get? a := by
  simp [Std.HashMap.getElem?_insert, h]

private def rounds : Stmt :=
  .while (.binary .lt (.var "i") (.var "n"))
    [.letDecl "r" (some Pow.uint256) (.binary .mul (.var "r") (.intLit 2)),
     .letDecl "i" (some Pow.uint256) (.binary .add (.var "i") (.intLit 1))]

/-- The loop keeps `r = 2^i` while `left` counts down to zero. -/
private theorem loop (evm : EVM.State) (n i left : Nat) (locals : Store)
    (hn : locals.get? "n" = some (.int n)) (hi : locals.get? "i" = some (.int i))
    (hr : locals.get? "r" = some (.int ((2 ^ i : Nat) : Int))) (rank : i + left = n) :
    ∃ next, ExecStmt powConfig {contract := Pow.powContract, locals} evm rounds
      (.ok {contract := Pow.powContract, locals := next} evm) ∧
      next.get? "r" = some (.int ((2 ^ n : Nat) : Int)) := by
  induction left generalizing i locals with
  | zero =>
    simp only [Nat.add_zero] at rank
    subst i
    refine ⟨locals, .whileFalse ?_, hr⟩
    simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, hi, hn, intLt]; simp
  | succ k ih =>
    let next := (locals.insert "r" (.int ((2 ^ (i + 1) : Nat) : Int))).insert "i" (.int (↑(i + 1 : Nat)))
    obtain ⟨last, run, val⟩ := ih (i + 1) next
      (by unfold next; rw [unmodified _ _ (by decide), unmodified _ _ (by decide), hn])
      (by simp [next])
      (by unfold next; rw [unmodified _ _ (by decide)]; simp) (by omega)
    refine ⟨last, .whileTrue ?_ (.consNormal (.letDecl ?_) (.consNormal (.letDecl ?_) .nil)) run, val⟩
    · have lt : i < n := by omega
      simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, hi, hn, intLt]; simp [lt]
    · simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, hr, intMul]; simp [pow_succ]
    · simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind,
        unmodified (k := "r") (a := "i") _ _ (by decide), hi, intAdd]; simp

theorem pow (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (small : n < 256) :
    ∃ frame, ExecTransitionBody powConfig Pow.powContract evm (args "n" n) Pow.powTransition.body
      (.returned frame evm (some [.int ((2 ^ n : Nat) : Int)])) := by
  let start := ((args "n" n).insert "r" (.int 1)).insert "i" (.int 0)
  obtain ⟨last, run, val⟩ := loop evm n 0 n start
    (by unfold start; rw [unmodified _ _ (by decide), unmodified _ _ (by decide)]; simp [args])
    (by simp [start])
    (by unfold start; rw [unmodified _ _ (by decide)]; simp) (by omega)
  refine ⟨_, ExecFuncBody.execBlockRet (.consNormal (nonpayable h) (.consNormal (.requireTrue ?_)
    (.consNormal (.letDecl ?_) (.consNormal (.letDecl ?_) (.consNormal run
      (.consReturn (.return ?_)))))))⟩
  · simp [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure, args, intLt, small]
  · simp [evalExpr?, pure]
  · simp [evalExpr?, pure]
  · simp only [evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure, val]

theorem powLarge (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (large : 256 ≤ n) :
    ExecTransitionBody powConfig Pow.powContract evm (args "n" n) Pow.powTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert (.consNormal (nonpayable h) (.consRevert (.requireFalse ?_)))
  simp [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure, args, intLt, large]

private theorem checked (evm : EVM.State) (n : Nat) :
    evalExpr? cConfig {contract := Reuse.cContract, locals := args "v" n} evm
      (.inRange Reuse.uint256Int (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1))) =
        if 2 * n + 1 < 2 ^ 256 then .ok (.int (↑(2 * n + 1 : Nat))) else .revert := by
  have eq : (n : Int) * 2 + 1 = ↑(2 * n + 1 : Nat) := by omega
  have hv : (args "v" n).get? "v" = some (.int n) := by simp [args]
  have arg : evalExpr? cConfig {contract := Reuse.cContract, locals := args "v" n} evm
      (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1)) =
      .ok (.int (↑(2 * n + 1 : Nat))) := by
    simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, hv, intMul, intAdd, eq]
  rw [evalExpr?.eq_26, arg]
  let x : Int := ↑(2 * n + 1 : Nat)
  change (if (decide (x < 0) || decide (x ≥ 2 ^ 256)) then EvalResult.revert else .ok (Value.int x)) = _
  unfold x
  split_ifs <;> simp_all <;> omega

theorem f (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (small : 2 * n + 1 < 2 ^ 256) :
    ∃ frame, ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.fTransition.body
      (.returned frame evm (some [.int (↑(2 * n + 1 : Nat))])) := by
  refine ⟨_, ExecFuncBody.execBlockRet (.consNormal (nonpayable h) (.consReturn (.return ?_)))⟩
  simp only [evalExprs?, checked, if_pos small, EvalResult.bind, bind, pure]

theorem fOverflow (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (large : 2 ^ 256 ≤ 2 * n + 1) :
    ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.fTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert (.consNormal (nonpayable h) (.consRevert (.returnRevert ?_)))
  simp only [evalExprs?, checked, if_neg (not_lt.mpr large), EvalResult.bind, bind, pure]

private noncomputable abbrev resumed (n : Nat) : Frame :=
  {contract := Reuse.cContract, locals := (args "v" n).insert "r" (.int (↑(2 * n + 1 : Nat)))}

private theorem resume (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (small : 2 * n + 1 < 2 ^ 256) :
    ExecStmt cConfig {contract := Reuse.cContract, locals := args "v" n} evm
      (.internalCall "f" [.var "v"] "r") (.ok (resumed n) evm) := by
  obtain ⟨_, body⟩ := f evm n h small
  refine ExecStmt.internalCallReturn (callee := Reuse.fTransition.toCallable)
    (locals := args "v" n) (argVals := [.int n]) (value := some [.int (↑(2 * n + 1 : Nat))])
    ?_ rfl rfl body
  simp [evalExpr?, evalExprs?, EvalResult.ofOption, EvalResult.bind, bind, pure, args]

theorem gOverflow (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (large : 2 ^ 256 ≤ 2 * n + 1) :
    ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.gTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert (.consNormal (nonpayable h)
    (.consRevert (.internalCallRevert (callee := Reuse.fTransition.toCallable)
      (locals := args "v" n) (argVals := [.int n]) ?_ rfl rfl (fOverflow evm n h large))))
  simp [evalExpr?, evalExprs?, EvalResult.ofOption, EvalResult.bind, bind, pure, args]

/-- A full-width Solidity storage leaf replaces the whole little-endian word. -/
private theorem wholeSlot (evm : EVM.State) (x : Nat) :
    storageLocStore evm Reuse.sLoc (.int x) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ (Ethereum.UInt256.ofNat x)) := by
  let v := Ethereum.UInt256.ofNat x
  have val : EVM.wordOfInt x = v := by
    rw [EVM.wordOfInt, if_neg (by omega)]
    rfl
  have bytes : (EVM.Word.toBytesLEWithSizeProof v).1 = (Sonatina.beBytes 32 v.toNat).reverse := by
    have h := congrArg (fun a : ByteArray => a.data.toList.reverse) (EvmBridge.word_bytes v)
    simpa [EVM.Word.toBytesLEWithSizeProof, Ethereum.UInt256.toByteArray, BE,
      Ethereum.toBytesBigEndian, ByteArray.zeroes] using h
  unfold storageLocStore storageLocWriteWord Reuse.sLoc
  simp only [valueToWord, val, bind, Option.bind, pure]
  congr 2
  apply congrArg Ethereum.UInt256.mk
  apply Fin.ext
  change Ethereum.fromBytes' (List.take (0 : Fin 32).val _ ++ List.take (32 : Fin 33).val _
        ++ List.drop ((0 : Fin 32).val + (32 : Fin 33).val) _) = v.toNat
  rw [show (0 : Fin 32).val = 0 from rfl, show (32 : Fin 33).val = 32 from rfl,
    List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by
      rw [(EVM.Word.toBytesLEWithSizeProof _).2]),
    List.append_nil, List.take_of_length_le (by rw [(EVM.Word.toBytesLEWithSizeProof v).2]),
    bytes, EvmBridge.fromBytes_readBE, Sonatina.length_beBytes, Sonatina.readBE_beBytes,
    Nat.mod_eq_of_lt (show v.toNat < 256 ^ 32 from v.val.isLt)]

private theorem assign (evm : EVM.State) (n : Nat) :
    assignStorageRef? cConfig (resumed n) evm .storage Reuse.sRef (.int (↑(2 * n + 1 : Nat))) =
      .ok (resumed n, Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩
        (Ethereum.UInt256.ofNat (2 * n + 1))) := by
  let slot : EvaledStorageRef := {base := "s"}
  have loc : solidityLeafLoc? cStorageLayout slot evm = some Reuse.sLoc := by rfl
  have base : (resumed n).locals.get? Reuse.sRef.base = none := by
    simp [args, Reuse.sRef]
  have er : evalStorageRef cConfig (resumed n) evm Reuse.sRef = .ok slot := by
    simp [slot, Reuse.sRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, bind, pure]
  have ty : storageTypeAt? (resumed n).contract.storage slot = some (.elem (.int Reuse.uint256Int)) := by
    simp [slot, Reuse.cContract, storageTypeAt?]
  have backend : cConfig.storageBackend = solidityStorageBackend cStorageLayout := rfl
  simp only [assignStorageRef?, resolveStorageRef?, base, er, ty, backend, solidityStorageBackend,
    solidityWriteStorage?, loc, wholeSlot, EvalResult.ofOption, EvalResult.bind, bind, pure]

private theorem resultLocal (evm : EVM.State) (n : Nat) :
    evalExpr? cConfig (resumed n) evm (.var "r") = .ok (.int (↑(2 * n + 1 : Nat))) := by
  simp [resumed, evalExpr?, EvalResult.ofOption]

theorem g (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (small : 2 * n + 1 < 2 ^ 256) (perm : evm.executionEnv.perm = true) :
    ∃ frame, ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.gTransition.body
      (.returned frame (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩
        (Ethereum.UInt256.ofNat (2 * n + 1))) none) :=
  ⟨_, ExecFuncBody.execBlockOK (.consNormal (nonpayable h) (.consNormal (resume evm n h small)
    (.consNormal (.assign (.inr perm) (resultLocal evm n) (assign evm n)) .nil)))⟩

theorem gStatic (evm : EVM.State) (n : Nat) (h : evm.executionEnv.weiValue.toNat = 0)
    (small : 2 * n + 1 < 2 ^ 256) (perm : evm.executionEnv.perm = false) :
    ExecTransitionBody cConfig Reuse.cContract evm (args "v" n) Reuse.gTransition.body .staticViolation :=
  ExecFuncBody.execBlockStatic (.consNormal (nonpayable h) (.consNormal (resume evm n h small)
    (.consStatic (.assignStatic (resultLocal evm n) (assign evm n) perm))))

end SteleBridge.Bodies
