import Backend.Evm.Steps
import Mathlib.Tactic.FinCases

/-! Gas accounting for symbolic dispatchers. An evaluated prefix factors
any terminating execution into its actual debit and a residual path. -/

namespace SteleBridge
open Sonatina

set_option backward.match.sparseCases false in
def hops (cd : CallData) (code : List Opcode) : Nat → Machine → Option (Nat × Machine)
  | 0, m => some (0, m)
  | fuel+1, m =>
    match m.step cd code with
    | some (.next n) => (hops cd code fuel n).map fun p => (m.gasBound code + p.1, p.2)
    | _ => none

variable {cd : CallData} {code : List Opcode} {m : Machine} {g : Nat} {out : Outcome}

theorem prefixGas (path : Machine.Ends cd code m g out) (n k : Nat) (finish : Machine)
    (ev : hops cd code n m = some (k,finish)) :
    ∃ g', g = k + g' ∧ Machine.Ends cd code finish g' out := by
  induction path generalizing n k with
  | halt step =>
    cases n with
    | zero => cases ev; exact ⟨_, (Nat.zero_add _).symm, .halt step⟩
    | succ n => rw [hops,step] at ev; contradiction
  | @step m next _ _ step path ih =>
    cases n with
    | zero => cases ev; exact ⟨_, (Nat.zero_add _).symm, .step step path⟩
    | succ n =>
      simp only [hops,step] at ev
      cases e : hops cd code n next with
      | none => rw [e] at ev; contradiction
      | some p =>
        obtain ⟨cost,last⟩ := p
        rw [e] at ev
        cases ev
        obtain ⟨g', paid, tail⟩ := ih n cost e
        exact ⟨g', by rw [paid, Nat.add_assoc], tail⟩

theorem splitGas (path : Machine.Ends cd code m g out)
    (n k pc addr dst b : Nat) (tail : List Nat) (w : World)
    (ev : hops cd code n m = some (k, ⟨pc,addr::b::tail,w⟩))
    (here : nth? code pc = some .jumpi) (target : jumpTarget code addr = some dst) :
    ∃ g', g = k + 10 + g' ∧
      ((b = 0 ∧ Machine.Ends cd code ⟨pc+1,tail,w⟩ g' out) ∨
       (b ≠ 0 ∧ Machine.Ends cd code ⟨dst,tail,w⟩ g' out)) := by
  obtain ⟨_, paid, rest⟩ := prefixGas path n k _ ev
  have step : ∀ {u : Step}, Machine.step cd code ⟨pc,addr::b::tail,w⟩ = some u →
      Step.next ⟨if b = 0 then pc+1 else dst, tail, w⟩ = u := by
    intro u hs
    unfold Machine.step at hs
    split at hs
    · rw [here] at hs
      by_cases hb : b = 0
      · simp only [Option.bind_some, Machine.exec, hb, if_pos, Machine.advance,
          Machine.bounded] at hs
        split at hs <;> cases hs
        rw [if_pos hb]
      · simp only [Option.bind_some, Machine.exec, if_neg hb, Machine.jumpTo,
          target, Option.map_some, Machine.bounded] at hs
        split at hs <;> cases hs
        rw [if_neg hb]
    · contradiction
  cases rest with
  | halt hs => cases step hs
  | step hs last =>
    cases step hs
    simp only [Machine.gasBound, here] at paid
    refine ⟨_, (paid.trans (Nat.add_assoc _ _ _).symm), ?_⟩
    split at last
    · exact .inl ⟨by assumption,last⟩
    · exact .inr ⟨by assumption,last⟩

theorem splitAny (path : Machine.Ends cd code m g out)
    (n k pc addr dst : Nat) (tail : List Nat) (w : World)
    (ev : ∃ b, hops cd code n m = some (k, ⟨pc,addr::b::tail,w⟩))
    (here : nth? code pc = some .jumpi) (target : jumpTarget code addr = some dst) :
    ∃ g', g = k + 10 + g' ∧
      (Machine.Ends cd code ⟨pc+1,tail,w⟩ g' out ∨ Machine.Ends cd code ⟨dst,tail,w⟩ g' out) := by
  obtain ⟨b,h⟩ := ev
  obtain ⟨g',eq,ac⟩ := splitGas path n k pc addr dst b tail w h here target
  exact ⟨g',eq,ac.imp And.right And.right⟩

theorem costEq (path : Machine.Ends cd code m g out) (n k : Nat)
    (h : ∃ r, Machine.run cd code n m = some (k,r)) : g = k := by
  obtain ⟨r,e⟩ := h
  exact (path.det (Machine.run_sound n m k r e)).1


theorem costEq' (path : Machine.Ends cd code m g out) (n k : Nat)
    (h : (Machine.run cd code n m).map Prod.fst = some k) : g = k := by
  apply costEq path n k
  cases hr : Machine.run cd code n m with
  | none => rw [hr] at h; contradiction
  | some pair =>
    obtain ⟨cost,r⟩ := pair
    rw [hr] at h
    cases h
    exact ⟨r,rfl⟩

section
open Lean

private def index (n i : Nat) : Fin (n + 1) :=
  ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def quoteIndex {n : Nat} (i : Fin (n + 1)) : Expr :=
  mkApp2 (mkConst ``index) (toExpr n) (toExpr i.val)

/-- Quote the emitted instructions for open symbolic evaluation. The caller
proves equality to the compiler output separately by kernel reduction. -/
def quoteCode (ops : List Opcode) : Expr :=
  let xs := ops.map fun op =>
    match op with
    | .pushSymbol name => mkApp (mkConst ``Opcode.pushSymbol) (toExpr name)
    | .push w v => mkApp2 (mkConst ``Opcode.push) (quoteIndex w) (toExpr v)
    | .dup i => mkApp (mkConst ``Opcode.dup) (quoteIndex i)
    | .swap i => mkApp (mkConst ``Opcode.swap) (quoteIndex i)
    | .log i => mkApp (mkConst ``Opcode.log) (quoteIndex i)
    | .host op => mkApp (mkConst ``Opcode.host) (mkConst (match op with
      | .call => ``HostOp.call
      | .staticcall => ``HostOp.staticcall
      | .delegatecall => ``HostOp.delegatecall
      | .returndatasize => ``HostOp.returndatasize
      | .returndatacopy => ``HostOp.returndatacopy
      | .gas => ``HostOp.gas
      | .balance => ``HostOp.balance
      | .extcodesize => ``HostOp.extcodesize
      | .extcodehash => ``HostOp.extcodehash
      | .blockhash => ``HostOp.blockhash))
    | .plain op => mkApp (mkConst ``Opcode.plain) (mkConst (match op with
      | .sdiv => ``PlainOp.sdiv
      | .smod => ``PlainOp.smod
      | .signextend => ``PlainOp.signextend
      | .slt => ``PlainOp.slt
      | .sgt => ``PlainOp.sgt
      | .and => ``PlainOp.and
      | .or => ``PlainOp.or
      | .xor => ``PlainOp.xor
      | .not => ``PlainOp.not
      | .byteAt => ``PlainOp.byteAt
      | .shl => ``PlainOp.shl
      | .shr => ``PlainOp.shr
      | .sar => ``PlainOp.sar
      | .address => ``PlainOp.address
      | .origin => ``PlainOp.origin
      | .gasprice => ``PlainOp.gasprice
      | .coinbase => ``PlainOp.coinbase
      | .timestamp => ``PlainOp.timestamp
      | .number => ``PlainOp.number
      | .prevrandao => ``PlainOp.prevrandao
      | .gaslimit => ``PlainOp.gaslimit
      | .chainid => ``PlainOp.chainid
      | .basefee => ``PlainOp.basefee
      | .add => ``PlainOp.add
      | .mul => ``PlainOp.mul
      | .sub => ``PlainOp.sub
      | .div => ``PlainOp.div
      | .mod => ``PlainOp.mod
      | .lt => ``PlainOp.lt
      | .gt => ``PlainOp.gt
      | .eq => ``PlainOp.eq
      | .iszero => ``PlainOp.iszero
      | .caller => ``PlainOp.caller
      | .callvalue => ``PlainOp.callvalue
      | .calldataload => ``PlainOp.calldataload
      | .calldatasize => ``PlainOp.calldatasize
      | .pop => ``PlainOp.pop))
    | .codesize => mkConst ``Opcode.codesize
    | .codecopy => mkConst ``Opcode.codecopy
    | .selfbalance => mkConst ``Opcode.selfbalance
    | .exp => mkConst ``Opcode.exp
    | .tload => mkConst ``Opcode.tload
    | .tstore => mkConst ``Opcode.tstore
    | .stop => mkConst ``Opcode.stop
    | .keccak256 => mkConst ``Opcode.keccak256
    | .mload => mkConst ``Opcode.mload
    | .mstore => mkConst ``Opcode.mstore
    | .sload => mkConst ``Opcode.sload
    | .sstore => mkConst ``Opcode.sstore
    | .jump => mkConst ``Opcode.jump
    | .jumpi => mkConst ``Opcode.jumpi
    | .jumpdest => mkConst ``Opcode.jumpdest
    | .push0 => mkConst ``Opcode.push0
    | .ret => mkConst ``Opcode.ret
    | .revert => mkConst ``Opcode.revert

  let op := mkConst ``Opcode
  let cons := mkApp (mkConst ``List.cons [.zero]) op
  xs.foldr (mkApp2 cons) (mkApp (mkConst ``List.nil [.zero]) op)

end


open Lean Meta Elab Tactic in
/-- Supply reflexivity directly to the kernel for large symbolic traces. -/
macro "exactRefl" : tactic => `(tactic| run_tac do
  let g ← getMainGoal
  let some (_, lhs, _) := (← g.getType).eq? | throwError "expected equality"
  g.assign (← mkEqRefl lhs)
  replaceMainGoal [])

end SteleBridge
