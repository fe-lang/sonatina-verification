import Backend.Evm.EvmCode
import Ethereum.Semantics

/-! Correspondence between emitted instructions and the pinned Cancun instruction set. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

def codeBytes (code : List Opcode) : ByteArray := ⟨(encode code).toArray⟩

set_option backward.match.sparseCases false in
/-- Opcodes whose execution requires no external state, hash oracle or call data. -/
def B1 : Opcode → Prop
  | .plain .caller | .plain .callvalue | .plain .calldatasize | .plain .calldataload
  | .plain .address
  | .plain .origin
  | .plain .gasprice
  | .plain .coinbase
  | .plain .timestamp
  | .plain .number
  | .plain .prevrandao
  | .plain .gaslimit
  | .plain .chainid
  | .plain .basefee
  | .host _ | .pushSymbol _ | .selfbalance | .codesize | .codecopy | .tload | .tstore
  | .sload | .sstore | .keccak256 | .log _ => False
  | _ => True

def pushOp (w : Fin 32) : Operation.POp :=
  ([.PUSH1, .PUSH2, .PUSH3, .PUSH4, .PUSH5, .PUSH6, .PUSH7, .PUSH8,
    .PUSH9, .PUSH10, .PUSH11, .PUSH12, .PUSH13, .PUSH14, .PUSH15, .PUSH16,
    .PUSH17, .PUSH18, .PUSH19, .PUSH20, .PUSH21, .PUSH22, .PUSH23, .PUSH24,
    .PUSH25, .PUSH26, .PUSH27, .PUSH28, .PUSH29, .PUSH30, .PUSH31, .PUSH32] :
    List Operation.POp).get w

def dupOp (n : Fin 16) : Operation.DOp :=
  ([.DUP1, .DUP2, .DUP3, .DUP4, .DUP5, .DUP6, .DUP7, .DUP8,
    .DUP9, .DUP10, .DUP11, .DUP12, .DUP13, .DUP14, .DUP15, .DUP16] :
    List Operation.DOp).get n

def swapOp (n : Fin 16) : Operation.ExOp :=
  ([.SWAP1, .SWAP2, .SWAP3, .SWAP4, .SWAP5, .SWAP6, .SWAP7, .SWAP8,
    .SWAP9, .SWAP10, .SWAP11, .SWAP12, .SWAP13, .SWAP14, .SWAP15, .SWAP16] :
    List Operation.ExOp).get n

def operation : Opcode → Operation
  | .host .call => .CALL
  | .host .staticcall => .STATICCALL
  | .host .delegatecall => .DELEGATECALL
  | .host .returndatasize => .RETURNDATASIZE
  | .host .returndatacopy => .RETURNDATACOPY
  | .host .gas => .GAS
  | .host .balance => .BALANCE
  | .host .extcodesize => .EXTCODESIZE
  | .host .extcodehash => .EXTCODEHASH
  | .host .blockhash => .BLOCKHASH
  | .stop => .STOP
  | .plain .add => .ADD
  | .plain .mul => .MUL
  | .plain .sub => .SUB
  | .plain .div => .DIV
  | .plain .mod => .MOD
  | .plain .lt => .LT
  | .plain .gt => .GT
  | .plain .eq => .EQ
  | .plain .iszero => .ISZERO
  | .plain .caller => .CALLER
  | .plain .callvalue => .CALLVALUE
  | .plain .calldataload => .CALLDATALOAD
  | .plain .calldatasize => .CALLDATASIZE
  | .plain .pop => .POP
  | .plain .sdiv => .SDIV
  | .plain .smod => .SMOD
  | .plain .signextend => .SIGNEXTEND
  | .plain .slt => .SLT
  | .plain .sgt => .SGT
  | .plain .and => .AND
  | .plain .or => .OR
  | .plain .xor => .XOR
  | .plain .not => .NOT
  | .plain .byteAt => .BYTE
  | .plain .shl => .SHL
  | .plain .shr => .SHR
  | .plain .sar => .SAR
  | .plain .address => .ADDRESS
  | .plain .origin => .ORIGIN
  | .plain .gasprice => .GASPRICE
  | .plain .coinbase => .COINBASE
  | .plain .timestamp => .TIMESTAMP
  | .plain .number => .NUMBER
  | .plain .prevrandao => .PREVRANDAO
  | .plain .gaslimit => .GASLIMIT
  | .plain .chainid => .CHAINID
  | .plain .basefee => .BASEFEE
  | .selfbalance => .SELFBALANCE
  | .exp => .EXP
  | .codesize => .CODESIZE
  | .codecopy => .CODECOPY
  | .tload => .TLOAD
  | .tstore => .TSTORE
  | .keccak256 => .KECCAK256
  | .log n => ([.LOG0, .LOG1, .LOG2, .LOG3, .LOG4] : List Operation).get n
  | .mload => .MLOAD
  | .mstore => .MSTORE
  | .sload => .SLOAD
  | .sstore => .SSTORE
  | .jump => .JUMP
  | .jumpi => .JUMPI
  | .jumpdest => .JUMPDEST
  | .push0 => .PUSH0
  | .pushSymbol _ => .Push .PUSH32
  | .push w _ => .Push (pushOp w)
  | .dup n => .Dup (dupOp n)
  | .swap n => .Exchange (swapOp n)
  | .ret => .RETURN
  | .revert => .REVERT

set_option backward.match.sparseCases false in
/-- PUSH carries only the low bytes that fit in the encoded immediate. -/
noncomputable def instruction (o : Opcode) : Operation × Option (UInt256 × Nat) :=
  (operation o, match o with
    | .pushSymbol _ => some (UInt256.ofNat 0, 32)
    | .push w v => some (UInt256.ofNat (v % 256 ^ (w.val + 1)), w.val + 1)
    | _ => none)

end EvmBridge
