import Backend.Evm.Scalar

/-!
# EVM opcodes and their bytes

`Opcode` is the list of the EVM opcodes that the backend emits. A program is a list of
opcodes, and `encode` gives its bytes: the byte of each opcode, and for a `PUSH` the bytes of
its value after it, the most significant byte first.

`offset code k` is the position of the first byte of opcode `k`, and `indexAt code a` is the
opcode whose first byte is at the position `a`. A jump goes to a position, and the positions
of the `JUMPDEST` opcodes are its valid targets.

`decode_encode` recovers the tag and truncated immediate at every instruction
boundary. `jumpTarget_iff_scan` relates opcode targets to a scan over the bytes.

The emitted subset requires Shanghai for `PUSH0` and Cancun for transient storage. See Wood, *Ethereum Yellow Paper*,
Shanghai edition `efc5f9a` (2025-02-04), §9.4.3 and Appendix H.2. The refinement
target is the Cancun semantics of EVMLean pinned in CITATIONS.md.
-/

set_option autoImplicit false
namespace Sonatina

universe u

/-- Axiom-free list lookup by index (avoids `GetElem?`'s `propext` dependency in Lean 4). -/
def nth? {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth? xs n

/-- Axiom-free list lookup with a default value. -/
def nthD {α : Type u} (xs : List α) (n : Nat) (d : α) : α :=
  match nth? xs n with
  | some x => x
  | none => d

@[simp] theorem nth?_eq_getElem? {α : Type u} (xs : List α) (n : Nat) :
    nth? xs n = xs[n]? := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => simpa [nth?] using ih k

abbrev Bytes := List UInt8

/-- Accumulator helper for big-endian byte encoding (tail-recursive, O(w)). -/
def beBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | w + 1, v, acc => beBytesAux w (v / 256) (UInt8.ofNat (v % 256) :: acc)

/-- The `w` bytes of `v` modulo `256 ^ w`, the most significant byte first. -/
def beBytes (w v : Nat) : List UInt8 :=
  beBytesAux w v []

/-- Big-endian immediate, with missing trailing bytes read as zeros. -/
def readBE : Nat → List UInt8 → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, b :: bs => b.toNat * 256 ^ n + readBE n bs

/-- Environment inputs to a call. The supplied hash interprets KECCAK256. -/
structure CallData where
  caller : Nat
  callvalue : Nat
  bytes : Bytes
  hash : Bytes → Nat
  /-- Trailing data visible to CODESIZE and CODECOPY, for instance ABI arguments. -/
  codeTail : Bytes := []
  address : Nat := 0
  origin : Nat := 0
  gasprice : Nat := 0
  coinbase : Nat := 0
  timestamp : Nat := 0
  number : Nat := 0
  prevrandao : Nat := 0
  gaslimit : Nat := 0
  chainid : Nat := 1
  selfbalance : Nat := 0
  basefee : Nat := 0
  present : Bool := true
  imm : String → Nat := fun _ => 0

namespace CallData

def basic (caller callvalue : Nat) (bytes : Bytes) (hash : Bytes → Nat) : CallData :=
  { caller, callvalue, bytes, hash }

def size (cd : CallData) : Nat := cd.bytes.length

/-- Big-endian read at a byte offset. Missing low bytes are zero. -/
def word (cd : CallData) (off : Nat) : Nat := readBE 32 (cd.bytes.drop off)

def ofWords (caller callvalue : Nat) (words : List Nat) (hash : Bytes → Nat := fun _ => 0) :
    CallData :=
  basic caller callvalue (words.flatMap (beBytes 32)) hash

end CallData

/-- Fixed-cost stack and call-environment instructions. -/
inductive PlainOp where
  | add | mul | sub | div | mod | lt | gt | eq | iszero
  | sdiv | smod | signextend | slt | sgt
  | and | or | xor | not | byteAt | shl | shr | sar
  | caller | callvalue | calldataload | calldatasize | pop
  | address | origin | gasprice | coinbase | timestamp | number | prevrandao
  | gaslimit | chainid | basefee
  deriving DecidableEq

namespace PlainOp

/-- Arity determines both the stack effect and the evaluator's argument list. -/
inductive Action where
  | source (f : CallData → Nat)
  | unary (f : CallData → Nat → Nat)
  | binary (f : Nat → Nat → Nat)
  | discard

structure Entry where
  byte : UInt8
  gas : Nat
  action : Action

def binaryWord (f : Scalar.W → Scalar.W → Scalar.W) : Action :=
  .binary fun a b => (f (Scalar.ofNat a) (Scalar.ofNat b)).val

def table : PlainOp → Entry
  | .add => ⟨0x01, 3, .binary fun a b => wrap256 (a + b)⟩
  | .mul => ⟨0x02, 5, .binary fun a b => wrap256 (a * b)⟩
  | .sub => ⟨0x03, 3, .binary fun a b => wrap256 (wordMod + wrap256 a - wrap256 b)⟩
  | .div => ⟨0x04, 5, .binary fun a b => wrap256 a / wrap256 b⟩
  | .mod => ⟨0x06, 5, .binary fun a b => if wrap256 b = 0 then 0 else wrap256 a % wrap256 b⟩
  | .lt => ⟨0x10, 3, .binary fun a b => if wrap256 a < wrap256 b then 1 else 0⟩
  | .gt => ⟨0x11, 3, .binary fun a b => if wrap256 b < wrap256 a then 1 else 0⟩
  | .eq => ⟨0x14, 3, .binary fun a b => if wrap256 a = wrap256 b then 1 else 0⟩
  | .iszero => ⟨0x15, 3, .unary fun _ a => if wrap256 a = 0 then 1 else 0⟩
  | .sdiv => ⟨0x05, 5, binaryWord Scalar.sdiv⟩
  | .smod => ⟨0x07, 5, binaryWord Scalar.smod⟩
  | .signextend => ⟨0x0b, 5, binaryWord Scalar.signextend⟩
  | .slt => ⟨0x12, 3, binaryWord Scalar.slt⟩
  | .sgt => ⟨0x13, 3, binaryWord Scalar.sgt⟩
  | .and => ⟨0x16, 3, binaryWord Scalar.land⟩
  | .or => ⟨0x17, 3, binaryWord Scalar.lor⟩
  | .xor => ⟨0x18, 3, binaryWord Scalar.xor⟩
  | .not => ⟨0x19, 3, .unary fun _ a => (Scalar.lnot (Scalar.ofNat a)).val⟩
  | .byteAt => ⟨0x1a, 3, binaryWord Scalar.byteAt⟩
  | .shl => ⟨0x1b, 3, binaryWord Scalar.shl⟩
  | .shr => ⟨0x1c, 3, binaryWord Scalar.shr⟩
  | .sar => ⟨0x1d, 3, binaryWord Scalar.sar⟩
  | .address => ⟨0x30, 2, .source fun cd => wrap256 cd.address⟩
  | .origin => ⟨0x32, 2, .source fun cd => wrap256 cd.origin⟩
  | .gasprice => ⟨0x3a, 2, .source fun cd => wrap256 cd.gasprice⟩
  | .coinbase => ⟨0x41, 2, .source fun cd => wrap256 cd.coinbase⟩
  | .timestamp => ⟨0x42, 2, .source fun cd => wrap256 cd.timestamp⟩
  | .number => ⟨0x43, 2, .source fun cd => wrap256 cd.number⟩
  | .prevrandao => ⟨0x44, 2, .source fun cd => wrap256 cd.prevrandao⟩
  | .gaslimit => ⟨0x45, 2, .source fun cd => wrap256 cd.gaslimit⟩
  | .chainid => ⟨0x46, 2, .source fun cd => wrap256 cd.chainid⟩
  | .basefee => ⟨0x48, 2, .source fun cd => wrap256 cd.basefee⟩
  | .caller => ⟨0x33, 2, .source fun cd => wrap256 cd.caller⟩
  | .callvalue => ⟨0x34, 2, .source fun cd => wrap256 cd.callvalue⟩
  | .calldataload => ⟨0x35, 3, .unary fun cd a => wrap256 (cd.word a)⟩
  | .calldatasize => ⟨0x36, 2, .source fun cd => wrap256 cd.size⟩
  | .pop => ⟨0x50, 2, .discard⟩

def byte (op : PlainOp) : UInt8 := op.table.byte
def gas (op : PlainOp) : Nat := op.table.gas
def pops (op : PlainOp) : Nat :=
  match op.table.action with
  | .source _ => 0
  | .unary _ | .discard => 1
  | .binary _ => 2

def pushes (op : PlainOp) : Nat :=
  match op.table.action with
  | .source _ | .unary _ | .binary _ => 1
  | .discard => 0

def eval (op : PlainOp) (cd : CallData) (s : List Nat) : Option (List Nat) :=
  match op.table.action with
  | .source f => some (f cd :: s)
  | .unary f => match s with
    | x :: t => some (f cd x :: t)
    | [] => none
  | .binary f => match s with
    | x :: y :: t => some (f x y :: t)
    | [_] | [] => none
  | .discard => match s with
    | _ :: t => some t
    | [] => none

end PlainOp

/-- Host instructions are grouped by the kind of reply they need.
Return data lives in the current frame. -/
inductive HostOp where
  | call | staticcall | delegatecall
  | returndatasize | returndatacopy
  | gas | balance | extcodesize | extcodehash | blockhash
  deriving DecidableEq

namespace HostOp

def byte : HostOp → UInt8
  | .call => 0xf1
  | .staticcall => 0xfa
  | .delegatecall => 0xf4
  | .returndatasize => 0x3d
  | .returndatacopy => 0x3e
  | .gas => 0x5a
  | .balance => 0x31
  | .extcodesize => 0x3b
  | .extcodehash => 0x3f
  | .blockhash => 0x40

def pops : HostOp → Nat
  | .call => 7
  | .staticcall | .delegatecall => 6
  | .returndatasize | .gas => 0
  | .returndatacopy => 3
  | .balance | .extcodesize | .extcodehash | .blockhash => 1

set_option backward.match.sparseCases false in
def pushes : HostOp → Nat
  | .returndatacopy => 0
  | _ => 1

end HostOp

/-- The EVM opcodes of the backend. `push w v` is `PUSH(w + 1)` with the value `v` modulo
`256 ^ (w + 1)`, `dup n` is `DUP(n + 1)`, and `swap n` is `SWAP(n + 1)`. -/
inductive Opcode where
  | host (op : HostOp)
  | stop
  | plain (op : PlainOp)
  | exp | codesize | codecopy | selfbalance | tload | tstore
  | keccak256
  | log (topics : Fin 5)
  | mload
  | mstore
  | sload
  | sstore
  | jump
  | jumpi
  | jumpdest
  | push0
  | pushSymbol (name : String)
  | push (width : Fin 32) (value : Nat)
  | dup (n : Fin 16)
  | swap (n : Fin 16)
  | ret
  | revert
  deriving DecidableEq

namespace Opcode

abbrev call : Opcode := .host .call
abbrev staticcall : Opcode := .host .staticcall
abbrev delegatecall : Opcode := .host .delegatecall
abbrev returndatasize : Opcode := .host .returndatasize
abbrev returndatacopy : Opcode := .host .returndatacopy
abbrev gas : Opcode := .host .gas
abbrev balance : Opcode := .host .balance
abbrev extcodesize : Opcode := .host .extcodesize
abbrev extcodehash : Opcode := .host .extcodehash
abbrev blockhash : Opcode := .host .blockhash

abbrev add : Opcode := .plain .add
abbrev mul : Opcode := .plain .mul
abbrev sub : Opcode := .plain .sub
abbrev div : Opcode := .plain .div
abbrev mod : Opcode := .plain .mod
abbrev lt : Opcode := .plain .lt
abbrev gt : Opcode := .plain .gt
abbrev eq : Opcode := .plain .eq
abbrev iszero : Opcode := .plain .iszero
abbrev callvalue : Opcode := .plain .callvalue
abbrev calldataload : Opcode := .plain .calldataload
abbrev calldatasize : Opcode := .plain .calldatasize
abbrev pop : Opcode := .plain .pop

/-- The byte of an opcode. -/
def byte : Opcode → UInt8
  | .host op => op.byte
  | .stop => 0x00
  | .plain op => op.byte
  | .exp => 0x0a
  | .codesize => 0x38
  | .codecopy => 0x39
  | .selfbalance => 0x47
  | .tload => 0x5c
  | .tstore => 0x5d
  | .keccak256 => 0x20
  | .log n => UInt8.ofNat (0xa0 + n.val)
  | .mload => 0x51
  | .mstore => 0x52
  | .sload => 0x54
  | .sstore => 0x55
  | .jump => 0x56
  | .jumpi => 0x57
  | .jumpdest => 0x5b
  | .push0 => 0x5f
  | .pushSymbol _ => 0x7f
  | .push w _ => UInt8.ofNat (0x60 + w.val)
  | .dup n => UInt8.ofNat (0x80 + n.val)
  | .swap n => UInt8.ofNat (0x90 + n.val)
  | .ret => 0xf3
  | .revert => 0xfd

set_option backward.match.sparseCases false in
/-- The number of the bytes of the value of an opcode after its byte. -/
def width : Opcode → Nat
  | .pushSymbol _ => 32
  | .push w _ => w.val + 1
  | _ => 0

set_option backward.match.sparseCases false in
/-- The value of a PUSH and zero for each other opcode. -/
def value : Opcode → Nat
  | .push _ v => v
  | _ => 0

/-- The bytes of an opcode: its byte, and the bytes of its value. -/
def bytes (o : Opcode) : List UInt8 := o.byte :: beBytes o.width o.value

/-- The number of the bytes of an opcode. -/
def size (o : Opcode) : Nat := o.width + 1

end Opcode

/-- Prepend an opcode, filling immediate bytes from the least significant end. -/
private def encodeOp (acc : List UInt8) (o : Opcode) : List UInt8 :=
  o.byte :: beBytesAux o.width o.value acc

/-- Traverse the reversed opcodes to prepend each byte exactly once. -/
def encode (code : List Opcode) : List UInt8 :=
  code.reverse.foldl encodeOp []

private theorem encodeAux (code rest : List Opcode) :
    (code.reverseAux rest).foldl encodeOp [] = rest.foldl encodeOp (encode code) := by
  induction code generalizing rest with
  | nil => rfl
  | cons o code ih =>
    change (code.reverseAux (o :: rest)).foldl encodeOp [] =
      rest.foldl encodeOp ((code.reverseAux [o]).foldl encodeOp [])
    rw [ih, ih]
    rfl

private theorem beBytesAux_append (w v : Nat) (acc bs : List UInt8) :
    beBytesAux w v (acc ++ bs) = beBytesAux w v acc ++ bs := by
  induction w generalizing v acc with
  | zero => rfl
  | succ w ih => exact ih _ (_ :: acc)

theorem encode_cons (o : Opcode) (code : List Opcode) :
    encode (o :: code) = o.bytes ++ encode code :=
  (encodeAux code [o]).trans
    (congrArg (List.cons o.byte) (beBytesAux_append o.width o.value [] (encode code)))

set_option backward.match.sparseCases false in
/-- A symbolic PUSH32 has the byte layout of a zero-filled template.
Instantiation replaces only the immediate with the value of the named word. -/
def Opcode.resolve (cd : CallData) : Opcode → Opcode
  | .pushSymbol name => .push ⟨31,by decide⟩ (wrap256 (cd.imm name))
  | o => o

theorem Opcode.size_resolve (cd : CallData) (o : Opcode) : (o.resolve cd).size = o.size := by
  cases o <;> rfl

def resolveCode (cd : CallData) (code : List Opcode) : List Opcode :=
  code.map (Opcode.resolve cd)

theorem resolveCode_idem (d cd : CallData) (code : List Opcode) :
    resolveCode d (resolveCode cd code) = resolveCode cd code := by
  induction code with
  | nil => rfl
  | cons o os ih =>
    change (o.resolve cd).resolve d :: resolveCode d (resolveCode cd os) = o.resolve cd :: resolveCode cd os
    rw [ih]
    cases o <;> rfl

theorem encode_resolveCode_zero {cd : CallData} (imm : cd.imm = fun _ => 0) (code : List Opcode) :
    encode (resolveCode cd code) = encode code := by
  induction code with
  | nil => rfl
  | cons o os ih =>
    change encode (o.resolve cd :: resolveCode cd os) = _
    rw [encode_cons,encode_cons,ih]
    apply congrArg (· ++ encode os)
    cases o with
    | pushSymbol name => rw [Opcode.resolve, imm]; rfl
    | _ => rfl

set_option backward.match.sparseCases false in
/-- Byte addresses of PUSH32 immediates in the template, in emission order. -/
def relocations : List Opcode → Nat → List (Nat × String)
  | [], _ => []
  | .pushSymbol name :: os, pc => (pc+1, name) :: relocations os (pc+33)
  | o :: os, pc => relocations os (pc+o.size)

theorem nth?_resolveCode (cd : CallData) (code : List Opcode) (k : Nat) :
    nth? (resolveCode cd code) k = (nth? code k).map (Opcode.resolve cd) := by
  induction code generalizing k with
  | nil => rfl
  | cons o os ih => cases k with
    | zero => rfl
    | succ k => exact ih k

/-- The bytes of a program as a byte array: the code of an account of the EVM. -/
def codeBytes (code : List Opcode) : ByteArray := ⟨(encode code).toArray⟩

/-- The number of the bytes of a program. -/
def codeSize (code : List Opcode) : Nat :=
  code.foldl (fun n o => n + o.size) 0

theorem codeSize_cons (o : Opcode) (code : List Opcode) :
    codeSize (o :: code) = o.size + codeSize code := by
  have shift (a b : Nat) :
      code.foldl (fun n op => n + op.size) (a + b) =
        a + code.foldl (fun n op => n + op.size) b := by
    induction code generalizing b with
    | nil => rfl
    | cons op ops ih => rw [List.foldl_cons, Nat.add_assoc, ih]; rfl
  unfold codeSize
  rw [List.foldl_cons, Nat.zero_add]
  exact shift o.size 0

private def offsetAux : List Opcode → Nat → Nat → Nat
  | [], _, a => a
  | _ :: _, 0, a => a
  | o :: code, k + 1, a => offsetAux code k (a + o.size)

/-- The position of the first byte of opcode `k` of a program. -/
def offset (code : List Opcode) (k : Nat) : Nat := offsetAux code k 0

theorem offset_cons_succ (o : Opcode) (code : List Opcode) (k : Nat) :
    offset (o :: code) (k + 1) = o.size + offset code k := by
  have shift (a b : Nat) :
      offsetAux code k (a + b) = a + offsetAux code k b := by
    induction code generalizing k b with
    | nil => rfl
    | cons op ops ih =>
      cases k with
      | zero => rfl
      | succ k => rw [offsetAux, Nat.add_assoc, ih]; rfl
  unfold offset
  rw [offsetAux, Nat.zero_add]
  exact shift o.size 0

private def indexAtAux : List Opcode → Nat → Nat → Option Nat
  | [], _, _ => none
  | _ :: _, 0, k => some k
  | o :: code, a + 1, k =>
      if o.size ≤ a + 1 then indexAtAux code (a + 1 - o.size) (k + 1) else none

/-- The opcode of a program whose first byte is at the position `a`. -/
def indexAt (code : List Opcode) (a : Nat) : Option Nat := indexAtAux code a 0

theorem indexAt_cons_succ (o : Opcode) (code : List Opcode) (a : Nat) :
    indexAt (o :: code) (a + 1) =
      if o.size ≤ a + 1 then (indexAt code (a + 1 - o.size)).map (· + 1) else none := by
  have shift (n k : Nat) :
      indexAtAux code n (k + 1) = (indexAtAux code n k).map (· + 1) := by
    induction code generalizing n k with
    | nil => rfl
    | cons op ops ih =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [indexAtAux, indexAtAux]
        split
        · exact ih _ _
        · rfl
  unfold indexAt
  rw [indexAtAux, shift]

/-- The opcode at a valid target of a jump to the position `a`: the opcode at this position is
a `JUMPDEST`. -/
def jumpTarget (code : List Opcode) (a : Nat) : Option Nat :=
  match indexAt code a with
  | none => none
  | some k => if nth? code k = some .jumpdest then some k else none

theorem length_beBytesAux : ∀ (w v : Nat) (acc : List UInt8),
    (beBytesAux w v acc).length = w + acc.length
  | 0, _, acc => (Nat.zero_add acc.length).symm
  | w + 1, v, acc => by
      rw [beBytesAux, length_beBytesAux w (v / 256) (UInt8.ofNat (v % 256) :: acc),
        List.length_cons]
      exact (Nat.succ_add _ _).symm

theorem length_beBytes (w v : Nat) : (beBytes w v).length = w := by
  rw [beBytes, length_beBytesAux, List.length_nil, Nat.add_zero]

theorem Opcode.length_bytes (o : Opcode) : o.bytes.length = o.size := by
  rw [Opcode.bytes, List.length_cons, length_beBytes, Opcode.size]

theorem length_encode : ∀ code : List Opcode, (encode code).length = codeSize code
  | [] => rfl
  | o :: code => by
      have length (xs : List UInt8) :
          (xs ++ encode code).length = xs.length + (encode code).length := by
        induction xs with
        | nil => exact (Nat.zero_add _).symm
        | cons x xs ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]
      rw [encode_cons, length, o.length_bytes, length_encode code, codeSize_cons]

theorem length_resolveCode (cd : CallData) (code : List Opcode) :
    (encode (resolveCode cd code)).length = (encode code).length := by
  rw [length_encode,length_encode]
  induction code with
  | nil => rfl
  | cons o os ih =>
    change codeSize (o.resolve cd :: resolveCode cd os) = _
    rw [codeSize_cons,codeSize_cons,Opcode.size_resolve,ih]

theorem offset_resolveCode (cd : CallData) (code : List Opcode) (k : Nat) :
    offset (resolveCode cd code) k = offset code k := by
  induction code generalizing k with
  | nil => rfl
  | cons o os ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change offset (o.resolve cd :: resolveCode cd os) _ = _
      rw [offset_cons_succ,offset_cons_succ,Opcode.size_resolve,ih]

theorem jumpTarget_resolveCode (cd : CallData) (code : List Opcode) (a : Nat) :
    jumpTarget (resolveCode cd code) a = jumpTarget code a := by
  have same : indexAt (resolveCode cd code) a = indexAt code a := by
    induction code generalizing a with
    | nil => rfl
    | cons o os ih =>
      cases a with
      | zero => rfl
      | succ a =>
        change indexAt (o.resolve cd :: resolveCode cd os) _ = _
        rw [indexAt_cons_succ,indexAt_cons_succ,Opcode.size_resolve,ih]
  rw [jumpTarget,jumpTarget,same]
  cases indexAt code a with
  | none => rfl
  | some k =>
    change (if nth? _ k = _ then _ else _) = (if nth? code k = some .jumpdest then some k else none)
    rw [nth?_resolveCode]
    cases nth? code k with
    | none => rfl
    | some o => cases o <;> rfl

/-- EIP-170 counts the deployed runtime only. Initcode and arguments
are subject to different admission rules. -/
def runtimeLimit : Nat := 24576

def runtimeFits (code : List Opcode) : Bool := decide (codeSize code ≤ runtimeLimit)

theorem runtimeFits_iff (code : List Opcode) :
    runtimeFits code = true ↔ (encode code).length ≤ runtimeLimit := by
  rw [length_encode]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- The bytes of a program from the position of opcode `k` are the bytes of this opcode and the
bytes of the opcodes after it. -/
theorem drop_offset_encode : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o →
    (encode code).drop (offset code k) = o.bytes ++ encode (code.drop (k + 1))
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rw [encode_cons]; rfl
  | o' :: code, k + 1, o, h => by
      have ih := drop_offset_encode code k o h
      have skip (bs : List UInt8) :
          (bs ++ encode code).drop (bs.length + offset code k) =
            (encode code).drop (offset code k) := by
        induction bs with
        | nil => rw [List.length_nil, Nat.zero_add]; rfl
        | cons b bs ih => rw [List.length_cons, Nat.succ_add]; exact ih
      rw [encode_cons, offset_cons_succ, ← o'.length_bytes, skip]
      exact ih

theorem offset_add_size_le : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o → offset code k + o.size ≤ codeSize code
  | [], _, _, h => by cases h
  | o' :: code, 0, _, h => by
      cases h
      rw [codeSize_cons]
      exact (Nat.zero_add o'.size).symm ▸ Nat.le_add_right _ _
  | o' :: code, k + 1, o, h => by
      have ih := offset_add_size_le code k o h
      rw [offset_cons_succ, codeSize_cons, Nat.add_assoc]
      exact Nat.add_le_add_left ih _

theorem offset_zero (code : List Opcode) : offset code 0 = 0 := by cases code <;> rfl

theorem offset_succ : ∀ (code : List Opcode) (k : Nat) (o : Opcode), nth? code k = some o →
    offset code (k + 1) = offset code k + o.size
  | [], _, _, h => by cases h
  | o' :: code, 0, _, h => by
      cases h
      rw [offset_cons_succ, offset_zero, offset_zero, Nat.zero_add, Nat.add_zero]
  | o' :: code, k + 1, o, h => by
      have ih := offset_succ code k o h
      rw [offset_cons_succ, offset_cons_succ, ih, Nat.add_assoc]

/-- A program with opcode `j` has each opcode before it. -/
theorem nth?_of_le : ∀ (code : List Opcode) (k j : Nat) (o : Opcode),
    k ≤ j → nth? code j = some o → ∃ o', nth? code k = some o'
  | [], _, _, _, _, h => by cases h
  | o' :: _, 0, _, _, _, _ => ⟨o', rfl⟩
  | _ :: code, k + 1, j + 1, o, hle, h => nth?_of_le code k j o (Nat.le_of_succ_le_succ hle) h

private theorem cancelSize (sz a : Nat) : sz + a - sz = a := by
  induction sz with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

/-- The opcode that `indexAt` gives for a position has its first byte at this position. -/
theorem indexAt_spec : ∀ (code : List Opcode) (a k : Nat), indexAt code a = some k →
    offset code k = a ∧ ∃ o, nth? code k = some o
  | [], _, _, h => by cases h
  | o :: _, 0, _, h => by cases h; exact ⟨rfl, o, rfl⟩
  | o :: code, a + 1, k, h => by
      rw [indexAt_cons_succ] at h
      split at h
      · rename_i le
        cases hi : indexAt code (a + 1 - o.size) with
        | none => rw [hi] at h; cases h
        | some k' =>
            rw [hi] at h
            cases h
            obtain ⟨hoff, o', ho'⟩ := indexAt_spec code _ k' hi
            refine ⟨?_, o', ho'⟩
            rw [offset_cons_succ]
            obtain ⟨n, hn⟩ := Nat.le.dest le
            rw [hoff, ← hn, cancelSize]
      · cases h

/-- Every instruction has strictly positive byte size. -/
theorem Opcode.size_pos (o : Opcode) : 0 < o.size := by
  rw [Opcode.size]
  exact Nat.succ_pos _

/-- `indexAt` is the left-inverse of `offset` at every valid instruction index. -/
theorem indexAt_offset : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o → indexAt code (offset code k) = some k
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | o' :: code, k + 1, o, h => by
      have hnth : nth? code k = some o := h
      have ih := indexAt_offset code k o hnth
      have hoff : offset (o' :: code) (k + 1) = o'.size + offset code k := offset_cons_succ _ _ _
      rw [hoff, Opcode.size, Nat.succ_add, indexAt_cons_succ, Nat.add_right_comm o'.width _ 1,
        Opcode.size, if_pos (Nat.le_add_right _ _), cancelSize, ih]
      rfl

/-- A valid target of a jump is the position of the first byte of a `JUMPDEST`. -/
theorem jumpTarget_spec {code : List Opcode} {a k : Nat} (h : jumpTarget code a = some k) :
    offset code k = a ∧ nth? code k = some .jumpdest := by
  unfold jumpTarget at h
  cases hi : indexAt code a with
  | none => rw [hi] at h; cases h
  | some k' =>
      rw [hi] at h
      dsimp only at h
      split at h
      · rename_i hj
        cases h
        exact ⟨(indexAt_spec code a _ hi).1, hj⟩
      · cases h

/-! ## Decoding an immediate

The division and remainder recursors subtract the same divisor at each step.
Using them together keeps the round trip axiom-free. -/

theorem divMod (n d : Nat) (hd : 0 < d) : n = d * (n / d) + n % d := by
  have go (fuel x : Nat) (h : x < fuel) :
      x = d * Nat.div.go d hd fuel x h + Nat.modCore.go d hd fuel x h := by
    induction fuel generalizing x with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel ih =>
      rw [Nat.div.go, Nat.modCore.go]
      by_cases le : d ≤ x
      · rw [dif_pos le, dif_pos le, Nat.mul_succ, Nat.add_right_comm, ← ih]
        obtain ⟨k, rfl⟩ := Nat.le.dest le
        rw [cancelSize, Nat.add_comm]
      · rw [dif_neg le, dif_neg le, Nat.mul_zero, Nat.zero_add]
  change n = d * Nat.div n d + n % d
  unfold Nat.div
  rw [dif_pos hd]
  cases n with
  | zero =>
    rw [Nat.div.go, dif_neg (Nat.not_le_of_lt hd), Nat.mul_zero, Nat.zero_add]
    rfl
  | succ n =>
    change _ = _ + if d ≤ n + 1 then Nat.modCore (n + 1) d else n + 1
    by_cases h : d ≤ n + 1
    · rw [if_pos h]
      unfold Nat.modCore
      rw [dif_pos hd]
      exact go _ _ _
    · rw [if_neg h, Nat.div.go, dif_neg h, Nat.mul_zero, Nat.zero_add]

private theorem mulAssoc (x y z : Nat) : x * y * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, Nat.mul_succ y, Nat.mul_add, ih]

/-- Truncating to `a * b` preserves the low digit in base `a` and truncates
the quotient to `b`. For PUSH, `a` is 256 and `b` counts the remaining values. -/
private theorem modMul (v a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    v % (a * b) = v % a + a * (v / a % b) := by
  have small : v % a + a * (v / a % b) < a * b :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mod_lt _ ha) _)
      (Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
        (Nat.mul_le_mul_left a (Nat.mod_lt _ hb)))
  have eq : v = a * b * (v / a / b) + (v % a + a * (v / a % b)) := by
    rw [mulAssoc, Nat.add_comm (v % a), ← Nat.add_assoc, ← Nat.mul_add,
        ← divMod _ _ hb, ← divMod _ _ ha]
  have unique {d x y i j : Nat} (hx : x < d) (hy : y < d) (he : d * i + x = d * j + y) : x = y := by
    have lt {m n r s : Nat} (hr : r < d) (h : m < n) : d * m + r < d * n + s :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.le_trans (Nat.mul_le_mul_left d h)
        (Nat.le_add_right _ _))
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact (Nat.ne_of_lt (lt hx h) he).elim
    · exact (cancelSize _ _).symm.trans ((congrArg (· - d * i) he).trans (cancelSize _ _))
    · exact (Nat.ne_of_lt (lt hy h) he.symm).elim
  exact unique (Nat.mod_lt _ (Nat.mul_pos ha hb)) small
    ((divMod _ _ (Nat.mul_pos ha hb)).symm.trans eq)

/-- PUSH1 through PUSH32 carry the following 1 through 32 bytes. -/
def immWidth (b : UInt8) : Nat :=
  if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0

private theorem immWidth_byte (o : Opcode) : immWidth o.byte = o.width := by
  cases o with
  | plain op | host op => cases op <;> rfl
  | log n => exact (show ∀ i : Fin 5, immWidth (UInt8.ofNat (0xa0 + i.val)) = 0 by decide +kernel) n
  | push w _ =>
    exact (show ∀ i : Fin 32, immWidth (UInt8.ofNat (0x60 + i.val)) = i.val + 1 by decide +kernel) w
  | dup n => exact (show ∀ i : Fin 16, immWidth (UInt8.ofNat (0x80 + i.val)) = 0 by decide +kernel) n
  | swap n => exact (show ∀ i : Fin 16, immWidth (UInt8.ofNat (0x90 + i.val)) = 0 by decide +kernel) n
  | _ => rfl

/-- Fetch a tag and its immediate at a byte position. This operation does
not check instruction boundaries. A jump target needs that additional check. -/
def decodeAt (bytes : List UInt8) (pc : Nat) : Option (UInt8 × Nat) :=
  match bytes.drop pc with
  | [] => none
  | b :: rest => some (b, readBE (immWidth b) rest)

private theorem readBE_aux (w v n : Nat) (acc : List UInt8) :
    readBE (w + n) (beBytesAux w v acc) = (v % 256 ^ w) * 256 ^ n + readBE n acc := by
  induction w generalizing v n acc with
  | zero => rw [Nat.zero_add, beBytesAux, Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
  | succ w ih =>
    have byte (x : Nat) (h : x < 256) : (UInt8.ofNat x).toNat = x := by
      cases x with
      | zero => rfl
      | succ x =>
        change (if 256 ≤ x + 1 then Nat.modCore (x + 1) 256 else x + 1) = x + 1
        exact if_neg (Nat.not_le_of_lt h)
    have digit : v % 256 ^ (w + 1) = v % 256 + 256 * (v / 256 % 256 ^ w) := by
      rw [Nat.pow_succ', modMul v _ _ (by decide) (Nat.pow_pos (by decide))]
    rw [Nat.succ_add, ← Nat.add_succ, beBytesAux, ih, readBE, byte _ (Nat.mod_lt _ (by decide)),
        digit, Nat.pow_succ, Nat.mul_comm (_ + _) (256 ^ n), Nat.mul_add, ← Nat.add_assoc,
        Nat.mul_comm (256 ^ n) (v % 256), Nat.add_comm (_ * (256 ^ n * 256)),
        ← mulAssoc (256 ^ n) 256, Nat.mul_comm (256 ^ n * 256)]

theorem readBE_lt (w : Nat) (xs : Bytes) : readBE w xs < 256 ^ w := by
  induction w generalizing xs with
  | zero => exact Nat.succ_pos _
  | succ w ih =>
    cases xs with
    | nil => exact Nat.pow_pos (by decide)
    | cons b xs =>
      rw [readBE, Nat.pow_succ']
      apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih xs) _)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ b.toNat_lt

private theorem readBE_prefix (w v : Nat) (tail : Bytes) :
    readBE w (beBytesAux w v tail) = v % 256 ^ w := by
  have h := readBE_aux w v 0 tail
  rw [Nat.pow_zero, Nat.mul_one, readBE, Nat.add_zero] at h
  exact h

theorem readBE_beBytes_append (w v : Nat) (tail : Bytes) :
    readBE w (beBytes w v ++ tail) = v % 256 ^ w := by
  unfold beBytes
  rw [← beBytesAux_append]
  exact readBE_prefix w v tail

theorem readBE_beBytes (w v : Nat) : readBE w (beBytes w v) = v % 256 ^ w :=
  readBE_prefix w v []

theorem readBE_word (v : Nat) : readBE 32 (beBytes 32 v) = wrap256 v :=
  readBE_beBytes 32 v

/-- An aligned load from encoded arguments reads the corresponding word,
including zero padding for an index beyond the supplied list. -/
theorem CallData.ofWords_word (caller callvalue : Nat) (words : List Nat) (k : Nat)
    (hash : Bytes → Nat := fun _ => 0) :
    (ofWords caller callvalue words hash).word (32 * k) = wrap256 (nthD words k 0) := by
  have skip (xs ys : Bytes) (n : Nat) : (xs ++ ys).drop (xs.length + n) = ys.drop n := by
    induction xs with
    | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
    | cons x xs ih => rw [List.length_cons, Nat.succ_add, List.cons_append, List.drop_succ_cons, ih]
  change readBE 32 ((words.flatMap (beBytes 32)).drop (32 * k)) = _
  induction words generalizing k with
  | nil => rw [show ([] : List Nat).flatMap (beBytes 32) = [] from rfl, List.drop_nil]; rfl
  | cons x xs ih =>
    rw [show (x :: xs).flatMap (beBytes 32) = beBytes 32 x ++ xs.flatMap (beBytes 32) from rfl]
    cases k with
    | zero => exact readBE_beBytes_append 32 x _
    | succ k =>
      have h := skip (beBytes 32 x) (xs.flatMap (beBytes 32)) (32 * k)
      rw [length_beBytes] at h
      rw [Nat.mul_succ, Nat.add_comm, h]
      exact ih k

/-- At each opcode boundary the decoder recovers the tag and the immediate
truncated to the declared width, independently of the following program. -/
theorem decode_encode (code : List Opcode) (k : Nat) (o : Opcode) (h : nth? code k = some o) :
    decodeAt (encode code) (offset code k) = some (o.byte, o.value % 256 ^ o.width) := by
  unfold decodeAt
  rw [drop_offset_encode code k o h, Opcode.bytes, List.cons_append]
  dsimp only
  rw [immWidth_byte, readBE_beBytes_append]

/-! ## Valid jump destinations -/

private def scanAux : List UInt8 → Nat → Nat → List Nat → List Nat
  | [], _, _, acc => acc.reverse
  | _ :: rest, skip + 1, pos, acc => scanAux rest skip (pos + 1) acc
  | b :: rest, 0, pos, acc =>
    scanAux rest (immWidth b) (pos + 1) (if b = 0x5b then pos :: acc else acc)

/-- Byte-level jump analysis. At `pos`, `skip` bytes remain in the current
PUSH. The scan ignores them, even if they contain the tag 0x5b. -/
def scan (bytes : List UInt8) (skip pos : Nat) : List Nat := scanAux bytes skip pos []

private def destsAux : List Opcode → Nat → List Nat → List Nat
  | [], _, acc => acc.reverse
  | op :: code, pos, acc =>
    destsAux code (pos + op.size) (if op = .jumpdest then pos :: acc else acc)

/-- Byte positions of JUMPDEST instructions in a program starting at `pos`. -/
def dests (code : List Opcode) (pos : Nat) : List Nat := destsAux code pos []

private theorem dests_cons (o : Opcode) (code : List Opcode) (pos : Nat) :
    dests (o :: code) pos = if o = .jumpdest then pos :: dests code (pos + o.size)
      else dests code (pos + o.size) := by
  have extra (p : Nat) (xs : List Nat) :
      destsAux code p (xs ++ [pos]) = pos :: destsAux code p xs := by
    induction code generalizing p xs with
    | nil =>
      have rev (ys : List Nat) : (xs ++ [pos]).reverseAux ys = pos :: xs.reverseAux ys := by
        induction xs generalizing ys with
        | nil => rfl
        | cons _ _ ih => exact ih _
      exact rev []
    | cons op code ih =>
      rw [destsAux, destsAux]
      split
      · exact ih _ (p :: xs)
      · exact ih _ xs
  unfold dests
  rw [destsAux]
  split
  · exact extra _ []
  · rfl

private theorem byte_jumpdest (o : Opcode) : o.byte = 0x5b ↔ o = .jumpdest := by
  cases o with
  | plain op | host op => cases op <;> exact ⟨fun h => absurd h (by decide), fun h => by cases h⟩
  | log n =>
    exact ⟨fun h => absurd h ((show ∀ i : Fin 5, UInt8.ofNat (0xa0 + i.val) ≠ 0x5b
      by decide +kernel) n), fun h => by cases h⟩
  | push w _ =>
    exact ⟨fun h => absurd h ((show ∀ i : Fin 32, UInt8.ofNat (0x60 + i.val) ≠ 0x5b
      by decide +kernel) w), fun h => by cases h⟩
  | dup n =>
    exact ⟨fun h => absurd h ((show ∀ i : Fin 16, UInt8.ofNat (0x80 + i.val) ≠ 0x5b
      by decide +kernel) n), fun h => by cases h⟩
  | swap n =>
    exact ⟨fun h => absurd h ((show ∀ i : Fin 16, UInt8.ofNat (0x90 + i.val) ≠ 0x5b
      by decide +kernel) n), fun h => by cases h⟩
  | pushSymbol => exact ⟨fun h => absurd h (by decide : (0x7f : UInt8) ≠ 0x5b), fun h => by cases h⟩
  | jumpdest => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun h => absurd h (by decide), fun h => by cases h⟩

/-- The scan and the opcode layout enumerate exactly the same destinations. -/
theorem scan_encode (code : List Opcode) (pos : Nat) :
    scan (encode code) 0 pos = dests code pos := by
  have skip (xs ys : List UInt8) (pos : Nat) (acc : List Nat) :
      scanAux (xs ++ ys) xs.length pos acc = scanAux ys 0 (pos + xs.length) acc := by
    induction xs generalizing pos with
    | nil => rfl
    | cons b xs ih =>
      rw [List.cons_append, List.length_cons, scanAux, ih, Nat.add_right_comm, Nat.add_assoc]
  unfold scan dests
  generalize ([] : List Nat) = acc
  induction code generalizing pos acc with
  | nil => rfl
  | cons o code ih =>
    have sk := skip (beBytes o.width o.value) (encode code) (pos + 1)
    rw [length_beBytes] at sk
    rw [encode_cons, Opcode.bytes, List.cons_append, scanAux, destsAux, immWidth_byte,
        sk, ih, Nat.add_right_comm pos 1, Nat.add_assoc, Opcode.size]
    by_cases h : o = .jumpdest
    · rw [if_pos h, if_pos ((byte_jumpdest o).mpr h)]
    · rw [if_neg h, if_neg (fun hb => h ((byte_jumpdest o).mp hb))]

private theorem dests_spec (code : List Opcode) (pos a : Nat) :
    a ∈ dests code pos ↔ ∃ k, nth? code k = some .jumpdest ∧ pos + offset code k = a := by
  induction code generalizing pos with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩
  | cons o code ih =>
    rw [dests_cons]
    constructor
    · intro h
      have next (hn : a ∈ dests code (pos + o.size)) :
          ∃ k, nth? (o :: code) k = some .jumpdest ∧ pos + offset (o :: code) k = a := by
        obtain ⟨k, hk, ha⟩ := (ih _).mp hn
        exact ⟨k + 1, hk, by rw [offset_cons_succ, ← Nat.add_assoc, ha]⟩
      by_cases ho : o = .jumpdest
      · rw [if_pos ho] at h
        cases h with
        | head => exact ⟨0, congrArg some ho, rfl⟩
        | tail _ ht => exact next ht
      · rw [if_neg ho] at h
        exact next h
    · rintro ⟨k, hk, ha⟩
      cases k with
      | zero =>
        have ho : o = .jumpdest := Option.some.inj hk
        rw [if_pos ho, ← ha, offset_zero, Nat.add_zero]
        exact .head _
      | succ k =>
        rw [offset_cons_succ, ← Nat.add_assoc] at ha
        have hn := (ih _).mpr ⟨k, hk, ha⟩
        split
        · exact .tail _ hn
        · exact hn

/-- Exactly the destinations reported by the scan are valid opcode jumps. -/
theorem jumpTarget_iff_scan (code : List Opcode) (a : Nat) :
    (∃ k, jumpTarget code a = some k) ↔ a ∈ scan (encode code) 0 0 := by
  rw [scan_encode]
  apply Iff.trans _ (dests_spec code 0 a).symm
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨hoff, hd⟩ := jumpTarget_spec h
    exact ⟨k, hd, (Nat.zero_add _).trans hoff⟩
  · rintro ⟨k, hd, hoff⟩
    rw [Nat.zero_add] at hoff
    refine ⟨k, ?_⟩
    rw [jumpTarget, ← hoff, indexAt_offset code k _ hd]
    exact if_pos hd

end Sonatina
