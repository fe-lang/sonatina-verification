import Sonatina.Wiring
import Sonatina.EvmProgram
import Sonatina.EvmOps

/-!
# The lowering of a wiring diagram to a listing of EVM code

`lowerDiagram ops w` is the listing of a Layer 2 diagram `w` with one outer input case and one
outer output case. Each value of the diagram is one word of the machine stack, and `ops` gives
the code of each operation of the signature (`OpCode`).

The stack of the machine at a destination with the values `bypass ++ ins`:

- at a branch box, and at an operation box with one bypass case: `ins ++ bypass`, the first
  value on top;
- at an operation box with more than one bypass case: `ins ++ [a] ++ bypass`, where `a` is the
  address of the label after the box for the bypass case. The cases share the code of the
  operation, and the code after it is a return point, a `JUMP` to this address with the labels
  after the box as its references: the stored continuation of the `Para_×` form;
- at the exit `0`: the values, the first value on top.

The listing is the code of the entry route, the code of each box in order, and the label of the
exit:

- an operation box with one bypass case: its label, the code of the operation, and the code of
  the route after it;
- an operation box with more bypass cases: the label of the shared code, the code of the
  operation, the return point with the `JUMP` to the address on the stack, and for each bypass
  case the label after the box with the code of its route;
- a branch box, for each bypass case: its label, a jump on the flag to the label of the true
  case, the code of the route of the false case, the label of the true case, and the code of
  its route.

The code of a route (`EvmLower.transfer`) is a shuffle of the stack to the stack of the
destination (`shuffle`) and a jump to its label; for a box with shared code it also pushes the
address of the label after the box and puts it below the inputs with one `SWAP`.

Each label has a key and the shape of the stack at the label. `lowerDiagram` gives a listing
only when the listing has a type from the words of the inputs to the words of the outputs
(`wellShaped`), binds each key one time at most, binds each label that it has a reference to,
has each reference of a return point one time (`returnsDistinct`), binds no key of the code
around a diagram (`BlockKey.outer`), and has a size below `2 ^ 16`.

`evmOpCode` is the code of the operations of `evmSig`.

References: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9 and Appendix H.2. The shared code with a stored continuation
is the `Para_×` form of Kondyrev, Spivak, "The compact double category Int(Poly_★) models
control flow and data transformations", 2026, and the tail-sharing form of Lawrence, "Optimizing
compilation with the Value State Dependence Graph", University of Cambridge technical report
UCAM-CL-TR-705, 2007, §5.4.
-/

set_option autoImplicit false

namespace Sonatina

/-- The key of a label. In the listing of a diagram: the code of the bypass case `m` of box
`i`, the shared code of box `i`, the code after box `i` for the bypass case `m`, the true case
of the branch box `i` for the bypass case `m`, the exit, and the local label `n` of the code of
the operation of box `i`. `outer n` is the key of the label `n` of the code around a
diagram. -/
inductive BlockKey where
  | box (i m : Nat)
  | shared (i : Nat)
  | after (i m : Nat)
  | taken (i m : Nat)
  | exit
  | inner (i n : Nat)
  | outer (n : Nat)
  deriving DecidableEq

/-- A label of EVM code: a key and the shape of the stack at the label. -/
abbrev EvmLabel := BlockKey × List Entry

/-- The key is a key of the code around a diagram. -/
def BlockKey.isOuter : BlockKey → Bool
  | .box _ _ => false
  | .shared _ => false
  | .after _ _ => false
  | .taken _ _ => false
  | .exit => false
  | .inner _ _ => false
  | .outer _ => true

/-- The code of the operations of a signature. -/
structure OpCode {Ty Eff : Type} (S : Signature Ty Eff) where
  /-- The code of an operation on a stack with the operands on top of `rest`; it leaves the
  results on top of `rest`. The first operand and the first result are on top. `key n` is the
  key of the local label `n` of the code. -/
  code : S.Op → (rest : List Entry) → (key : Nat → BlockKey) → List (Point evmTarget EvmLabel)
  /-- The number of the words that the code of an operation uses above its operands. -/
  extra : S.Op → Nat

namespace EvmLower

/-- The code points of a list of opcodes. -/
def plainPoints (c : List Opcode) : List (Point evmTarget EvmLabel) :=
  c.map fun o => .plain o

/-- The code of each element of a list with its index from `m`, in order. -/
def concatCases {α : Type} (f : Nat → α → Option (List (Point evmTarget EvmLabel))) :
    Nat → List α → Option (List (Point evmTarget EvmLabel))
  | _, [] => some []
  | m, x :: xs =>
      match f m x with
      | none => none
      | some c =>
          match concatCases f (m + 1) xs with
          | none => none
          | some cs => some (c ++ cs)

/-- A list has no element two times. -/
def distinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinct xs

/-! ### Spill sizing and boundary windows -/

/-- Minimum of two natural numbers. -/
def minNat (a b : Nat) : Nat :=
  if a ≤ b then a else b

/-- Stack window size for a diagram with `K` spill slots (`16` when `K = 0`, `12` when `K > 0`). -/
def windowOf (K : Nat) : Nat :=
  if K = 0 then 16 else 12

/-- Number of stack-resident outer values at entry or exit for `n` logical values. -/
def outerStk (K n : Nat) : Nat :=
  if K = 0 then n else minNat 12 n

/-- Number of bypass values kept on the stack for a box with `top` stack-resident words above the
bypass (`K = 0` keeps all `b` on the stack; `K > 0` caps at `12 - top`). -/
def bypassOnStack (K top b : Nat) : Nat :=
  if K = 0 then b else minNat (12 - top) b

section SpillSizing

variable {Ty Eff : Type} {S : Signature Ty Eff}

private def maxBypassLive (extra : Nat) : List (List Ty) → Nat
  | [] => 0
  | B :: rest => maxNat (extra + B.length) (maxBypassLive extra rest)

/-- Maximum number of live values at any boundary of a single box. -/
def boxMaxLive (bspec : BoxSpec S) : Nat :=
  match bspec.kind with
  | .branch _ => maxBypassLive 1 bspec.bypass
  | .op o =>
      let top := maxNat (S.inVals o).length (S.outVals o).length
      match bspec.bypass with
      | [] => 0
      | [B] => top + B.length
      | B :: B' :: rest => maxBypassLive (top + 1) (B :: B' :: rest)

private def boxesMaxLive : List (BoxSpec S) → Nat
  | [] => 0
  | b :: bs => maxNat (boxMaxLive b) (boxesMaxLive bs)

/-- Maximum number of live values at any boundary of `w` (entry, exit, and every box boundary). -/
def diagramMaxLive (w : WiringDiagram S) : Nat :=
  maxNat (maxNat (w.outerIn.portCount 0) (w.outerOut.portCount 0)) (boxesMaxLive w.boxes)

private def maxBypassSpill (cap : Nat) : List (List Ty) → Nat
  | [] => 0
  | B :: rest => maxNat (B.length - minNat cap B.length) (maxBypassSpill cap rest)

private def boxMaxSpill (bspec : BoxSpec S) : Nat :=
  match bspec.kind with
  | .branch _ => maxBypassSpill 11 bspec.bypass
  | .op o =>
      let top := maxNat (S.inVals o).length (S.outVals o).length
      match bspec.bypass with
      | [] => 0
      | [B] => B.length - minNat (12 - top) B.length
      | B :: B' :: rest => maxBypassSpill (11 - top) (B :: B' :: rest)

private def boxesMaxSpill : List (BoxSpec S) → Nat
  | [] => 0
  | b :: bs => maxNat (boxMaxSpill b) (boxesMaxSpill bs)

/-- Number of spill memory slots `K` allocated for diagram `w`: `0` when `diagramMaxLive w ≤ 16`
(keeping all values on the EVM stack), and `max 1 (2 * maxSpill)` otherwise so staging slots
never overlap live source or destination spill slots. -/
def diagramSpillSlots (w : WiringDiagram S) : Nat :=
  if diagramMaxLive w ≤ 16 then 0
  else
    let nIn := w.outerIn.portCount 0
    let nOut := w.outerOut.portCount 0
    let ms := maxNat (maxNat (nIn - minNat 12 nIn) (nOut - minNat 12 nOut)) (boxesMaxSpill w.boxes)
    maxNat 1 (2 * ms)

end SpillSizing

/-! ### Labels and landings -/

/-- The label of the code of the bypass case `m` of box `i`, on a stack of `n` words. -/
def boxLabel (i m n : Nat) : EvmLabel := (.box i m, Entry.words n)

/-- The label of the shared code of box `i`: `a` inputs, the address of a label of `r` words,
and `b` bypass values. -/
def sharedLabel (i a r b : Nat) : EvmLabel :=
  (.shared i, Entry.words a ++ .ret r :: Entry.words b)

/-- The label after the shared code of box `i` for the bypass case `m`, on a stack of `n`
words. -/
def afterLabel (i m n : Nat) : EvmLabel := (.after i m, Entry.words n)

/-- The label of the true case of the branch box `i` for the bypass case `m`, on a stack of
`n` words. -/
def takenLabel (i m n : Nat) : EvmLabel := (.taken i m, Entry.words n)

/-- The entry of a destination of a route: the label of its code, the number of its logical
bypass values, the number of its other logical values, the number of values resident on the stack
before `Landing.jump`, and for a box with shared code the label after the box. -/
structure Landing where
  label : EvmLabel
  bypass : Nat
  ins : Nat
  stkSize : Nat
  ret : Option EvmLabel

section Diagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The label of the exit of a diagram. -/
def exitLabel (w : WiringDiagram S) : EvmLabel :=
  (.exit, Entry.words (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)))

/-- The landing of the bypass case `m` of box `i` under spill budget `K`. -/
def boxLanding (K i m : Nat) (bspec : BoxSpec S) : Option Landing :=
  match nth? bspec.bypass m with
  | none => none
  | some B =>
      match bspec.kind with
      | .branch _ =>
          let stkB := bypassOnStack K 1 B.length
          some ⟨boxLabel i m (1 + stkB), B.length, 1, 1 + stkB, none⟩
      | .op o =>
          let a := (S.inVals o).length
          let q := (S.outVals o).length
          match bspec.bypass with
          | [] => none
          | B₀ :: rest =>
              match rest with
              | [] =>
                  let stkB := bypassOnStack K (maxNat a q) B₀.length
                  some ⟨boxLabel i 0 (a + stkB), B.length, a, a + stkB, none⟩
              | _ :: _ =>
                  let stkB := bypassOnStack K (maxNat a q + 1) B₀.length
                  some ⟨sharedLabel i a (q + stkB) stkB, B.length, a, a + stkB,
                    some (afterLabel i m (q + stkB))⟩

/-- The landing of a destination: the exit `0`, or a bypass case of a box. -/
def landing (w : WiringDiagram S) : Dest → Option Landing
  | .exit c =>
      match c with
      | 0 =>
          let nOut := w.outerOut.portCount 0
          some ⟨exitLabel w, 0, nOut, outerStk (diagramSpillSlots w) nOut, none⟩
      | _ + 1 => none
  | .box i m _ =>
      match nth? w.boxes i with
      | none => none
      | some bspec => boxLanding (diagramSpillSlots w) i m bspec

/-- The sources of the values of a destination in the order of the stack before the jump to a
landing: the other values on top of the bypass values. For a box with shared code the first of
the other values is at their end, and the `SWAP` that puts the address below them brings it to
the top. -/
def Landing.order (lg : Landing) (srcs : List Nat) : List Nat :=
  match lg.ret with
  | none => srcs.drop lg.bypass ++ srcs.take lg.bypass
  | some _ => rotateOnce (srcs.drop lg.bypass) ++ srcs.take lg.bypass

/-- The `SWAP` that puts the top of the stack below the next `a` words; no code for `a = 0`. -/
def swapUnder : Nat → Option (List Opcode)
  | 0 => some []
  | a + 1 =>
      match swapOpcode a with
      | none => none
      | some sw => some [sw]

/-- The jump to a landing. For a box with shared code: the push of the address of the label
after the box, the `SWAP` that puts it below the inputs, and the jump to the shared code. -/
def Landing.jump (lg : Landing) : Option (List (Point evmTarget EvmLabel)) :=
  match lg.ret with
  | none => some [.jump .goto lg.label]
  | some ℓ =>
      match swapUnder lg.ins with
      | none => none
      | some sw => some (.jump .pushLabel ℓ :: (plainPoints sw ++ [.jump .goto lg.label]))

/-- The index in the logical vector `outs ++ bypass` of the value `i` of `bypass ++ outs`,
with `b` bypass values and `q` outputs. -/
def stackIndex (b q i : Nat) : Nat :=
  if i < b then i + q else i - b

/-- The code of a route from a boundary with `b` bypass values, `q` outputs, and `nStk`
stack-resident values (`(b + q) - nStk` spilled). When `diagramSpillSlots w = 0`, uses pure
register `shuffle`; otherwise uses `spillShuffle`. -/
def transfer (w : WiringDiagram S) (b q nStk : Nat) (r : WireRoute) :
    Option (List (Point evmTarget EvmLabel)) :=
  let K := diagramSpillSlots w
  match landing w r.dest with
  | none => none
  | some lg =>
      let idxs := (lg.order r.portSrc).map (stackIndex b q)
      if K = 0 then
        if r.portSrc.length = lg.bypass + lg.ins ∧ nStk = b + q ∧
           lg.stkSize = lg.bypass + lg.ins ∧ b + q + r.portSrc.length + 2 ≤ 1024 then
          match shuffle (b + q) idxs with
          | none => none
          | some sc =>
              match lg.jump with
              | none => none
              | some jc => some (plainPoints sc ++ jc)
        else none
      else
        if r.portSrc.length = lg.bypass + lg.ins ∧ nStk ≤ b + q ∧
           lg.stkSize ≤ lg.bypass + lg.ins ∧ lg.stkSize + 2 ≤ 1024 then
          match spillShuffle K nStk (b + q - nStk)
              (idxs.take lg.stkSize) (idxs.drop lg.stkSize) with
          | none => none
          | some sc =>
              match lg.jump with
              | none => none
              | some jc => some (plainPoints sc ++ jc)
        else none

/-- The code of a route of a list of routes; no code for an index with no route. -/
def transferAt (w : WiringDiagram S) (b q nStk : Nat) (routes : List (Option WireRoute))
    (idx : Nat) : Option (List (Point evmTarget EvmLabel)) :=
  match nth? routes idx with
  | none => none
  | some none => none
  | some (some r) => transfer w b q nStk r

/-! ### Boxes -/

/-- The code of an operation box with the one bypass case `B`: the label of the box, the code
of the operation, and the code of the route after it. -/
def opBoxCode (ops : OpCode S) (w : WiringDiagram S) (i : Nat) (o : S.Op) (B : List Ty)
    (routes : List (Option WireRoute)) : Option (List (Point evmTarget EvmLabel)) :=
  let K := diagramSpillSlots w
  let a := (S.inVals o).length
  let q := (S.outVals o).length
  let stkB := bypassOnStack K (maxNat a q) B.length
  if (K = 0 ∨ maxNat a q ≤ 12) ∧ a + ops.extra o + stkB ≤ 1024 then
    match transferAt w B.length q (q + stkB) routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) with
    | none => none
    | some tc =>
        some (.label (boxLabel i 0 (a + stkB)) ::
          (ops.code o (Entry.words stkB) (.inner i) ++ tc))
  else none

/-- The code after the shared code of an operation box for the bypass case `m`: the label
after the box and the code of the route. Each bypass case has `b` logical bypass values. -/
def afterCase (w : WiringDiagram S) (i : Nat) (o : S.Op) (b : Nat)
    (routes : List (Option WireRoute)) (m : Nat) (B : List Ty) :
    Option (List (Point evmTarget EvmLabel)) :=
  let K := diagramSpillSlots w
  let a := (S.inVals o).length
  let q := (S.outVals o).length
  let stkB := bypassOnStack K (maxNat a q + 1) b
  if B.length = b then
    match transferAt w b q (q + stkB) routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) with
    | none => none
    | some tc => some (.label (afterLabel i m (q + stkB)) :: tc)
  else none

/-- The labels after the shared code of box `i`, on a stack of `n` words: one for each bypass
case of `cases`, with its index from `m`. -/
def afterLabels {α : Type} (i n : Nat) : Nat → List α → List EvmLabel
  | _, [] => []
  | m, _ :: cases => afterLabel i m n :: afterLabels i n (m + 1) cases

/-- The return from the shared code of an operation with `q` outputs: a return point, the
`JUMP` to the address below the output, with the labels `ℓs` that it can leave to as its
references. There is no code for more than one output. -/
def returnCode (ℓs : List EvmLabel) : Nat → Option (List (Point evmTarget EvmLabel))
  | 0 => some [.ret .jump ℓs]
  | q + 1 =>
      match q with
      | 0 => some [.plain (.swap ⟨0, by decide⟩), .ret .jump ℓs]
      | _ + 1 => none

/-- The code of an operation box with the bypass cases `cases` of `b` logical values each: the
label of the shared code, the code of the operation above the address of the label after the box,
the return to this address with the label after the box for each bypass case as its references,
and the code after the box for each bypass case. -/
def sharedBoxCode (ops : OpCode S) (w : WiringDiagram S) (i : Nat) (o : S.Op) (b : Nat)
    (cases : List (List Ty)) (routes : List (Option WireRoute)) :
    Option (List (Point evmTarget EvmLabel)) :=
  let K := diagramSpillSlots w
  let a := (S.inVals o).length
  let q := (S.outVals o).length
  let stkB := bypassOnStack K (maxNat a q + 1) b
  if (K = 0 ∨ maxNat a q ≤ 11) ∧ a + ops.extra o + (stkB + 1) ≤ 1024 then
    match returnCode (afterLabels i (q + stkB) 0 cases) q with
    | none => none
    | some rc =>
        match concatCases (afterCase w i o b routes) 0 cases with
        | none => none
        | some ac =>
            some (.label (sharedLabel i a (q + stkB) stkB) ::
              (ops.code o (.ret (q + stkB) :: Entry.words stkB) (.inner i) ++
                (rc ++ ac)))
  else none

/-- The code of a branch box for the bypass case `m` with the logical bypass values `B`: the
label of the case, the jump on the flag to the label of the true case, the code of the route of
the false case, the label of the true case, and the code of its route. -/
def branchCase (w : WiringDiagram S) (i : Nat) (boolTy : Ty)
    (routes : List (Option WireRoute)) (m : Nat) (B : List Ty) :
    Option (List (Point evmTarget EvmLabel)) :=
  let K := diagramSpillSlots w
  let stkB := bypassOnStack K 1 B.length
  if stkB + 2 ≤ 1024 then
    match transferAt w B.length 0 stkB routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) with
    | none => none
    | some tT =>
        match transferAt w B.length 0 stkB routes
            (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) with
        | none => none
        | some tF =>
            some (.label (boxLabel i m (1 + stkB)) ::
              .jump .iftrue (takenLabel i m stkB) ::
              (tF ++ .label (takenLabel i m stkB) :: tT))
  else none

/-- The code of box `i`. -/
def lowerBox (ops : OpCode S) (w : WiringDiagram S) (i : Nat) (bspec : BoxSpec S) :
    Option (List (Point evmTarget EvmLabel)) :=
  match nth? w.afterBox i with
  | none => none
  | some routes =>
      match bspec.kind with
      | .branch boolTy => concatCases (branchCase w i boolTy routes) 0 bspec.bypass
      | .op o =>
          match bspec.bypass with
          | [] => some []
          | B :: rest =>
              match rest with
              | [] => opBoxCode ops w i o B routes
              | B' :: rest' => sharedBoxCode ops w i o B.length (B :: B' :: rest') routes

/-- Each return point of a listing has each of its references one time. -/
def returnsDistinct : List (Point evmTarget EvmLabel) → Bool
  | [] => true
  | .plain _ :: l => returnsDistinct l
  | .jump _ _ :: l => returnsDistinct l
  | .label _ :: l => returnsDistinct l
  | .ret _ ℓs :: l => distinct ℓs && returnsDistinct l

/-- The checks of a listing from the shape `ψ₁` to the shape `ψ₂`: it has a type, it binds each
key one time at most, it binds each label that it has a reference to, each of its return points
has each reference one time, it binds no key of the code around a diagram, and its size is
below `2 ^ 16`. -/
def listingOk (ψ₁ ψ₂ : List Entry) (l : List (Point evmTarget EvmLabel)) : Bool :=
  wellShaped Prod.snd ψ₁ ψ₂ l
    && distinct ((binders l).map Prod.fst)
    && (references l).all (fun ℓ => (binders l).contains ℓ)
    && returnsDistinct l
    && (binders l).all (fun ℓ => !ℓ.1.isOuter)
    && decide (listingSize l < 2 ^ 16)

end Diagram

end EvmLower

open EvmLower in
/-- The listing of a diagram with one outer input case and one outer output case: the code of
the entry route from the stack of the input values, the code of each box, and the label of the
exit. When `diagramSpillSlots w = 0`, all outer inputs and outputs sit on the stack; when
`diagramSpillSlots w > 0`, the stack carries the top `min 12` values and the remainder sits in
spill memory slots `0 ..`. -/
def lowerDiagram {Ty Eff : Type} {S : Signature Ty Eff} (ops : OpCode S) (w : WiringDiagram S) :
    Option (List (Point evmTarget EvmLabel)) :=
  let K := diagramSpillSlots w
  let nIn := w.outerIn.portCount 0
  let nOut := w.outerOut.portCount 0
  if w.outerIn.length = 1 ∧ w.outerOut.length = 1 then
    match transferAt w 0 nIn (outerStk K nIn) w.entry 0 with
    | none => none
    | some ec =>
        match concatCases (lowerBox ops w) 0 w.boxes with
        | none => none
        | some bc =>
            match listingOk (Entry.words (outerStk K nIn))
                (Entry.words (outerStk K nOut)) (ec ++ (bc ++ [.label (exitLabel w)])) with
            | true => some (ec ++ (bc ++ [.label (exitLabel w)]))
            | false => none
  else none

/-! ### The code of the operations of the EVM signature -/

/-- The code of the test of an index below `len`, on a stack with the index on top of `rest`:
a revert when the index is not below `len`, and the label `ℓ` with the index on top of `rest`
after it. -/
def boundTest (len : Nat) (ℓ : EvmLabel) : List (Point evmTarget EvmLabel) :=
  [.plain (.dup ⟨0, by decide⟩), .plain (pushWord len), .plain .gt, .jump .iftrue ℓ,
    .plain .push0, .plain .push0, .plain .revert, .label ℓ]

/-- The code of the operations of `evmSig`. A constant is a `PUSH` of its word, an arithmetic
operation or a comparison is its opcode, a read or a write of a slot is a `PUSH` of the key
and `SLOAD` or `SSTORE`, a read or a write of an array is the test of the index and the same
code at the key `base + index`, and `assertNonZero` is a jump over a revert. -/
def evmOpCode : OpCode evmSig where
  code o rest key :=
    match o with
    | .const n => [.plain (pushWord (wrap256 n))]
    | .add => [.plain .add]
    | .sub => [.plain .sub]
    | .mul => [.plain .mul]
    | .div => [.plain .div]
    | .mod => [.plain .mod]
    | .eq => [.plain .eq]
    | .lt => [.plain .lt]
    | .gt => [.plain .gt]
    | .isZero => [.plain .iszero]
    | .callvalue => [.plain .callvalue]
    | .sload k => [.plain (pushWord k), .plain .sload]
    | .sstore k => [.plain (pushWord k), .plain .sstore]
    | .aload base len =>
        boundTest len (key 0, .word :: rest) ++
          [.plain (pushWord base), .plain .add, .plain .sload]
    | .astore base len =>
        boundTest len (key 0, .word :: .word :: rest) ++
          [.plain (pushWord base), .plain .add, .plain .sstore]
    | .assertNonZero =>
        [.jump .iftrue (key 0, rest), .plain .push0, .plain .push0, .plain .revert,
          .label (key 0, rest)]
  extra o :=
    match o with
    | .const _ => 1
    | .add => 0
    | .sub => 0
    | .mul => 0
    | .div => 0
    | .mod => 0
    | .eq => 0
    | .lt => 0
    | .gt => 0
    | .isZero => 0
    | .callvalue => 1
    | .sload _ => 1
    | .sstore _ => 1
    | .aload _ _ => 2
    | .astore _ _ => 2
    | .assertNonZero => 1

end Sonatina
