import Sonatina.EvmOps
import Sonatina.MiniStele
import Sonatina.Lowering

/-!
# The compilation of MiniStele to Layer 1 regions

`compile n s` is the region of a statement `s` on `n` local variables. The arguments and the
output values of the region are the local variables, and the nodes of the region are in the
order of the evaluation of the statement.

- A literal, an operator, the value of the call, and a read of a storage slot are one
  operation. A read of a local variable is the reference that holds it, and a local variable
  with no place is the word `0`.
- A division or a remainder is `assertNonZero` on the divisor and then the operation. A read
  or a write of an array is `aload` or `astore`, which stops the run at an index that is not
  below the bound. `require` is `assertNonZero`.
- A conditional expression with arms that read no token (`SExpr.isPure`) is a flat `select`.
  With another arm it is a `gamma`, so the run evaluates only the arm that the condition
  takes.
- A conditional statement is a `gamma`. A `while` loop is a `gamma` on the condition with a
  `theta` in its first branch; one round of the `theta` is the body and then the condition.

Each operation threads the tokens of its signature, and a `gamma` threads the tokens of its
two branches (`SExpr.effs`, `SStmt.effs`).
-/

set_option autoImplicit false

namespace Sonatina.MiniStele

/-! ### The tokens of the syntax -/

/-- A list of tokens with the token `e`, one time. -/
def addEff (es : List EvmEff) (e : EvmEff) : List EvmEff :=
  if es.contains e then es else es ++ [e]

/-- The tokens of two lists, each one time. -/
def unionEffs (es fs : List EvmEff) : List EvmEff := fs.foldl addEff es

/-- An operator with a value at each pair of words. -/
def SBinOp.isTotal : SBinOp → Bool
  | .add => true
  | .sub => true
  | .mul => true
  | .div => false
  | .mod => false
  | .eq => true
  | .lt => true
  | .gt => true

/-- The operation of an operator. -/
def SBinOp.op : SBinOp → EvmOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .eq => .eq
  | .lt => .lt
  | .gt => .gt

/-- The tokens of an operator. -/
def SBinOp.effs (op : SBinOp) : List EvmEff :=
  if op.isTotal then [] else [.exit]

/-- The tokens that the evaluation of an expression threads. -/
def SExpr.effs : SExpr → List EvmEff
  | .lit _ => []
  | .var _ => []
  | .bin op l r => unionEffs (unionEffs l.effs r.effs) op.effs
  | .ite c t f => unionEffs (unionEffs c.effs t.effs) f.effs
  | .callvalue => []
  | .sload k => [.slot k]
  | .aload base len idx => unionEffs idx.effs [.array base len, .exit]

/-- An expression that reads no token: it has a value in each state. -/
def SExpr.isPure : SExpr → Bool
  | .lit _ => true
  | .var _ => true
  | .bin op l r => op.isTotal && l.isPure && r.isPure
  | .ite c t f => c.isPure && t.isPure && f.isPure
  | .callvalue => true
  | .sload _ => false
  | .aload _ _ _ => false

/-- The tokens that the run of a statement threads. -/
def SStmt.effs : SStmt → List EvmEff
  | .skip => []
  | .assign _ e => e.effs
  | .sstore k e => unionEffs e.effs [.slot k]
  | .astore base len idx e => unionEffs (unionEffs idx.effs e.effs) [.array base len, .exit]
  | .require c => unionEffs c.effs [.exit]
  | .seq s₁ s₂ => unionEffs s₁.effs s₂.effs
  | .ifElse c t f => unionEffs (unionEffs c.effs t.effs) f.effs
  | .whileLoop c body => unionEffs c.effs body.effs

/-! ### The builder of a node table -/

/-- The references of `n` arguments. -/
def argRefs (n : Nat) : List ValRef := (Ctx.ofArgs (List.replicate n EvmTy.word)).refs

/-- The references of `n` outputs of node `u`. -/
def resRefs (u : NodeId) (n : Nat) : List ValRef :=
  (Ctx.ofOuts u (List.replicate n EvmTy.word)).refs

/-- The current reference of a token: its last reference in `effs`, or its entry. -/
def effRef : List (EvmEff × EffRef EvmEff) → EvmEff → EffRef EvmEff
  | [], e => .entry e
  | (e', ref) :: rest, e => if e' = e then ref else effRef rest e

/-- The references of tokens with the reference `ref` of the token `e`. -/
def setEff : List (EvmEff × EffRef EvmEff) → EvmEff → EffRef EvmEff →
    List (EvmEff × EffRef EvmEff)
  | [], e, ref => [(e, ref)]
  | (e', ref') :: rest, e, ref =>
      if e' = e then (e, ref) :: rest else (e', ref') :: setEff rest e ref

/-- A node table in construction: the nodes in order, the reference of each local variable,
and the current reference of each token that a node has threaded. -/
structure Builder where
  nodes : List (Node evmSig)
  vars : List ValRef
  effs : List (EvmEff × EffRef EvmEff)

namespace Builder

/-- The builder at the entry of a region with `n` local variables. -/
def init (n : Nat) : Builder := ⟨[], argRefs n, []⟩

/-- The builder with one more node that threads the tokens `es`. -/
def emit (b : Builder) (es : List EvmEff)
    (node : List (EvmEff × EffRef EvmEff) → Node evmSig) : Builder :=
  { nodes := b.nodes ++ [node (es.map fun e => (e, effRef b.effs e))]
    vars := b.vars
    effs := es.foldl (fun acc e => setEff acc e (.after b.nodes.length e)) b.effs }

/-- The builder with one more operation on the values `vs`. -/
def op (b : Builder) (o : EvmOp) (vs : List ValRef) : Builder :=
  b.emit (evmSig.effects o) fun es => .op o vs es

/-- The builder with one more `select` of one word on the flag `c`. -/
def select (b : Builder) (c t f : ValRef) : Builder :=
  b.emit [] fun _ => .select [.word] c [t] [f]

/-- The builder with one more `gamma` on the flag `c`. The arguments of the `gamma` are the
local variables, and it threads the tokens `es`. -/
def gamma (b : Builder) (c : ValRef) (es : List EvmEff) (onTrue onFalse : Region evmSig) :
    Builder :=
  b.emit es fun refs => .gamma c b.vars refs [onTrue, onFalse]

/-- The first output of the next node. -/
def next (b : Builder) : ValRef := .res b.nodes.length 0

/-- The builder with the references `vars` of the local variables. -/
def withVars (b : Builder) (vars : List ValRef) : Builder := { b with vars := vars }

/-- The region of a node table with `n` arguments, the tokens `es`, and the output values
`outs`. -/
def region (b : Builder) (n : Nat) (es : List EvmEff) (outs : List ValRef) : Region evmSig :=
  .mk (List.replicate n .word) es b.nodes outs (es.map fun e => (e, effRef b.effs e))

end Builder

/-- The region of a loop: one `theta` on the local variables with the round `round`. -/
def loopRegion (n : Nat) (es : List EvmEff) (round : Region evmSig) : Region evmSig :=
  .mk (List.replicate n .word) es [.theta (argRefs n) (es.map fun e => (e, .entry e)) round]
    (resRefs 0 n) (es.map fun e => (e, .after 0 e))

/-- The region with no node: the local variables pass. -/
def skipRegion (n : Nat) (es : List EvmEff) : Region evmSig :=
  .mk (List.replicate n .word) es [] (argRefs n) (es.map fun e => (e, .entry e))

/-! ### Expressions and statements -/

/-- The nodes of an operator on the values `x` and `y`: an operator with no value at the
divisor `0` has `assertNonZero` on `y` before its operation. -/
def binNodes (op : SBinOp) (x y : ValRef) (b : Builder) : Builder × ValRef :=
  let b₁ := if op.isTotal then b else b.op .assertNonZero [y]
  (b₁.op op.op [x, y], b₁.next)

/-- The nodes of an expression after the nodes of `b`, and the reference of its value. -/
def compileSExpr : SExpr → Builder → Builder × ValRef
  | .lit n, b => (b.op (.const n) [], b.next)
  | .var v, b =>
      match nth? b.vars v with
      | some ref => (b, ref)
      | none => (b.op (.const 0) [], b.next)
  | .bin op l r, b =>
      let p₁ := compileSExpr l b
      let p₂ := compileSExpr r p₁.1
      binNodes op p₁.2 p₂.2 p₂.1
  | .ite c t f, b =>
      let p₀ := compileSExpr c b
      if t.isPure && f.isPure then
        let p₁ := compileSExpr t p₀.1
        let p₂ := compileSExpr f p₁.1
        (p₂.1.select p₀.2 p₁.2 p₂.2, p₂.1.next)
      else
        let n := b.vars.length
        let es := unionEffs t.effs f.effs
        let pT := compileSExpr t (.init n)
        let pF := compileSExpr f (.init n)
        (p₀.1.gamma p₀.2 es (pT.1.region n es [pT.2]) (pF.1.region n es [pF.2]), p₀.1.next)
  | .callvalue, b => (b.op .callvalue [], b.next)
  | .sload k, b => (b.op (.sload k) [], b.next)
  | .aload base len idx, b =>
      let p := compileSExpr idx b
      (p.1.op (.aload base len) [p.2], p.1.next)

/-- The nodes of a statement after the nodes of `b`. -/
def compileSStmt : SStmt → Builder → Builder
  | .skip, b => b
  | .assign v e, b =>
      let p := compileSExpr e b
      p.1.withVars (update p.1.vars v p.2)
  | .sstore k e, b =>
      let p := compileSExpr e b
      p.1.op (.sstore k) [p.2]
  | .astore base len idx e, b =>
      let p₁ := compileSExpr idx b
      let p₂ := compileSExpr e p₁.1
      p₂.1.op (.astore base len) [p₁.2, p₂.2]
  | .require c, b =>
      let p := compileSExpr c b
      p.1.op .assertNonZero [p.2]
  | .seq s₁ s₂, b => compileSStmt s₂ (compileSStmt s₁ b)
  | .ifElse c t f, b =>
      let p := compileSExpr c b
      let n := b.vars.length
      let es := unionEffs t.effs f.effs
      let bT := compileSStmt t (.init n)
      let bF := compileSStmt f (.init n)
      (p.1.gamma p.2 es (bT.region n es bT.vars) (bF.region n es bF.vars)).withVars
        (resRefs p.1.nodes.length n)
  | .whileLoop c body, b =>
      let p := compileSExpr c b
      let n := b.vars.length
      let es := unionEffs c.effs body.effs
      let pR := compileSExpr c (compileSStmt body (.init n))
      (p.1.gamma p.2 es (loopRegion n es (pR.1.region n es (pR.2 :: pR.1.vars)))
        (skipRegion n es)).withVars (resRefs p.1.nodes.length n)

/-- The region of a statement on `n` local variables. -/
def compile (n : Nat) (s : SStmt) : Region evmSig :=
  let b := compileSStmt s (.init n)
  b.region n s.effs b.vars

/-- The depth of the regions of an expression. -/
def SExpr.depth : SExpr → Nat
  | .lit _ => 0
  | .var _ => 0
  | .bin _ l r => max l.depth r.depth
  | .ite c t f => max c.depth (max t.depth f.depth + 1)
  | .callvalue => 0
  | .sload _ => 0
  | .aload _ _ idx => idx.depth

/-- The depth of the regions of a statement. -/
def SStmt.depth : SStmt → Nat
  | .skip => 0
  | .assign _ e => e.depth
  | .sstore _ e => e.depth
  | .astore _ _ idx e => max idx.depth e.depth
  | .require c => c.depth
  | .seq s₁ s₂ => max s₁.depth s₂.depth
  | .ifElse c t f => max c.depth (max t.depth f.depth + 1)
  | .whileLoop c body => max c.depth (max c.depth body.depth + 2)

end Sonatina.MiniStele
