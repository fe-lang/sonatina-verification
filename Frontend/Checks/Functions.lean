import Stele.Notation
import Frontend.Stele
import Sonatina.MiniSteleLower

/-!
# Functions of a Stele contract as MiniStele functions

The contract is in the notation of EquiVM. Each check translates a transition to a MiniStele
function and runs it from a value of the call, a list of arguments, and the words of the first
storage slots.

- `observe` is the run of the MiniStele function (`SFun.run`). Its observation has the
  returned words and the words of the slots, a revert, the bound on the rounds of a loop, or
  the reason for which the translation rejects the transition.
- `observeDiagram` is the run of the Layer 2 diagram of the function (`lower`). A run with no
  result is `none`.

These checks are compiled observations.
-/

set_option autoImplicit false

namespace Frontend.Checks

open Sonatina Sonatina.MiniStele Stele.Notation

def demo : Stele.ContractDecl := solidity% contract Demo {
  uint256 total;
  uint256[4] cells;
  uint256 count;
  constructor() payable { }

  function update(uint256 x, uint256 y) external returns (uint256) {
    uint256 z = uint256(x * y + 3);
    total = uint256(total + z);
    return uint256(total - x);
  }

  function larger(uint256 x, uint256 y) external returns (uint256) {
    uint256 m = x;
    if (x < y) { m = y; }
    return m;
  }

  function sum(uint256 k) external returns (uint256) {
    uint256 acc = 0;
    uint256 i = k;
    while (0 < i) { acc = uint256(acc + i); i = uint256(i - 1); }
    return acc;
  }

  function guarded(uint256 x, uint256 y) external returns (uint256) {
    require(!(y == 0));
    bool ok = true && (x >= y || x != y);
    return x / y;
  }

  function lazy(uint256 x, uint256 y) external returns (uint256) {
    uint256 r = 2;
    if (y != 0 && x / y == 0) { r = 1; }
    return r;
  }

  function choose(uint256 c, uint256 x) external returns (uint256) {
    return c == 0 ? 5 : 1 / x;
  }

  function put(uint256 i, uint256 v) external returns (uint256) {
    cells[i] = v;
    count = uint256(count + 1);
    return cells[i];
  }

  function fill(uint256 n) external {
    uint256 i = 0;
    while (i < n) { cells[i] = uint256(i * i); i = uint256(i + 1); }
  }

  function pay(uint256 x) external payable returns (uint256, uint256) {
    total = msg.value;
    return (uint256(x + msg.value), x % 7);
  }

  function blocks(uint256 x) external returns (uint256) {
    uint256 r = 0;
    if (x == 0) { uint256 t = 1; r = t; } else { uint256 t = 2; r = t; }
    uint256 t = uint256(r + 10);
    return t;
  }

  function unbounded(uint256 x, uint256 y) external returns (uint256) {
    return x + y;
  }

  function shadow(uint256 x) external returns (uint256) {
    uint256 x = 1;
    return x;
  }

  function leak(uint256 x) external returns (uint256) {
    if (x == 0) { uint256 t = 1; }
    return t;
  }
}

/-- A 20-variable Stele contract (`6` parameters and `14` locals) that exercises boundary-window
spilling across arithmetic, `require`, `if`/`else`, `while`, storage read/write, and deep return
variables (`var 19` and `var 6`). -/
def wideContract : Stele.ContractDecl := solidity% contract Wide {
  uint256 total;
  uint256 last;
  constructor() payable { }

  function compute(uint256 a, uint256 b, uint256 c, uint256 d, uint256 flag, uint256 n)
      external returns (uint256, uint256) {
    require(!(d == 0));
    uint256 t0 = uint256(a + 1);
    uint256 t1 = uint256(b + 2);
    uint256 t2 = uint256(c + 3);
    uint256 t3 = uint256(d + 4);
    uint256 t4 = uint256(t0 + t1);
    uint256 t5 = uint256(t2 + t3);
    uint256 t6 = uint256(t4 + t5);
    uint256 t7 = uint256(a * b);
    uint256 t8 = uint256(c * d);
    uint256 t9 = uint256(t7 + t8);
    uint256 step = 0;
    uint256 acc = 0;
    uint256 i = n;
    uint256 deepOut = 0;
    if (flag != 0) {
      step = uint256(t6 + t9);
    } else {
      step = uint256(t6 + a);
    }
    while (0 < i) {
      acc = uint256(acc + step);
      i = uint256(i - 1);
    }
    total = uint256(total + acc);
    last = step;
    deepOut = uint256(acc + t9);
    return (deepOut, t0);
  }
}

/-- The observation of a run. -/
inductive Observation where
  | returned (values : List Nat) (slots : List Nat)
  | reverted
  | limit
  | rejected (reason : Error)
  deriving BEq

/-- The storage of MiniStele with the words `slots` at the first slots: a slot is its word,
and the element `i` of an array from `base` is the word of the slot `base + i`. -/
def storeOf (slots : List Nat) : Store where
  slot := fun k => slots.getD k 0
  arr := fun base _ i => slots.getD (base + i) 0

/-- The word of the slot `j` of a storage with the words `slot` of its slots and the words
`arr` of its arrays: the word of the storage variable at the slot, or the word `d`. -/
def slotWord (slot : Nat → Nat) (arr : Nat → Nat → Nat → Nat) (d : Nat) :
    List (String × Place) → Nat → Nat
  | [], _ => d
  | (_, .slot k) :: rest, j => if j = k then slot k else slotWord slot arr d rest j
  | (_, .array base len) :: rest, j =>
      if base ≤ j ∧ j < base + len then arr base len (j - base)
      else slotWord slot arr d rest j

/-- The words of the first slots after a run that starts with the words `slots`. -/
def slotWords (slot : Nat → Nat) (arr : Nat → Nat → Nat → Nat) (places : List (String × Place))
    (slots : List Nat) : List Nat :=
  (List.range slots.length).map fun j => slotWord slot arr (slots.getD j 0) places j

/-- The run of a transition of a contract as a MiniStele function, with at most `rounds`
rounds of each loop. -/
def observeIn (c : Stele.ContractDecl) (name : String) (rounds cv : Nat)
    (args slots : List Nat) : Observation :=
  match elabFunction c name, elabLayout 0 c.storage with
  | .error reason, _ => .rejected reason
  | _, .error reason => .rejected reason
  | .ok f, .ok places =>
      match f.run cv rounds args (storeOf slots) with
      | none => .limit
      | some none => .reverted
      | some (some (values, σ)) => .returned values (slotWords σ.slot σ.arr places slots)

/-- The run of a transition of `demo` as a MiniStele function. -/
def observe (name : String) (rounds cv : Nat) (args slots : List Nat) : Observation :=
  observeIn demo name rounds cv args slots

/-- The run of the Layer 2 diagram of a transition of a contract: the returned words and the
words of the slots. -/
def observeDiagramIn (c : Stele.ContractDecl) (name : String) (cv : Nat)
    (args slots : List Nat) : Option (List Nat × List Nat) :=
  match elabFunction c name, elabLayout 0 c.storage with
  | .ok f, .ok places =>
      match lower f.vars f.body with
      | none => none
      | some w =>
          match w.exec (evmOpSem cv) evmAsBool 4096 0 ((f.entry args).map word)
              (stateOf (storeOf slots)) with
          | none => none
          | some (_, outs, st, _) =>
              some (f.returned (outs.map wordOf),
                slotWords (fun k => st (.slot k)) (fun base len => st (.array base len)) places
                  slots)
  | _, _ => none

/-- The run of the Layer 2 diagram of a transition of `demo`. -/
def observeDiagram (name : String) (cv : Nat) (args slots : List Nat) :
    Option (List Nat × List Nat) :=
  observeDiagramIn demo name cv args slots

/-- The run of the diagram of a transition has the result of the run of the function, and no
result when the function reverts. -/
def diagramAgreesIn (c : Stele.ContractDecl) (name : String) (cv : Nat)
    (args slots : List Nat) : Bool :=
  match observeIn c name 64 cv args slots with
  | .returned values after => observeDiagramIn c name cv args slots == some (values, after)
  | .reverted => observeDiagramIn c name cv args slots == none
  | _ => false

/-- The run of the diagram has the result of the run of the function, and no result when the
function reverts. -/
def diagramAgrees (name : String) (cv : Nat) (args slots : List Nat) : Bool :=
  diagramAgreesIn demo name cv args slots

-- A declaration, a write of storage, and a read of storage, modulo `2 ^ 256`.
#guard observe "update" 64 0 [3, 4] [10, 0] == .returned [22] [25, 0]
#guard observe "update" 64 0 [1, 2 ^ 256 - 1] [0, 0] == .returned [1] [2, 0]
#guard observe "update" 64 0 [5, 0] [1, 0] == .returned [2 ^ 256 - 1] [4, 0]

-- A nonzero value of the call stops at the first `require` of a function that is not payable.
#guard observe "update" 64 1 [3, 4] [10, 0] == .reverted

-- An `if` with an assignment in one path.
#guard observe "larger" 64 0 [3, 5] [] == .returned [5] []
#guard observe "larger" 64 0 [7, 2] [] == .returned [7] []

-- A `while`, with enough rounds and at the bound.
#guard observe "sum" 4 0 [4] [] == .returned [10] []
#guard observe "sum" 3 0 [4] [] == .limit

-- A `require`, `&&`, `||`, and a division.
#guard observe "guarded" 64 0 [7, 2] [] == .returned [3] []
#guard observe "guarded" 64 0 [7, 0] [] == .reverted

-- `&&` does not evaluate the division at a zero divisor.
#guard observe "lazy" 64 0 [7, 0] [] == .returned [2] []
#guard observe "lazy" 64 0 [1, 2] [] == .returned [1] []

-- A conditional expression evaluates one arm: a division by zero in the other arm has no
-- effect, and a division by zero in the arm of the run reverts.
#guard observe "choose" 64 0 [0, 0] [] == .returned [5] []
#guard observe "choose" 64 0 [1, 0] [] == .reverted
#guard observe "choose" 64 0 [1, 1] [] == .returned [1] []

-- An array of four slots after the slot of `total`: a write in the bound, and a revert at the
-- bound.
#guard observe "put" 64 0 [2, 9] [1, 0, 0, 0, 0, 5] == .returned [9] [1, 0, 0, 9, 0, 6]
#guard observe "put" 64 0 [4, 9] [1, 0, 0, 0, 0, 5] == .reverted

-- A loop of array writes with no returned word; the fifth round is out of the bound.
#guard observe "fill" 64 0 [4] [0, 7, 7, 7, 7, 0] == .returned [] [0, 0, 1, 4, 9, 0]
#guard observe "fill" 64 0 [5] [0, 7, 7, 7, 7, 0] == .reverted

-- A payable function with two returned words.
#guard observe "pay" 64 9 [30] [0] == .returned [39, 2] [9]

-- A name of a block that ended has a new variable.
#guard observe "blocks" 64 0 [0] [] == .returned [11] []
#guard observe "blocks" 64 0 [5] [] == .returned [12] []

-- The translation rejects a sum with no cast, a declaration of a name in scope, and a use
-- after the block of a declaration.
#guard observe "unbounded" 64 0 [1, 2] [] == .rejected .uncast
#guard observe "shadow" 64 0 [5] [] == .rejected (.declared "x")
#guard observe "leak" 64 0 [5] [] == .rejected (.unbound "t")
#guard observe "absent" 64 0 [] [] == .rejected (.noTransition "absent")

-- The diagram of each function has the result of the function.
#guard diagramAgrees "update" 0 [3, 4] [10, 0]
#guard diagramAgrees "update" 1 [3, 4] [10, 0]
#guard diagramAgrees "sum" 0 [20] []
#guard diagramAgrees "lazy" 0 [7, 0] []
#guard diagramAgrees "choose" 0 [0, 0] []
#guard diagramAgrees "choose" 0 [1, 0] []
#guard diagramAgrees "put" 0 [2, 9] [1, 0, 0, 0, 0, 5]
#guard diagramAgrees "put" 0 [4, 9] [1, 0, 0, 0, 0, 5]
#guard diagramAgrees "fill" 0 [4] [0, 7, 7, 7, 7, 0]
#guard diagramAgrees "fill" 0 [5] [0, 7, 7, 7, 7, 0]
#guard diagramAgrees "pay" 9 [30] [0]
#guard diagramAgrees "blocks" 0 [5] []

-- The 20-variable `wideContract.compute`: both branches, loop, storage, deep return, and reverts.
#guard observeIn wideContract "compute" 64 0 [2, 3, 4, 5, 1, 3] [100, 0] ==
  .returned [176, 3] [250, 50]
#guard observeIn wideContract "compute" 64 0 [2, 3, 4, 5, 0, 2] [10, 99] ==
  .returned [78, 3] [62, 26]
#guard observeIn wideContract "compute" 64 0 [1, 2, 3, 4, 1, 0] [5, 7] ==
  .returned [14, 2] [5, 34]
#guard observeIn wideContract "compute" 64 0 [2, 3, 4, 0, 1, 3] [100, 0] == .reverted
#guard observeIn wideContract "compute" 64 1 [2, 3, 4, 5, 1, 3] [100, 0] == .reverted
#guard diagramAgreesIn wideContract "compute" 0 [2, 3, 4, 5, 1, 3] [100, 0]
#guard diagramAgreesIn wideContract "compute" 0 [2, 3, 4, 5, 0, 2] [10, 99]
#guard diagramAgreesIn wideContract "compute" 0 [2, 3, 4, 0, 1, 3] [100, 0]

end Frontend.Checks
