import Stele.Interp
import Frontend.Checks.Functions

/-!
# The run of a MiniStele function and the run of its Stele transition

Each check runs one transition of the contract two times, from one value of the call, one list
of arguments, and the words of the first storage slots. The first run is the run of the
translated MiniStele function (`observe`). The second run is the run of the body by the
executable semantics of EquiVM (`Stele.Interp.execFuncBody`), with the Solidity layout of the
storage of the contract. The two observations are equal: the returned words and the words of
the storage slots of the account, or a revert.

The run of a MiniStele function is a result of its big-step relation (`SFun.run_sound`), and
the relation has the soundness theorem of the compiler (`compile_sound`, `lower_runs`,
`lower_stops`).

These checks are compiled observations.
-/

set_option autoImplicit false

namespace Frontend.Checks

/-- The configuration of the interpreter: the Solidity layout of the storage of the
contract. -/
def config : Stele.Config :=
  { storageBackend := solidityStorage! [demo.structs] [demo.storage]
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := fun code _ => some code }

/-- The account of the contract. -/
def owner : EVM.Address := .ofNat 256

/-- The storage of the account, with the listed words at its first slots. -/
def storageOf (slots : List Nat) : Ethereum.Storage :=
  ((List.range slots.length).zip slots).foldl
    (fun m (k, v) => m.insert (.ofNat k) (.ofNat v)) ∅

/-- The state of the machine: the value of the call, and the storage of the account. -/
def machine (cv : Nat) (slots : List Nat) : EVM.State :=
  { (default : EVM.State) with
    executionEnv :=
      { (default : Ethereum.ExecutionEnv) with
        codeOwner := owner, perm := true, weiValue := .ofNat cv }
    accountMap := (∅ : Ethereum.AccountMap).insert owner
      { (default : Ethereum.Account) with storage := storageOf slots } }

/-- An oracle for a body that makes no call. -/
def oracle : Stele.Interp.Oracle Unit :=
  { call := fun _ _ _ => .error "no call"
    create := fun _ _ _ => .error "no create"
    gasLeft := fun ω _ => (.ofNat 0, ω) }

/-- The locals of a frame, from the parameters and their words. -/
def localsOf : List Stele.Param → List Nat → Stele.Store
  | p :: ps, v :: vs => (localsOf ps vs).insert p.name (.int v)
  | _, _ => ∅

/-- The word of the slot `j` of the account. -/
def accountSlot (state : EVM.State) (j : Nat) : Nat :=
  ((state.lookupAccount owner).option ⟨0⟩ (Ethereum.Account.lookupStorage (k := .ofNat j))).toNat

/-- The returned words of a list of integer values in the range of a word. -/
def wordsOf : List Stele.Value → Option (List Nat)
  | [] => some []
  | .int (.ofNat k) :: rest => (wordsOf rest).map (k :: ·)
  | _ :: _ => none

/-- The configuration of the interpreter for `wideContract`. -/
def wideConfig : Stele.Config :=
  { storageBackend := solidityStorage! [wideContract.structs] [wideContract.storage]
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := fun code _ => some code }

/-- The observation of the run of a transition of a contract by the interpreter of Stele. -/
def interpretIn (c : Stele.ContractDecl) (cfg : Stele.Config) (name : String)
    (fuel cv : Nat) (args slots : List Nat) : Observation :=
  match findTransition c.transitions name with
  | none => .rejected (.noTransition name)
  | some t =>
      let frame : Stele.Frame := { contract := c, locals := localsOf t.params args }
      match (Stele.Interp.execFuncBody fuel oracle () cfg frame (machine cv slots) t.body).1
        with
      | .result (.returned _ state' values) =>
          match wordsOf (values.getD []) with
          | some ws => .returned ws ((List.range slots.length).map (accountSlot state'))
          | none => .rejected .returnType
      | .result .reverted => .reverted
      | .outOfFuel => .limit
      | _ => .rejected .statement

/-- The observation of the run of a transition of `demo` by the interpreter of Stele. -/
def interpret (name : String) (fuel cv : Nat) (args slots : List Nat) : Observation :=
  interpretIn demo config name fuel cv args slots

/-- The observation of the run of a transition of `wideContract` by the interpreter of Stele. -/
def interpretWide (name : String) (fuel cv : Nat) (args slots : List Nat) : Observation :=
  interpretIn wideContract wideConfig name fuel cv args slots

/-- The two observations of one transition are equal. -/
def agree (name : String) (cv : Nat) (args slots : List Nat) : Bool :=
  observe name 64 cv args slots == interpret name 4096 cv args slots

/-- The two observations of one transition of `wideContract` are equal. -/
def agreeWide (name : String) (cv : Nat) (args slots : List Nat) : Bool :=
  observeIn wideContract name 64 cv args slots == interpretWide name 4096 cv args slots

-- Arithmetic under casts, a write of storage, and a read of storage.
#guard agree "update" 0 [3, 4] [10, 0]
#guard agree "update" 1 [3, 4] [10, 0]
#guard agree "update" 0 [1, 2 ^ 256 - 1] [0, 0]
#guard agree "update" 0 [2 ^ 200, 2 ^ 100] [2 ^ 255, 7]
#guard agree "update" 0 [5, 0] [1, 0]

-- Conditionals and loops.
#guard agree "larger" 0 [3, 5] []
#guard agree "larger" 0 [7, 2] []
#guard agree "sum" 0 [4] []
#guard agree "sum" 0 [0] []
#guard agree "sum" 0 [20] []

-- Reverts of `require` and of a division by zero, and the operands that `&&`, `||`, and a
-- conditional expression do not evaluate.
#guard agree "guarded" 0 [7, 2] []
#guard agree "guarded" 0 [7, 0] []
#guard agree "lazy" 0 [7, 0] []
#guard agree "lazy" 0 [1, 2] []
#guard agree "lazy" 0 [9, 2] []
#guard agree "choose" 0 [0, 0] []
#guard agree "choose" 0 [1, 0] []
#guard agree "choose" 0 [1, 1] []

-- Arrays: the slots of the Solidity layout, and the revert at the bound.
#guard agree "put" 0 [0, 9] [1, 0, 0, 0, 0, 5]
#guard agree "put" 0 [3, 9] [1, 2, 3, 4, 5, 6]
#guard agree "put" 0 [4, 9] [1, 0, 0, 0, 0, 5]
#guard agree "put" 0 [2 ^ 256 - 1, 9] [1, 0, 0, 0, 0, 5]
#guard agree "fill" 0 [4] [0, 7, 7, 7, 7, 0]
#guard agree "fill" 0 [5] [0, 7, 7, 7, 7, 0]
#guard agree "fill" 0 [0] [0, 7, 7, 7, 7, 0]

-- The value of the call, and two returned words.
#guard agree "pay" 9 [30] [0]
#guard agree "pay" (2 ^ 256 - 1) [2] [0]
#guard agree "pay" 0 [13] [4]

-- Declarations in blocks.
#guard agree "blocks" 0 [0] []
#guard agree "blocks" 0 [5] []

-- 20-variable `wideContract.compute`: both branches, loop, storage, deep return, and reverts.
#guard agreeWide "compute" 0 [2, 3, 4, 5, 1, 3] [100, 0]
#guard agreeWide "compute" 0 [2, 3, 4, 5, 0, 2] [10, 99]
#guard agreeWide "compute" 0 [1, 2, 3, 4, 1, 0] [5, 7]
#guard agreeWide "compute" 0 [2, 3, 4, 0, 1, 3] [100, 0]
#guard agreeWide "compute" 1 [2, 3, 4, 5, 1, 3] [100, 0]

end Frontend.Checks
