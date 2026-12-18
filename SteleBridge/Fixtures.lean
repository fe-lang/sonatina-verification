import SteleBridge.Keccak
import SteleBridge.Admission
import SteleBridge.Relocation

/-! # Concrete scalar sources and independently checked selector tables -/

set_option autoImplicit false

namespace SteleBridge.Fixtures

open Stele

def truthLayout : Layout := ⟨fun _ => none, [0x9e9f51d2], fun _ => none, []⟩

def checkedPow : ContractDecl :=
  { Pow.powContract with transitions := [
    { Pow.powTransition with body := [
      .require (.binary .eq (.env .callvalue) (.intLit 0)),
      .require (.binary .lt (.var "n") (.intLit 256)),
      .letDecl "r" (some Pow.uint256) (.intLit 1),
      .letDecl "i" (some Pow.uint256) (.intLit 0),
      .while (.binary .lt (.var "i") (.var "n")) [
        .letDecl "r" (some Pow.uint256) (.inRange Reuse.uint256Int
          (.binary .mul (.var "r") (.intLit 2))),
        .letDecl "i" (some Pow.uint256) (.inRange Reuse.uint256Int
          (.binary .add (.var "i") (.intLit 1))) ],
      .return [.var "r"] ] } ] }

def checkedPowLayout : Layout := ⟨fun _ => none, [0x442b7ffb], fun _ => none, []⟩

private def total : StorageRef := { base := "total" }
private def count : StorageRef := { base := "count" }

def deposit : TransitionDecl :=
  { name := "deposit"
    params := [{ name := "amount", ty := Pow.uint256 }]
    returnType := [Pow.uint256]
    body := [
      .require (.binary .eq (.env .callvalue) (.intLit 0)),
      .assign .storage total (.inRange Reuse.uint256Int
        (.binary .add (.storage total) (.var "amount"))),
      .return [.storage total] ] }

/-- The first round credits two units, subsequent rounds one. The loop
counter is local, while both balances are persistent. -/
def step : TransitionDecl :=
  { name := "step"
    params := [{ name := "k", ty := Pow.uint256 }]
    returnType := []
    body := [
      .require (.binary .eq (.env .callvalue) (.intLit 0)),
      .while (.binary .gt (.var "k") (.intLit 0)) [
        .ite (.binary .eq (.storage count) (.intLit 0))
          [.assign .storage total (.inRange Reuse.uint256Int
            (.binary .add (.storage total) (.intLit 2)))]
          [.assign .storage total (.inRange Reuse.uint256Int
            (.binary .add (.storage total) (.intLit 1)))],
        .assign .storage count (.inRange Reuse.uint256Int
          (.binary .add (.storage count) (.intLit 1))),
        .assign .localVar { base := "k" } (.inRange Reuse.uint256Int
          (.binary .sub (.var "k") (.intLit 1))) ],
      .return [] ] }

def get : TransitionDecl :=
  { name := "get"
    params := []
    returnType := [Pow.uint256]
    body := [.return [.storage total]] }

def vault : ContractDecl :=
  { name := "Vault"
    storage := [{ name := "total", ty := .elem (.int Reuse.uint256Int) },
                { name := "count", ty := .elem (.int Reuse.uint256Int) }]
    ctor := { params := [], body := [] }
    transitions := [deposit, step, get] }

private def wordLoc (slot : Ethereum.UInt256) : StorageAddr :=
  .leaf { slot := slot, offset := ⟨0,by decide⟩, size := ⟨32,by decide⟩,
          hbound := by decide, type := .int Reuse.uint256Int }

def vaultStorage : StorageLayout := fun ref =>
  if !ref.steps.isEmpty then none
  else if ref.base == "total" then some (wordLoc ⟨⟨0,by decide⟩⟩)
  else if ref.base == "count" then some (wordLoc ⟨⟨1,by decide⟩⟩)
  else none

def vaultLayout : Layout := ⟨vaultStorage, [0xb6b55f25, 0x3a1cde75, 0x6d4ce63c], fun _ => none, []⟩

def spin : ContractDecl :=
  { name := "Spin"
    storage := []
    ctor := { params := [], body := [] }
    transitions := [{ name := "spin", params := [], returnType := [],
                      body := [.while (.boolLit true) []] }] }

def spinLayout : Layout := ⟨fun _ => none, [0xf0acd7d5], fun _ => none, []⟩

theorem truthAgrees : truthLayout.Agrees truthLayout.cfg truthContract := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro row h; cases h),fun h => (h rfl).elim,by intro row h; cases h⟩
  change [(Ethereum.KEC (String.toByteArray (Stele.transitionSigStr truthTransition))).extract 0 4] = _
  rw [truthSelector]
  rfl

theorem checkedPowAgrees : checkedPowLayout.Agrees checkedPowLayout.cfg checkedPow := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro row h; cases h),fun h => (h rfl).elim,by intro row h; cases h⟩
  change [(Ethereum.KEC (String.toByteArray (Stele.transitionSigStr Pow.powTransition))).extract 0 4] = _
  rw [powSelector]
  rfl

theorem vaultAgrees : vaultLayout.Agrees vaultLayout.cfg vault := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,?_,fun h => (h rfl).elim,by intro row h; cases h⟩
  case refine_2 =>
    intro row h ks ne len
    change row ∈ [(_,0),(_,1)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact (ne (List.length_eq_zero_iff.mp len)).elim
  have dep : transitionSigStr deposit = "deposit(uint256)" := by
    simp [transitionSigStr, ABI.printSignature, transitionSignature, deposit, Pow.uint256,
      ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  have st : transitionSigStr step = "step(uint256)" := by
    simp [transitionSigStr, ABI.printSignature, transitionSignature, step, Pow.uint256,
      ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  simp only [vault, List.map_cons, List.map_nil, dep, st]
  change (_ : List ByteArray) = [⟨#[0xb6,0xb5,0x5f,0x25]⟩,⟨#[0x3a,0x1c,0xde,0x75]⟩,⟨#[0x6d,0x4c,0xe6,0x3c]⟩]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
  all_goals apply SteleBridge.Selector.check <;> decide +kernel

theorem spinAgrees : spinLayout.Agrees spinLayout.cfg spin := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro row h; cases h),fun h => (h rfl).elim,by intro row h; cases h⟩
  simp only [spin, List.map_cons, List.map_nil]
  change (_ : List ByteArray) = [⟨#[0xf0,0xac,0xd7,0xd5]⟩]
  refine congrArg₂ List.cons ?_ rfl
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem extract {α : Type} (r : Except String α) (h : r.toOption.isSome) :
    r = .ok (r.toOption.get h) := by
  cases r with
  | ok => rfl
  | error => cases h


def truthRuntime : Template.Ready :=
  ⟨⟨94,[]⟩,compile truthLayout truthContract,by decide +kernel⟩

def truthCode : List Sonatina.Opcode := truthRuntime.code

theorem truthCompiled : compile truthLayout truthContract = .ok truthCode :=
  truthRuntime.compiled

def checkedPowCode : List Sonatina.Opcode :=
  (compile checkedPowLayout checkedPow).toOption.get (by decide +kernel)

theorem checkedPowCompiled : compile checkedPowLayout checkedPow = .ok checkedPowCode := extract _ _

def vaultCode : List Sonatina.Opcode :=
  (compile vaultLayout vault).toOption.get (by decide +kernel)

theorem vaultCompiled : compile vaultLayout vault = .ok vaultCode := extract _ _

def spinCode : List Sonatina.Opcode :=
  (compile spinLayout spin).toOption.get (by decide +kernel)

theorem spinCompiled : compile spinLayout spin = .ok spinCode := extract _ _

end SteleBridge.Fixtures
