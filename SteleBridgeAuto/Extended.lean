import SteleBridge.Keccak
import SteleBridgeAuto.Constructor.Build

/-! # Two storage namespaces at key zero

Construction counts the iterations in persistent storage and selects
an immutable within the loop. The setter updates transient storage,
mixes the two cells into the persistent one and applies the immutable
to the transient word. Empty messages select receive.
-/

set_option autoImplicit false

namespace SteleBridge.Extended
open Stele

def cell : StorageRef := { base := "cell" }

def total : StorageRef := { base := "total" }

def initializer : ConstructorDecl :=
  { params := [⟨"rounds",Pow.uint256⟩]
    body := [
      .while (.binary .gt (.var "rounds") (.intLit 0)) [
        .ite (.binary .eq (.var "rounds") (.intLit 1))
          [.setImmutable "mask" (.intLit 3)]
          [.setImmutable "mask" (.intLit 4)],
        .assign .storage total (.inRange Reuse.uint256Int
          (.binary .add (.storage total) (.intLit 1))),
        .assign .localVar {base := "rounds"} (.inRange Reuse.uint256Int
          (.binary .sub (.var "rounds") (.intLit 1))) ]] }

def test : TransitionDecl :=
  { name := "test"
    params := [{ name := "n", ty := Pow.uint256 }]
    returnType := []
    body := [
      .assign .transient cell (.binary .mod
        (.binary .exp
          (.binary (.shl Reuse.uint256Int)
            (.binary (.bitXor Reuse.uint256Int) (.var "n") (.env .chainid))
            (.intLit 1))
          (.intLit 2)) (.intLit (Int.ofNat Sonatina.wordMod))),
      .assign .storage total (.binary (.bitXor Reuse.uint256Int)
        (.storage total) (.transient cell)),
      .assign .transient cell (.binary (.bitXor Reuse.uint256Int)
        (.transient cell) (.immutable "mask")),
      .emit "Changed" [.env .selfbalance,.storage total,.transient cell],
      .return [] ] }

def peek : TransitionDecl :=
  { name := "peek", params := [], returnType := [Pow.uint256], body := [.return [.transient cell]] }

def contract : ContractDecl :=
  { name := "TransientProbe"
    storage := [⟨"total",.elem (.int Reuse.uint256Int)⟩]
    immutables := [⟨"mask",.int Reuse.uint256Int⟩]
    transient := [⟨"cell",.elem (.int Reuse.uint256Int)⟩]
    ctor := initializer
    transitions := [test,peek]
    receive := some ⟨"receive",[],[],[.return []]⟩
    fallback := some ⟨"fallback",[],[],[.require (.boolLit false)]⟩ }

def atZero (name : String) : StorageLayout := fun ref =>
  if ref.base == name && ref.steps.isEmpty then
    some (.leaf { slot := ⟨⟨0,by decide⟩⟩, offset := ⟨0,by decide⟩, size := ⟨32,by decide⟩,
                  hbound := by decide, type := .int Reuse.uint256Int })
  else none

def layout : Layout :=
  ⟨atZero "total",[0x29e99f07,0x59e02dd7],atZero "cell",[]⟩

noncomputable def config : Config :=
  { storageBackend := solidityStorageBackend layout.storage
    transientBackend := solidityTransientStorageBackend layout.transient
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

theorem test_selector :
    (Ethereum.KEC (String.toByteArray (transitionSigStr test))).extract 0 4
      = ⟨#[0x29,0xe9,0x9f,0x07]⟩ := by
  have sig : transitionSigStr test = "test(uint256)" := by
    simp [transitionSigStr, ABI.printSignature, transitionSignature, test, Pow.uint256,
      ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr,
      show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [sig]
  apply SteleBridge.Selector.check <;> decide +kernel

theorem peek_selector :
    (Ethereum.KEC (String.toByteArray (transitionSigStr peek))).extract 0 4
      = ⟨#[0x59,0xe0,0x2d,0xd7]⟩ := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem scalar (d : StorageDecl) (n : String) (t : d.ty = .elem (.int Reuse.uint256Int)) :
    Cells.Covers (atZero n) [d] := by
  intro row mem ks ne len
  change row ∈ [(d,0)] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ks.length = Cells.depth d.ty at len
  rw [t] at len
  exact (ne (List.length_eq_zero_iff.mp len)).elim

theorem agrees : layout.Agrees config contract := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,scalar _ _ rfl,fun _ => rfl,scalar _ _ rfl⟩
  change [(Ethereum.KEC (String.toByteArray (transitionSigStr test))).extract 0 4,
    (Ethereum.KEC (String.toByteArray (transitionSigStr peek))).extract 0 4] = _
  rw [test_selector,peek_selector]
  rfl

def image : Creation.Output :=
  (Creation.build layout contract).toOption.get (by decide +kernel)

private theorem extract (out : Except String Creation.Output) (ok : out.toOption.isSome) :
    out.map Creation.Output.initcode = .ok (out.toOption.get ok).initcode := by
  cases out with
  | error => cases ok
  | ok => rfl

theorem compiled : compileContract layout contract = .ok image.initcode :=
  extract (Creation.build layout contract) (by decide +kernel)

end SteleBridge.Extended
