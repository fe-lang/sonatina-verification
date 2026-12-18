import Reasoning.Immutables
import EvmBridge.Memory
import EvmBridge.Code

/-! # Relocatable runtime instructions

A relocation names the immediate, never the opcode. The scan records the
address of its first byte. Patching the image agrees with substituting all
the names simultaneously, even for repeated uses of one immutable.
-/
set_option autoImplicit false
namespace SteleBridge.Template
open Sonatina EvmBridge Ethereum Reasoning.Theory Reasoning.Immutables

def sites (pc : Nat) (ops : List Opcode) : List (Nat × Nat × String) :=
  (Sonatina.relocations ops pc).map fun (p,n) => (p,32,n)

def image (ops : List Opcode) := EvmBridge.codeBytes ops
def relocations (ops : List Opcode) : Layout := ⟨sites 0 ops⟩

/-- The constructor needs only the byte count and relocation sites. Carrying
these separately lets kernel-checked deployments reuse a runtime certificate
without normalizing the runtime compiler again. -/
structure Summary where
  size : Nat
  patches : List (Nat × Nat × String)

def summary (ops : List Opcode) : Summary := ⟨(image ops).size,sites 0 ops⟩

def Summary.check (s : Summary) (r : Except String (List Opcode)) : Option (List Opcode) :=
  match r with
  | .error _ => none
  | .ok ops =>
    if (image ops).size == s.size && sites 0 ops == s.patches then some ops else none

theorem Summary.checked {s : Summary} {r : Except String (List Opcode)}
    (h : (s.check r).isSome) :
    r = .ok ((s.check r).get h) ∧ summary ((s.check r).get h) = s := by
  generalize eq : s.check r = o at *
  cases o with
  | none => cases h
  | some ops =>
    rcases s with ⟨size,patches⟩
    cases r with
    | error => contradiction
    | ok code =>
      simp only [check] at eq
      split at eq
      next good =>
        cases eq
        obtain ⟨sizeEq,sitesEq⟩ := Bool.and_eq_true _ _ |>.mp good
        exact ⟨rfl,congrArg₂ Summary.mk (eq_of_beq sizeEq) (eq_of_beq sitesEq)⟩
      · contradiction

/-- Kernel-checked metadata for a separately prepared runtime. -/
structure Ready where
  info : Summary
  result : Except String (List Opcode)
  accepted : (info.check result).isSome

def Ready.code (r : Ready) : List Opcode := (r.info.check r.result).get r.accepted

theorem Ready.compiled (r : Ready) : r.result = .ok r.code :=
  (Summary.checked r.accepted).1

theorem Ready.link (r : Ready) : summary r.code = r.info :=
  (Summary.checked r.accepted).2

private theorem cons (o : Opcode) (ops : List Opcode) :
    image (o :: ops) = (⟨o.bytes.toArray⟩ : ByteArray) ++ image ops := by
  apply ByteArray.ext
  simp [image,EvmBridge.codeBytes,encode_cons]

private theorem write (pre post : ByteArray) (v : UInt256) :
    Reasoning.Theory.writeWord (pre ++ UInt256.toByteArray ⟨⟨0,by decide⟩⟩ ++ post) pre.size v =
      pre ++ v.toByteArray ++ post := by
  rw [Reasoning.Theory.writeWord,write32_eq _ _ _ (by rw [toByteArray_size])
    (by simp only [ByteArray.size_append]; omega),toByteArray_extract_all]
  congr 1
  · rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append]; omega),
        extract_append_left _ _ _ _ (by omega)]
    simp
  · exact extract_append_right' _ _ _ _ (by rw [ByteArray.size_append,toByteArray_size])
      (by rw [ByteArray.size_append])

private theorem push (x : UInt256) (tail : List Opcode) :
    EvmBridge.codeBytes (.push ⟨31,by decide⟩ x.toNat :: tail) =
      (⟨#[0x7f]⟩ : ByteArray) ++ x.toByteArray ++ EvmBridge.codeBytes tail := by
  rw [word_bytes]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [EvmBridge.codeBytes,encode_cons,ByteArray.data_append,Array.toList_append,List.toList_toArray]
  rfl

private theorem relocate (values : String → UInt256) (cd : CallData) (ops : List Opcode) (pre : ByteArray) :
    writeCascade (pre ++ image ops) ((sites pre.size ops).map fun s => (s.1,values s.2.2)) =
      pre ++ image (resolveCode {cd with imm := fun k => (values k).toNat} ops) := by
  let env := {cd with imm := fun k => (values k).toNat}
  induction ops generalizing pre with
  | nil => rfl
  | cons op tail ih =>
    change _ = pre ++ image (op.resolve env :: resolveCode env tail)
    by_cases h : ∃ name, op = .pushSymbol name
    · obtain ⟨key,rfl⟩ := h
      have sym : (Opcode.pushSymbol key).resolve env =
          Opcode.push ⟨31, by decide⟩ (values key).toNat := by
        exact congrArg (Opcode.push _) (wrap256_of_lt (values key).val.isLt)
      have zero : image (.pushSymbol key :: tail) =
          (⟨#[0x7f]⟩ : ByteArray) ++ UInt256.toByteArray ⟨⟨0,by decide⟩⟩ ++ image tail := by
        rw [cons,word_bytes]
        rfl
      have step : sites pre.size (.pushSymbol key :: tail) =
          (pre.size+1,32,key) :: sites (pre.size+33) tail := rfl
      rw [zero,step,List.map_cons,writeCascade,sym]
      unfold image
      rw [push]
      simp only [← ByteArray.append_assoc]
      let p := pre ++ (⟨#[0x7f]⟩ : ByteArray)
      have sz : pre.size + 1 = p.size := by unfold p; rw [ByteArray.size_append]; rfl
      rw [sz, write]
      specialize ih (p ++ (values key).toByteArray)
      rw [ByteArray.size_append,toByteArray_size,← sz,Nat.add_assoc] at ih
      exact ih
    · have ordinary : op.resolve env = op := by
        cases op with
        | pushSymbol name => exact (h ⟨name,rfl⟩).elim
        | _ => rfl
      have step : sites pre.size (op :: tail) = sites (pre.size + op.size) tail := by
        cases op with
        | pushSymbol name => exact (h ⟨name,rfl⟩).elim
        | _ => rfl
      rw [ordinary,step,cons,cons,← ByteArray.append_assoc,← ByteArray.append_assoc]
      specialize ih (pre ++ ⟨op.bytes.toArray⟩)
      rw [ByteArray.size_append,show (⟨op.bytes.toArray⟩ : ByteArray).size = op.size from
        List.size_toArray.trans op.length_bytes] at ih
      exact ih

theorem resolveCode_eq {cd cd' : CallData} (code : List Opcode) (eq : cd.imm = cd'.imm) :
    resolveCode cd code = resolveCode cd' code := by
  have same : Opcode.resolve cd = Opcode.resolve cd' := by
    funext o
    cases o with
    | pushSymbol name => rw [Opcode.resolve,Opcode.resolve,eq]
    | _ => rfl
  rw [resolveCode,resolveCode,same]

theorem deployed (ops : List Opcode) (imms : Stele.Store) (cd : CallData) :
    (relocations ops).deployed (image ops) imms =
      EvmBridge.codeBytes (resolveCode {cd with imm := fun n => (wordsOf imms n).toNat} ops) := by
  simpa only [ByteArray.empty_append] using relocate (wordsOf imms) cd ops ByteArray.empty

/-- Relocating a word cannot create a Cancun destination inside the immediate. -/
theorem patch_destinations (ops : List Opcode) (imms : Stele.Store) (a : Nat)
    (ha : a < wordMod) (small : (encode ops).length < wordMod) :
    UInt256.ofNat a ∈ Ethereum.EVM.D_J ((relocations ops).deployed (image ops) imms) 0 ↔
      UInt256.ofNat a ∈ Ethereum.EVM.D_J (image ops) 0 := by
  let cd := CallData.ofWords 0 0 []
  have len (d) : (encode (resolveCode d ops)).length < wordMod := by
    rw [length_resolveCode]; exact small
  rw [deployed _ _ cd]
  unfold image
  rw [jump_mem_iff_scan (len _) ha,jump_mem_iff_scan small ha,
    ← jumpTarget_iff_scan,← jumpTarget_iff_scan,jumpTarget_resolveCode]

end SteleBridge.Template
