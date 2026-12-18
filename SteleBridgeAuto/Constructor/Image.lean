import SonatinaExamples.Stele.Constructor
import EvmBridge.CodeCopy
import EvmBridge.Memory
import Reasoning.BytecodePatching

/-! # Constructor image and argument windows

Both parameter loading and publication read the data tail. The program
length is obtained from the very same placement that executes the copy.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Sonatina Sonatina.Typed SonatinaExamples.Stele.Constructor
open Reasoning.Theory

variable {pc stop h : Nat} {code : List Opcode} {cd : CallData} {allowed : Access → Prop}
  {src dst len : Nat} {xs : List Nat} {template args : Bytes}

private theorem mem_split (m : Memory) (off a b : Nat) :
    memReadBytes m off (a+b) = memReadBytes m off a ++ memReadBytes m (off+a) b := by
  induction a generalizing off with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add,show off + (a+1) = off+1+a by omega]
    exact congrArg (List.cons (m off)) (ih _)

private theorem slice_len (cd : CallData) (code : List Opcode) (offset len : Nat)
    (after : (encode code).length ≤ offset) :
    codeSlice cd code offset len =
      memReadBytes (fun j => nthD (cd.codeTail.drop (offset - (encode code).length)) j 0) 0 len := by
  apply List.ext_getElem
  · simp [codeSlice,memReadBytes]
  intro i h₁ h₂
  simp only [codeSlice,memReadBytes,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,
    nthD,nth?_eq_getElem?,List.getElem?_drop]
  have size := length_resolveCode cd code
  rw [List.getElem?_append_right (by omega)]
  congr 2
  omega

private theorem read_window (m : Memory) (bs : Bytes) (off n : Nat)
    (agree : ∀ i, m (off+i) = nthD bs i 0) :
    readBE n (memReadBytes m off n) = readBE n bs := by
  induction n generalizing off bs with
  | zero => rfl
  | succ n ih =>
    have tail := ih (bs.drop 1) (off+1) (by
      intro i
      rw [Nat.add_assoc,agree]
      simp only [nthD,nth?_eq_getElem?,List.getElem?_drop])
    change readBE (n+1) (m off :: memReadBytes m (off+1) n) = _
    have head : m off = nthD bs 0 0 := agree 0
    rw [readBE,tail,head]
    cases bs <;> simp [nthD, nth?, readBE]
    cases n <;> rfl

theorem loadWindow (m : Memory) {off : Nat}
    (tail : cd.codeTail = template ++ args) :
    memReadWord (memWriteBytes m 0
      (codeSlice cd code ((encode code).length + template.length + off) 32)) 0 =
      readBE 32 (args.drop off) := by
  let addr := (encode code).length + template.length + off
  have r := memReadBytes_write m 0 (codeSlice cd code addr 32)
  rw [Machine.codeSlice_length] at r
  rw [memReadWord,r,slice_len cd code addr 32 (by unfold addr; omega),tail,
      show addr - (encode code).length = template.length+off by unfold addr; omega,
      ← List.drop_drop,List.drop_left]
  exact read_window _ _ _ _ (by intro i; rw [Nat.zero_add])

theorem copyWindow (m : Memory) (tail : cd.codeTail = template ++ args) :
    memReadBytes (memWriteBytes m 64
      (codeSlice cd code (encode code).length template.length)) 64 template.length = template := by
  have r := memReadBytes_write m 64 (codeSlice cd code (encode code).length template.length)
  rw [Machine.codeSlice_length] at r
  rw [r,slice_len _ _ _ _ (Nat.le_refl _),Nat.sub_self,tail,List.drop_zero]
  apply List.ext_getElem
  · simp [memReadBytes]
  intro i h₁ h₂
  simp [memReadBytes,nthD,List.getElem?_append_left h₂,List.getElem?_eq_getElem h₂]

theorem patch (m : Memory) (p v n : Nat) (fits : p+32 ≤ n) :
    memReadBytes (memWriteWord m (64+p) v) 64 n =
      (memReadBytes m 64 n).take p ++ beBytes 32 v ++ (memReadBytes m 64 n).drop (p+32) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le fits
  rw [mem_split, mem_split _ 64 p 32, memReadBytes_writeWord]
  unfold memWriteWord
  rw [memReadBytes_disjoint _ _ _ _ _ (.inl (Nat.le_refl _)),
      memReadBytes_disjoint _ _ _ _ _ (.inr (by rw [length_beBytes,Nat.add_assoc])),
      mem_split m 64 (p+32) k,mem_split m 64 p 32]
  have hp : (memReadBytes m 64 p).length = p := by simp [memReadBytes]
  have h : (memReadBytes m 64 p ++ memReadBytes m (64+p) 32).length = p+32 := by simp [memReadBytes]
  have left (a b : Bytes) (e : a.length = p) : (a++b).take p = a := by rw [← e,List.take_left]
  have right (a b : Bytes) (e : a.length = p + 32) : (a++b).drop (p+32) = b := by rw [← e,List.drop_left]
  rw [right _ _ h]
  conv_rhs =>
    lhs; lhs
    rw [List.append_assoc,left _ _ hp]

def copied (w : World) (dst n : Nat) (bytes : Bytes) :=
  { w.expand dst n with memory := memWriteBytes w.memory dst bytes }

theorem copy_run (w : World) (loaded : Placed (copy h dst src len) code pc stop ⟨⟩)
    (height : xs.length = h) (d : dst < 256) (s : src < 65536) (l : len < 65536) :
    ∃ g, Machine.ReachesIn cd code allowed ⟨pc,xs,w⟩ g
      ⟨stop,xs,copied w dst len (codeSlice cd code src len)⟩ := by
  obtain ⟨_,p,rest⟩ := loaded.before
  obtain ⟨_,q,rest⟩ := rest.before
  obtain ⟨_,r,done⟩ := rest.before
  have a := Runs.push (cd := cd) short len height w p
  have b := Runs.push (cd := cd) short src (s := len :: xs) (congrArg Nat.succ height) w q
  have c := Runs.push (cd := cd) byte dst (s := src :: len :: xs)
    (congrArg (·+2) height) w r
  rw [show 256 ^ (short.val+1) = 65536 by decide,Nat.mod_eq_of_lt l] at a
  rw [show 256 ^ (short.val+1) = 65536 by decide,Nat.mod_eq_of_lt s] at b
  rw [show 256 ^ (byte.val+1) = 256 by decide,Nat.mod_eq_of_lt d] at c
  exact ⟨_,(((a.trans b).trans c).mono fun _ h => h.elim).trans
    (runCodeCopy (x := dst) (src := src) (len := len) height w done)⟩

end SteleBridge.Creation
