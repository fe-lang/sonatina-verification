import SteleBridgeAuto.Constructor.Image
import Reasoning.Immutables

/-! # Publishing the runtime

The return block receives the final word at each relocation. Its writes
agree with the oracle's word cascade on arbitrary-length templates.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Sonatina Sonatina.Typed SonatinaExamples.Stele.Constructor
open Reasoning.Theory Ethereum EvmBridge

variable {pc stop : Nat} {code : List Sonatina.Opcode} {cd : CallData} {allowed : Access → Prop}
  {sites : List Nat} {runtime : ByteArray} {args : Bytes}

private theorem store_window {m : Memory} {n : Nat} {p : Nat} (v : UInt256)
    (img : memReadBytes m 64 n = runtime.data.toList)
    (fit : p + 32 ≤ runtime.size) (sz : runtime.size = n) :
    memReadBytes (memWriteWord m (64+p) v.toNat) 64 n =
      (writeWord runtime p v).data.toList := by
  rw [patch _ _ _ _ (by omega),img,Reasoning.Theory.writeWord,write32_eq _ _ p (by rw [toByteArray_size]) (by omega),
      toByteArray_extract_all, word_bytes]
  simp only [ByteArray.data_append,Array.toList_append,ByteArray.data_extract,
    Array.toList_extract,List.extract_eq_take_drop,Nat.sub_zero,List.drop_zero]
  have h : (runtime.data.toList.drop (p+32)).length = runtime.size - (p+32) := by
    simp only [List.length_drop,Array.length_toList,ByteArray.size_data]
  exact congrArg _ (show List.take (runtime.size - (p+32)) (runtime.data.toList.drop (p+32)) = _ from by rw [← h,List.take_length]).symm

theorem stores_run (words : List (Nat × UInt256)) {w : World} {n : Nat}
    (placed : Placed (stores (words.map Prod.fst)) code pc stop ⟨⟩)
    (img : memReadBytes w.memory 64 n = runtime.data.toList)
    (sz : runtime.size = n) (limit : n ≤ 24576) (bounds : ∀ p ∈ words, p.1 + 32 ≤ n) :
    ∃ g dst, Machine.ReachesIn cd code allowed
      ⟨pc,words.map (fun p => p.2.toNat),w⟩ g ⟨stop,[],dst⟩ ∧
      memReadBytes dst.memory 64 n = (writeCascade runtime words).data.toList ∧
      dst.storage = w.storage ∧ dst.transient = w.transient ∧ dst.logs = w.logs := by
  induction words generalizing runtime pc w with
  | nil =>
    cases Placed.skip placed
    exact ⟨_,_,.refl _,img,rfl,rfl,rfl⟩
  | cons entry words ih =>
    rcases entry with ⟨addr,v⟩
    have fit : addr + 32 ≤ runtime.size := sz.symm ▸ bounds _ (.head _)
    obtain ⟨_,addrOp,next⟩ := Placed.before placed
    obtain ⟨_,put,rest⟩ := Placed.before next
    let s := words.map (fun e => e.2.toNat)
    have height : s.length = (words.map Prod.fst).length := by simp [s]
    have addrRun := Runs.push (cd := cd) short (64+addr) (s := v.toNat :: s)
      (congrArg Nat.succ height) w addrOp
    rw [show 256 ^ (short.val+1) = 65536 by decide,Nat.mod_eq_of_lt (by omega)] at addrRun
    obtain ⟨_,_,putRun⟩ := RunsWith.mstore (cd := cd) (allowed := allowed)
      (x := 64+addr) (y := v.toNat) height w put
    let dst := { w.expand (64+addr) 32 with memory := memWriteWord w.memory (64+addr) v.toNat }
    have sz' : (writeWord runtime addr v).size = n := by
      rw [writeWord_size _ _ _ (by rw [Nat.sub_eq_zero_of_le (by omega)]; exact USize.size_pos),
          max_eq_left fit,sz]
    obtain ⟨_,_,go,eq,a,b,c⟩ := ih (w := dst) rest (store_window v img fit sz) sz'
      (fun p h => bounds _ (.tail _ h))
    exact ⟨_,_,((addrRun.mono fun _ h => h.elim).trans putRun).trans go,eq,a,b,c⟩

theorem publish_run (words : List (Nat × UInt256)) (w : World)
    (placed : Placed (publish (encode code).length runtime.size (words.map Prod.fst)) code pc stop ⟨⟩)
    (tail : cd.codeTail = runtime.data.toList ++ args)
    (head : (encode code).length < 65536) (limit : runtime.size ≤ 24576)
    (bounds : ∀ p ∈ words, p.1 + 32 ≤ runtime.size) :
    ∃ g, Machine.EndsIn cd code allowed
      ⟨pc,words.map (fun p => p.2.toNat),w⟩ g
      (.returned (writeCascade runtime words).data.toList w.storage w.logs w.transient) := by
  obtain ⟨_,copy,next⟩ := placed.before
  obtain ⟨_,body,next⟩ := next.before
  obtain ⟨_,size,next⟩ := next.before
  obtain ⟨_,start,ret⟩ := next.before
  obtain ⟨_,load⟩ := copy_run (allowed := allowed) (cd := cd) w copy
    (xs := words.map (fun p => p.2.toNat)) (by simp) (by decide) head (by omega)
  let tmp := copied w 64 runtime.size (codeSlice cd code (encode code).length runtime.size)
  have mem : memReadBytes tmp.memory 64 runtime.size = runtime.data.toList := by
    simpa only [Array.length_toList,ByteArray.size_data] using copyWindow w.memory tail (code := code)
  obtain ⟨_,dst,run,window,a,b,c⟩ := stores_run words (cd := cd) (allowed := allowed)
    (w := tmp) body mem rfl limit bounds
  have len := Runs.push (cd := cd) short runtime.size (s := []) rfl dst size
  rw [show 256 ^ (short.val+1) = 65536 by decide,Nat.mod_eq_of_lt (by omega)] at len
  have off := Runs.push (cd := cd) byte 64 (s := [runtime.size]) rfl dst start
  have done := runReturnSlice (s := []) (allowed := allowed) ret rfl cd dst 64 runtime.size
  rw [window,a,b,c] at done
  exact ⟨_,(load.trans run).ends (((len.trans off).mono fun _ h => h.elim).ends done)⟩

end SteleBridge.Creation
