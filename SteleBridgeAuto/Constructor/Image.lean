import SonatinaExamples.Stele.Constructor
import EvmBridge.CodeCopy
import EvmBridge.Memory
import Reasoning.BytecodePatching
import Reasoning.Immutables

/-! # Constructor image and argument windows

Both parameter loading and publication read the data tail. The program
length is obtained from the very same placement that executes the copy.
-/

set_option autoImplicit false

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

/-! ## Loading a thinned constructor environment -/

namespace SteleBridge.Creation
open Sonatina Sonatina.Typed Sonatina.Typed.Lower Sonatina.Binding
open SonatinaExamples.Stele.Constructor Frontend.Stele Frontend.Stele.Constructor

variable {pc stop h n : Nat} {code : List Opcode} {cd : CallData} {allowed : Access → Prop}
  {xs : List Nat} {template args : Bytes} {w : World}

def wordAt (args : Bytes) (n : Nat) := readBE 32 (args.drop n)

theorem arg_run (shape : Placed (argument ((encode code).length + template.length) h
      (.argument n)) code pc stop ⟨⟩)
    (tail : cd.codeTail = template ++ args) (height : xs.length = h)
    (fit : (encode code).length + template.length + n < 65536) :
    ∃ g dst, Machine.ReachesIn cd code allowed ⟨pc,xs,w⟩ g
      ⟨stop,wordAt args n :: xs,dst⟩ ∧
      dst.storage = w.storage ∧ dst.transient = w.transient ∧ dst.logs = w.logs := by
  obtain ⟨_,copy,last⟩ := shape.before
  obtain ⟨_,zero,load⟩ := last.before
  obtain ⟨g,a⟩ := copy_run (cd := cd) (allowed := allowed) w copy height (by decide) fit (by decide)
  let tmp := copied w 0 32 (codeSlice cd code ((encode code).length + template.length + n) 32)
  have b := Runs.push0 (cd := cd) height tmp zero
  obtain ⟨_,_,c⟩ := RunsWith.mload (cd := cd) (allowed := allowed) (x := 0) height tmp load
  have eq : memReadWord tmp.memory 0 = wordAt args n := loadWindow _ tail (code := code)
  rw [eq] at c
  exact ⟨_,_,(a.trans (b.mono fun _ h => h.elim)).trans c,rfl,rfl,rfl⟩

def ValidInput (base : Nat) (xs : Bindings) : Prop :=
  ∀ n p, (p,Frontend.Stele.Constructor.Input.argument n) ∈ xs → base+n < 65536

theorem valid_input (d : Decl) (base : Nat) (fit : base + 32*d.params.length ≤ 49152) :
    ValidInput base d.inputs := by
  intro n p h
  rcases List.mem_append.mp h with h | h
  · have ranges (ps : List Param) (k : Nat) (h : (p,.argument n) ∈ arguments k ps) :
        n < k + 32*ps.length := by
      induction ps generalizing k with
      | nil => cases h
      | cons q ps ih =>
        rw [arguments, List.mem_cons] at h
        rw [List.length_cons]
        rcases h with eq|tail
        · cases eq; omega
        · specialize ih _ tail; omega
    have upper := ranges _ _ h
    omega
  · obtain ⟨_,_,e⟩ := List.mem_map.mp h
    cases e

theorem loader_run (inputs : Bindings) (tail : cd.codeTail = template ++ args)
    (valid : ValidInput ((encode code).length + template.length) inputs)
    {Γ : Internal.Ctx} (thin : Thin Γ (ctx inputs))
    (shape : Placed (loader ((encode code).length + template.length) inputs thin) code pc stop ⟨⟩) :
    ∃ g dst, Machine.ReachesIn cd code allowed ⟨pc,[],w⟩ g
      ⟨stop, stack (thin.select (initial (wordAt args) inputs)),dst⟩ ∧
      dst.storage = w.storage ∧ dst.transient = w.transient ∧ dst.logs = w.logs := by
  induction inputs generalizing Γ stop with
  | nil =>
    cases thin
    cases Placed.skip shape
    exact ⟨0,w,.refl _,rfl,rfl,rfl⟩
  | cons v inputs ih =>
    rcases v with ⟨p,x⟩
    have sub : ValidInput ((encode code).length + template.length) inputs := fun n q h => valid n q (.tail _ h)
    change Thin Γ (W :: ctx inputs) at thin
    cases thin with
    | skip thin => exact ih sub thin shape
    | keep thin =>
      obtain ⟨_,l,r⟩ := Placed.before shape
      obtain ⟨_,dst,run,s,t,f⟩ := ih sub thin l
      have height := stack_length (thin.select (initial (wordAt args) inputs))
      cases x with
      | zero =>
        exact ⟨_,_,run.trans ((Runs.push0 (cd := cd) height dst r).mono fun _ h => h.elim),s,t,f⟩
      | argument n =>
        obtain ⟨_,_,go,a,b,c⟩ := arg_run (allowed := allowed) (w := dst) r tail height
          (valid n p (.head _))
        exact ⟨_,_,run.trans go,a.trans s,b.trans t,c.trans f⟩

end SteleBridge.Creation

/-! ## Publishing the runtime

The return block receives the final word at each relocation. Its writes
agree with the oracle's word cascade on arbitrary-length templates.
-/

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
      dst.storage = w.storage ∧ dst.transient = w.transient ∧ dst.logs = w.logs ∧ dst.snapshot = w.snapshot := by
  induction words generalizing runtime pc w with
  | nil =>
    cases Placed.skip placed
    exact ⟨_,_,.refl _,img,rfl,rfl,rfl,rfl⟩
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
      (.returned (writeCascade runtime words).data.toList w.storage w.logs w.transient w.snapshot) := by
  obtain ⟨_,copy,next⟩ := placed.before
  obtain ⟨_,body,next⟩ := next.before
  obtain ⟨_,size,next⟩ := next.before
  obtain ⟨_,start,ret⟩ := next.before
  obtain ⟨_,load⟩ := copy_run (allowed := allowed) (cd := cd) w copy
    (xs := words.map (fun p => p.2.toNat)) (by simp) (by decide) head (by omega)
  let tmp := copied w 64 runtime.size (codeSlice cd code (encode code).length runtime.size)
  have mem : memReadBytes tmp.memory 64 runtime.size = runtime.data.toList := by
    simpa only [Array.length_toList,ByteArray.size_data] using copyWindow w.memory tail (code := code)
  obtain ⟨_,dst,run,window,a,b,c,d⟩ := stores_run words (cd := cd) (allowed := allowed)
    (w := tmp) body mem rfl limit bounds
  have len := Runs.push (cd := cd) short runtime.size (s := []) rfl dst size
  rw [show 256 ^ (short.val+1) = 65536 by decide,Nat.mod_eq_of_lt (by omega)] at len
  have off := Runs.push (cd := cd) byte 64 (s := [runtime.size]) rfl dst start
  have done := runReturnSlice (s := []) (allowed := allowed) ret rfl cd dst 64 runtime.size
  rw [window,a,b,c,d] at done
  exact ⟨_,(load.trans run).ends (((len.trans off).mono fun _ h => h.elim).ends done)⟩

end SteleBridge.Creation

/-! ## Open-block constructor simulation

The same verified sequent lowering supplies all three outcomes. The
argument load runs before every path. Only a normal fallthrough executes
the publisher. Back-edges retain the backend's confined-prefix theorem.
-/

namespace SteleBridge.Creation
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open SonatinaExamples.Stele SonatinaExamples.Stele.Constructor
open Frontend.Stele Frontend.Stele.Constructor
open Reasoning.Theory

variable {decl : Decl} {outs : List Param} {d : Constructor.Term decl outs}
  {args : Bytes} {sites : List Nat} {runtime : ByteArray}
  {w : World} {cd : CallData} {s : State}

abbrev env (d : Constructor.Term decl outs) (args : Bytes) :=
  d.thin.select (initial (wordAt args) decl.inputs)

def Simulation (img : Image d runtime.size sites)
    (cd : CallData) (w : World) (args : Bytes) (s : State) : Prop :=
  ((∀ n, d.term.evalIn (ElgotModel.fuel machine ops) d.thinΔ (env d args) s n = none) →
    ∀ k, Spends cd img.ops (permits s) ⟨0,[],w⟩ k) ∧
  (d.term.evalIn (ElgotModel.rel machine ops) d.thinΔ (env d args) s (.inl ()) →
    ∃ g, Machine.EndsIn cd img.ops (permits s) ⟨0,[],w⟩ g (.reverted [])) ∧
  ∀ {x t}, d.term.evalIn (ElgotModel.rel machine ops) d.thinΔ (env d args) s (.inr (.inl x,t)) →
    ∀ words : List (Nat × Ethereum.UInt256), sites = words.map Prod.fst →
    enc (Internal.frame (outs.map Internal.Var.ofImm)) x = words.map (fun p => p.2.toNat) →
    t.aux.present = cd.present ∧ t.aux.token = s.aux.token ∧ ∃ g logs, Machine.EndsIn cd img.ops (permits s) ⟨0,[],w⟩ g
      (.returned (writeCascade runtime words).data.toList t.store logs t.aux.transient)

theorem simulation (img : Image d runtime.size sites)
    (tail : cd.codeTail = runtime.data.toList ++ args) (ref : refines decl.declarations.procedures s cd w)
    (idle : w.Idle) (enabled : s.aux.enabled = true)
    (verify : Command.VerifyIn ops spec false d.thinΔ (fun _ => Unit) d.term (env d args) s) :
    Simulation (runtime := runtime) img cd w args s := by
  have sim := @img.lowered.main.sound [] rfl (env d args) s (fun _ => Unit) false verify
  rw [nilR] at sim
  obtain ⟨pc,load,placed⟩ := Placed.before (assemble_placed img.placement)
  rw [← img.size] at load
  have len : runtime.data.toList.length = runtime.size := Array.length_toList
  have valid := valid_input decl ((encode img.ops).length + runtime.data.toList.length)
    (by rw [img.size,len]; exact img.fits)
  obtain ⟨_,dst,start,st,tr,_⟩ := loader_run (allowed := permits s) (w := w)
    decl.inputs tail valid d.thin (by rw [len]; exact load)
  have fresh := start.idle idle
  have agree : (provider false decl.declarations.procedures).Refines s cd dst := by
    show refines decl.declarations.procedures s cd dst
    unfold refines at *
    rw [fresh.present,fresh.balance,← idle.present cd,← idle.balance cd]
    exact ⟨ref.1,ref.2.1.trans st.symm,ref.2.2.1,ref.2.2.2.1,
      (fun h => ⟨(ref.2.2.2.2.1 h).1,(ref.2.2.2.2.1 h).2.1.trans tr.symm,(ref.2.2.2.2.1 h).2.2⟩),
      ref.2.2.2.2.2⟩
  obtain ⟨_,a,body,targets,supply,endAt⟩ := Block.attached placed
  obtain ⟨b,_,p,hits,adj,_,jump⟩ := img.object.links (a := a) body targets endAt
  refine ⟨?_, ?_, ?_⟩
  · intro timeout k
    exact Spends.before start (sim.progress (timeout _) agree True.intro True.intro (a := pushTarget b a) p hits supply adj)
  · intro path
    obtain ⟨_,_,_,_,_,done⟩ := sim.run (data := []) path agree rfl
      True.intro True.intro (a := pushTarget b a) p hits supply adj
    exact ⟨_,start.ends done⟩
  · intro x t path words loc data
    obtain ⟨mid,ch,_,_,_,go⟩ := sim.run (data := []) path agree True.intro
      True.intro True.intro (a := pushTarget b a) p hits supply adj
    change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc (Internal.frame (outs.map Internal.Var.ofImm)) x ++ [], mid⟩ at go
    rw [data,List.append_nil] at go
    obtain ⟨_,handler,_,_,enter,_⟩ := jump
    obtain ⟨_,toHandler⟩ := enter (s := words.map (fun q => q.2.toNat))
      (by rw [height,← img.object.size,loc]; simp) cd mid (permits s)
    have handler := placedPublisher (a := a) handler
    have bounds : ∀ p ∈ words, p.1 + 32 ≤ runtime.size := by
      intro q member
      have safe := img.bounded
      rw [loc] at safe
      exact of_decide_eq_true (List.all_eq_true.mp safe _ (List.mem_map.mpr ⟨q,member,rfl⟩))
    have short : (encode img.ops).length < 65536 := by
      have fit := img.fits
      rw [img.size]
      omega
    subst sites
    rw [← img.size] at handler
    obtain ⟨_,finish⟩ := publish_run (allowed := permits s) words mid handler tail short img.limit bounds
    have aux := ch.2.2.2.2.2.2.1.symm.trans enabled
    rw [← ch.1.2.1,← (ch.1.2.2.2.2.1 aux).2.1, finish.idleSnapshot (go.idle fresh)] at finish
    exact ⟨ch.1.2.2.2.1.trans ((go.idle fresh).present cd),ch.2.2.2.2.2.2.2.1.symm,_,mid.logs,((start.trans go).trans toHandler).ends finish⟩

end SteleBridge.Creation
