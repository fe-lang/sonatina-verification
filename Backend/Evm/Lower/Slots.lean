import Backend.Evm.Lower.Interface

/-!
# Immutable compiler spill slots

Slots start above the two scratch words. A save consumes the words at the
top of the stack in order. A reload visits their slots in reverse order,
so the first component of a tuple is again nearest the top.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Lower

def addr (i : Nat) := 64 + 32 * i

def Stored (w : World) (i : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => memReadWord w.memory (addr i) = x ∧ Stored w (i+1) xs

/-- Only slots in the half-open interval [i, j) can have changed. -/
def Preserves (i j : Nat) (w w' : World) : Prop :=
  ∀ a, a < addr i ∨ addr j ≤ a → w'.memory a = w.memory a

variable {i j l k n h : Nat} {w u v : World} {xs ys : List Nat}

theorem addr.mono (le : i ≤ j) : addr i ≤ addr j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _

theorem addr.succ (i : Nat) : addr (i+1) = addr i + 32 := by
  unfold addr
  rw [Nat.mul_succ, Nat.add_assoc]

theorem Preserves.refl (i j : Nat) (w : World) : Preserves i j w w := fun _ _ => rfl

theorem Preserves.trans (a : Preserves i j w u) (b : Preserves i j u v) : Preserves i j w v :=
  fun q outside => (b q outside).trans (a q outside)

theorem Preserves.widen (a : Preserves i j w u) (lo : l ≤ i) (hi : j ≤ k) :
    Preserves l k w u :=
  fun q outside => a q (outside.imp (fun e => Nat.lt_of_lt_of_le e (addr.mono lo))
    (fun e => Nat.le_trans (addr.mono hi) e))

private theorem readAgree {a : Nat} (len : Nat)
    (same : ∀ q, a ≤ q → q < a + len → u.memory q = w.memory q) :
    memReadBytes u.memory a len = memReadBytes w.memory a len := by
  induction len generalizing a with
  | zero => rfl
  | succ n ih =>
    have top := same a (Nat.le_refl _) (Nat.succ_le_succ (Nat.le_add_right a n))
    have rest := ih (a := a+1) (by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact fun q h => same q (Nat.le_of_succ_le h))
    change u.memory a :: memReadBytes u.memory (a+1) n = w.memory a :: memReadBytes w.memory (a+1) n
    rw [top,rest]

theorem Stored.keep (old : Stored w i xs) (le : i + xs.length ≤ j) (pr : Preserves j k w u) :
    Stored u i xs := by
  induction xs generalizing i with
  | nil => exact True.intro
  | cons x xs ih =>
    have head := addr.mono (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right i xs.length)) le)
    rw [addr.succ] at head
    have eq := readAgree (a := addr i) 32 (fun q _ h => pr q (.inl (Nat.lt_of_lt_of_le h head)))
    exact ⟨(congrArg (readBE 32) eq).trans old.1, ih old.2 (by rw [Nat.succ_add]; exact le)⟩

theorem Stored.scratch (old : Stored w i xs) (pr : ∀ a, 64 ≤ a → u.memory a = w.memory a) :
    Stored u i xs := by
  induction xs generalizing i with
  | nil => exact True.intro
  | cons x xs ih =>
    have eq := readAgree (a := addr i) 32 (fun q h _ => pr q (Nat.le_trans (Nat.le_add_right _ _) h))
    exact ⟨(congrArg (readBE 32) eq).trans old.1, ih old.2⟩

theorem Stored.append : Stored w i (xs ++ ys) ↔ Stored w i xs ∧ Stored w (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  | cons x xs ih =>
    have h := ih (i := i + 1)
    rw [Nat.succ_add] at h
    exact ⟨fun g => ⟨⟨g.1,(h.mp g.2).1⟩,(h.mp g.2).2⟩,
      fun g => ⟨g.1.1,h.mpr ⟨g.1.2,g.2⟩⟩⟩

theorem Stored.ranged (old : Stored w i xs) : StackRanged xs := by
  induction xs generalizing i with
  | nil => exact StackRanged.nil
  | cons x xs ih =>
    apply StackRanged.cons _ (ih old.2)
    rw [← old.1]
    exact readBE_lt 32 _

structure Save (i n h : Nat) where
  code : Closed (h+n) h
  gas : Nat
  sound : ∀ {xs s : List Nat}, xs.length = n → s.length = h → StackRanged (xs ++ s) →
    ∀ (cd : CallData) (allowed : Access → Prop) (w : World),
    ∃ w', RunsWith code cd allowed (xs ++ s) w s w' gas ∧ Stored w' i xs ∧
      Preserves i (i+n) w w' ∧ w'.storage = w.storage ∧ w'.logs = w.logs

structure LoadSlots (i n h : Nat) where
  code : Closed h (h+n)
  gas : Nat
  sound : ∀ {xs s : List Nat}, xs.length = n → s.length = h →
    ∀ (cd : CallData) (allowed : Access → Prop) (w : World), Stored w i xs →
    ∃ w', RunsWith code cd allowed s w (xs ++ s) w' gas ∧
      w'.memory = w.memory ∧ w'.storage = w.storage ∧ w'.logs = w.logs

/-- Search the immediate widths in ascending order, refusing truncation. -/
private def immediate (a : Nat) : Nat → Nat → Option {t : Fin 32 // a < 256 ^ (t.val + 1)}
  | 0, _ => none
  | n+1, t =>
    if valid : t < 32 then
      if fits : a < 256 ^ (t+1) then some ⟨⟨t, valid⟩, fits⟩
      else immediate a n (t+1)
    else none

private theorem pushAddr {s : List Nat} {t : Fin 32} (cd : CallData)
    (fits : addr i < 256 ^ (t.val+1)) (hs : s.length = h) :
    Runs (.push (h := h) t (addr i)) cd s (addr i :: s) 3 := by
  have run : Runs _ cd _ _ _ := Runs.push t (addr i) hs
  rw [immediate_exact fits] at run
  exact @run

private def slotGas (i : Nat) := 3 + (3 + memoryGas (memWords (addr i) 32))

private theorem idle (h : Nat) (s : List Nat) (cd : CallData) (allowed : Access → Prop)
    (w : World) : RunsWith (.skip (h := h)) cd allowed s w s w (some 0) := by
  intro code pc stop p
  cases p.skip
  exact ⟨0,Nat.le_refl _,.refl _⟩

private def Save.cons (prev : Save (i+1) n h)
    (t : {t : Fin 32 // addr i < 256 ^ (t.val+1)}) : Save i (n+1) h :=
  ⟨Fragment.before (.before (.push t.val (addr i)) .mstore) prev.code, slotGas i + prev.gas, by
    intro xs s hx hs ranged cd allowed w
    cases xs with
    | nil => cases hx
    | cons x xs =>
      have hx' := Nat.succ.inj hx
      let a : World := { w.expand (addr i) 32 with memory := memWriteWord w.memory (addr i) x }
      have head : Stored a i [x] := ⟨memReadWord_writeWord_of_lt _ _ ranged.head, True.intro⟩
      have pres : Preserves i (i+1) w a := by
        intro q outside
        rw [addr.succ] at outside
        exact memWriteBytes_outside _ _ _ (by rw [length_beBytes]; exact outside)
      obtain ⟨v,path,tail,pr,st,logs⟩ := prev.sound hx' hs ranged.tail cd allowed a
      have ht := pushed hx' hs
      have run : RunsWith _ _ _ _ _ _ _ _ := RunsWith.then
        (Runs.withWorld (allowed := allowed) (pushAddr (s := x :: (xs ++ s)) cd t.property (congrArg Nat.succ ht)) w)
        (RunsWith.mstore (y := x) ht w)
      refine ⟨v,RunsWith.then run path,⟨(head.keep (Nat.le_refl _) pr).1,tail⟩,?_,st,logs⟩
      rw [Nat.add_succ, ← Nat.succ_add]
      exact (pres.widen (Nat.le_refl _) (Nat.le_add_right _ _)).trans
        (pr.widen (Nat.le_succ _) (Nat.le_refl _))⟩

def save (i n h : Nat) : Option (Save i n h) :=
  match n with
  | 0 => some ⟨.skip, 0, by
      intro xs s hx _ _ cd allowed w
      cases xs with
      | nil => exact ⟨w,idle _ _ _ _ _,True.intro,Preserves.refl _ _ _,rfl,rfl⟩
      | cons => cases hx⟩
  | n+1 => do
    let t ← immediate (addr i) 32 0
    let tail ← save (i+1) n h
    return tail.cons t

private def LoadSlots.cons (prev : LoadSlots (i+1) n h)
    (t : {t : Fin 32 // addr i < 256 ^ (t.val+1)}) : LoadSlots i (n+1) h :=
  ⟨prev.code.before (.before (.push t.val (addr i)) .mload), prev.gas + slotGas i, by
    intro xs s hx hs cd allowed w stored
    cases xs with
    | nil => cases hx
    | cons x xs =>
      have hx' := Nat.succ.inj hx
      obtain ⟨v,path,mem,st,logs⟩ := prev.sound hx' hs cd allowed w stored.2
      have ht := pushed hx' hs
      have run : RunsWith _ _ _ _ _ _ _ _ := RunsWith.then
        (Runs.withWorld (allowed := allowed) (pushAddr cd t.property ht) v)
        (RunsWith.mload ht v)
      have read : memReadWord v.memory (addr i) = x := by rw [mem]; exact stored.1
      rw [read] at run
      exact ⟨_,RunsWith.then path run,mem,st,logs⟩⟩

def loadSlots (i n h : Nat) : Option (LoadSlots i n h) :=
  match n with
  | 0 => some ⟨.skip, 0, by
      intro xs s hx _ cd allowed w _
      cases xs with
      | nil => exact ⟨w,idle _ _ _ _ _,rfl,rfl,rfl⟩
      | cons => cases hx⟩
  | n+1 => do
    let t ← immediate (addr i) 32 0
    let tail ← loadSlots (i+1) n h
    return tail.cons t

end Sonatina.Typed.Lower
