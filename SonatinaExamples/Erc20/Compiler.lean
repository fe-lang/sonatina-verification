import SonatinaExamples.Erc20.Safety
import Backend.Evm.Lower.Interface

/-! # Verified ERC-20 providers on the EVM

The mapping uses root zero. Hashing and event data share the two-word
scratch region. Each primitive preserves all bytes at and above 64.
-/
set_option autoImplicit false
namespace Sonatina.Examples.Erc20
open Prelude Sequent Binding Typed

/-- Collision freedom is required only for the two addresses in this call. -/
def Apart (cd : CallData) := sender cd ≠ recipientId cd → src cd ≠ dst cd

structure Refines (s : R) (cd : CallData) (w : World) : Prop where
  apart : Apart cd
  present : w.present cd = true
  token : s.1 = some (cd,w.logs)
  cell : ∀ k v, s.2 k = some v → w.storage k = v
  word : ∀ k v, s.2 k = some v → wrap256 v = v

structure Change (s t : R) (w w' : World) : Prop where
  owned : ∀ k, s.2 k = none → t.2 k = none
  scratch : ∀ j, 64 ≤ j → w'.memory j = w.memory j
  outside : ∀ k, s.2 k = none → w'.storage k = w.storage k

def Allowed (s : R) : Access → Prop
  | .sload k | .sstore k => s.2 k ≠ none
  | .tload _ | .tstore _ | .selfbalance | .external _ | .query => False
  | .log => True

def runtime : Lower.Runtime L R Stop where
  machine := machine
  spec := spec
  ev := evidence
  Refines := Refines
  Change := Change
  Reverts err data := err = .inr () ∧ data = []
  Allowed := Allowed
  allowedMono := by
    intro _ _ _ _ h a p
    cases a with
    | log => trivial
    | tload | tstore | selfbalance | query | external => cases p
    | sload k | sstore k => exact fun e => p (h.owned k e)
  refl := ⟨fun _ h => h,fun _ _ => rfl,fun _ _ => rfl⟩
  trans x y := ⟨fun k h => y.owned k (x.owned k h),
    fun i hi => (y.scratch i hi).trans (x.scratch i hi),
    fun k e => (y.outside k (x.owned k e)).trans (x.outside k e)⟩

private def small : Fin 32 := ⟨0,by decide⟩
private def full : Fin 32 := ⟨31,by decide⟩

private def literal (n h : Nat) : Lower.PureCode (L := L) ops (.literal n) h :=
  if hz : n = 0 then by
    subst n
    exact ⟨.push0,2,fun _ _ _ hs => Runs.push0 hs⟩
  else if hn : n < 256 then by
    refine ⟨.push small n,3,?_⟩
    intro cd x s hs
    have run : Runs (.push small n) cd s (n % 256 :: s) 3 := Runs.push (cd := cd) small n hs
    change Runs _ cd s (wrap256 n :: s) _
    rw [wrap256_of_lt (Nat.lt_trans hn (by decide : 256 < wordMod))]
    have same : n % 256 = n := by
      cases n with
      | zero => rfl
      | succ n =>
        change (if 256 ≤ n+1 then Nat.modCore (n+1) 256 else n+1) = n+1
        exact if_neg (Nat.not_le_of_lt hn)
    rw [same] at run
    intro _ _ _ w p
    exact run w p
  else ⟨.push full n,3,fun _ _ _ hs => Runs.push full n hs⟩

private def less (h : Nat) : Lower.PureCode (L := L) ops .lt h :=
  ⟨.plain .lt,3,by
    rintro cd ⟨x,y⟩ s rfl
    apply Runs.plain .lt (h := s.length) rfl
    · change (Lower.enc Bit (flag (decide (wrap256 x < wrap256 y))) ++ s).length = _
      rw [Lower.len,Lower.encLength,Nat.add_comm]
      rfl
    · change PlainOp.lt.eval cd (x :: y :: s) =
        some (Lower.enc Bit (flag (decide (wrap256 x < wrap256 y))) ++ s)
      change some ((if wrap256 x < wrap256 y then 1 else 0) :: s) = _
      by_cases c : wrap256 x < wrap256 y
      · rw [if_pos c,decide_eq_true c]; rfl
      · rw [if_neg c,decide_eq_false c]; rfl⟩

private def equal (h : Nat) : Lower.PureCode (L := L) ops .eq h :=
  ⟨.plain .eq,3,by
    rintro cd ⟨x,y⟩ s rfl
    apply Runs.plain .eq (h := s.length) rfl
    · change (Lower.enc Bit (flag (decide (wrap256 x = wrap256 y))) ++ s).length = _
      rw [Lower.len,Lower.encLength,Nat.add_comm]
      rfl
    · change some ((if wrap256 x = wrap256 y then 1 else 0) :: s) =
        some (Lower.enc Bit (flag (decide (wrap256 x = wrap256 y))) ++ s)
      by_cases c : wrap256 x = wrap256 y
      · rw [if_pos c,decide_eq_true c]; rfl
      · rw [if_neg c,decide_eq_false c]; rfl⟩

def compilePure : Lower.PureCompiler (L := L) ops
  | _,_,.literal n,h => some (literal n h)
  | _,_,.lt,h => some (less h)
  | _,_,.eq,h => some (equal h)
  | _,_,.sub,_ => some ⟨.sub,3,fun _ x _ hs => Runs.sub (x := x.1) (y := x.2) hs⟩
  | _,_,.add,_ => some ⟨.add,3,fun _ x _ hs => Runs.add (x := x.1) (y := x.2) hs⟩
  | _,_,.div,_ => some ⟨.plain .div,5,by
      rintro cd ⟨x,y⟩ s rfl
      exact Runs.plain .div (h := s.length) rfl rfl rfl⟩

private theorem absent {A B : Ty Unit} (op : Op A B)
    (never : ∀ x sent, machine (⟨op,x⟩,sent) ≠ .inl (.inr ())) :
    ∀ x sent e data, runtime.machine (⟨op,x⟩,sent) = .inl e → runtime.Reverts e data → False :=
  fun x sent _ _ a b => never x sent (a.trans (congrArg Sum.inl b.1))

private def readField {A : Ty Unit} (op : Op A W) (h : Nat)
    (field : Val V A → CallData → Nat)
    (step : ∀ x s, machine (⟨op,x⟩,s) = Provider.work (fun t => (field x t.1,t)) s)
    (code : Closed (h + Lower.width A) (h+1)) (gas : Nat)
    (run : ∀ cd x (s : List Nat), s.length = h →
      Runs code cd (Lower.enc A x ++ s) (field x cd :: s) gas) :
    Lower.EffectCode runtime op h :=
  ⟨.returning code (some gas) (by
    intro cd x s y t w _ actual ref
    change machine (⟨op,x⟩,s) = .inr (y,t) at actual
    rw [step,Provider.work,ref.token] at actual
    have eq : s = (some (cd,w.logs),s.2) := congrArg (fun o => (o,s.2)) ref.token
    cases actual
    rw [← eq]
    exact ⟨w,ref,runtime.refl,fun l e => Runs.withWorld (run cd x l e) w⟩)
    (absent op (by
      rintro x ⟨tok,p⟩
      rw [step]
      cases tok <;> exact fun e => nomatch e))⟩

private theorem splitBytes (m : Memory) (start m₁ m₂ : Nat) :
    memReadBytes m start (m₁ + m₂) =
      memReadBytes m start m₁ ++ memReadBytes m (start + m₁) m₂ := by
  induction m₁ generalizing start with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, show start + (n+1) = start + 1 + n by rw [Nat.add_assoc,Nat.add_comm n]]
    exact congrArg (List.cons (m start)) (ih (start+1))

private def put (w : World) (a x : Nat) : World :=
  { w.expand a 32 with memory := memWriteWord w.memory a x }

def hashCode (h : Nat) : Closed (h+1) (h+1) :=
  .before .push0 (.before .mstore
    (.before .push0 (.before (.push small 32) (.before .mstore
      (.before (.push small 64) (.before .push0 .keccak256))))))

private def hashed (w : World) (x : Nat) := ((put (put w 0 x) 32 0).expand 0 64)

private theorem hashRun {cd : CallData} {a : Access → Prop} {h : Nat} (w : World)
    (x : Nat) (s : List Nat) (hs : s.length = h) :
    RunsWith (hashCode h) cd a (x :: s) w (slot cd x :: s) (hashed w x) (some 75) := by
  let w₁ := put w 0 x
  let w₂ := put w₁ 32 0
  have key : memReadBytes w₂.memory 0 64 = beBytes 32 x ++ beBytes 32 0 := by
    rw [splitBytes w₂.memory 0 32 32]
    change memReadBytes (memWriteWord w₁.memory 32 0) 0 32 ++
      memReadBytes (memWriteWord w₁.memory 32 0) 32 32 = _
    rw [memReadBytes_writeWord,memWriteWord,memReadBytes_disjoint w₁.memory 32 _ 0 32 (.inl (Nat.le_refl 32))]
    exact congrArg (fun l => l ++ beBytes 32 0) (memReadBytes_writeWord w.memory 0 x)
  unfold slot
  rw [← key]
  intro _ _ _ p
  exact RunsWith.then (Runs.withWorld (Runs.push0 (s := x::s) (congrArg Nat.succ hs)) w)
    (RunsWith.then (RunsWith.mstore hs w)
      (RunsWith.then (Runs.withWorld (Runs.push0 hs) w₁)
        (RunsWith.then (Runs.withWorld (Runs.push small 32 (s := 0::s) (congrArg Nat.succ hs)) w₁)
          (RunsWith.then (RunsWith.mstore hs w₁)
            (RunsWith.then (Runs.withWorld (Runs.push small 64 hs) w₂)
              (RunsWith.then (Runs.withWorld (Runs.push0 (s := 64::s) (congrArg Nat.succ hs)) w₂)
                (RunsWith.keccak256 hs w₂))))))) p

private theorem outside (m : Memory) (x : Nat) {a j : Nat} (ha : a ≤ 32) (hj : 64 ≤ j) :
    memWriteWord m a x j = m j :=
  memWriteBytes_outside _ _ _ (.inr (by
    rw [length_beBytes]
    exact Nat.le_trans (Nat.add_le_add_right ha 32) hj))

private def hashOp (h : Nat) : Lower.EffectCode runtime .slot h :=
  ⟨.returning (hashCode h) (some 75) (by
    intro cd x s y t w _ step ref
    change Provider.work (fun t => (slot t.1 x,t)) s = .inr (y,t) at step
    unfold Provider.work at step
    rw [ref.token] at step
    cases step
    refine ⟨hashed w x,⟨ref.apart,ref.present,rfl,ref.cell,ref.word⟩,⟨fun _ e => e,?_,fun _ _ => rfl⟩,hashRun w x⟩
    intro j hj
    exact (outside (memWriteWord w.memory 0 x) 0 (Nat.le_refl 32) hj).trans
      (outside w.memory x (Nat.zero_le 32) hj))
    (absent .slot (by rintro _ ⟨_|_,p⟩ <;> exact fun h => nomatch h))⟩

def logCode (h : Nat) : Closed (h+5) h :=
  .before .push0 (.before .mstore (.before (.push small 32)
    (.before (.swap ⟨0,by decide⟩ (Nat.succ_lt_succ (Nat.succ_pos _))) (.log ⟨3,by decide⟩))))

private def logged (w : World) (x : Val V EventArgs) :=
  { (put w 0 x.1).expand 0 32 with logs := w.logs ++ [eventArg x] }

private theorem logRun {cd : CallData} {a : Access → Prop} {h : Nat} (w : World)
    (v j f t : Nat) (s : List Nat) (hs : s.length = h) (ok : a .log) :
    RunsWith (logCode h) cd a (v :: 0 :: j :: f :: t :: s) w s
      (logged w (v,(0:Nat),j,f,t)) (some 1773) := by
  let w₁ := put w 0 v
  have eq : logged w (v,(0:Nat),j,f,t) =
      { w₁.expand 0 32 with logs := w₁.logs ++ [⟨[j,f,t],memReadBytes w₁.memory 0 32⟩] } := by
    rw [show memReadBytes w₁.memory 0 32 = beBytes 32 v from memReadBytes_writeWord w.memory 0 v]
    rfl
  rw [eq]
  have h3 : (j::f::t::s).length = h+3 := congrArg (·+3) hs
  have h4 : (0::j::f::t::s).length = h+4 := congrArg Nat.succ h3
  intro _ _ _ p
  exact RunsWith.then (Runs.withWorld (Runs.push0 (s := v::_) (congrArg Nat.succ h4)) w)
    (RunsWith.then (RunsWith.mstore h4 w)
      (RunsWith.then (Runs.withWorld (Runs.push small 32 h4) w₁)
        (RunsWith.then (Runs.withWorld (Runs.swap (x := 32) (y := 0) h3) w₁)
          (RunsWith.log ⟨3,by decide⟩ (topics := [j,f,t]) rfl hs w₁ ok)))) p

private def emit (h : Nat) : Lower.EffectCode runtime .log3 h :=
  ⟨.returning (logCode h) (some 1773) (by
    rintro cd ⟨v,off,j,f,t⟩ s y u w pre step ref
    have zero : off = (0 : Nat) := pre.px.1.down
    subst off
    change Provider.work (fun token => ((),token.1,List.append token.2 [eventArg (v,(0:Nat),j,f,t)]))
      s = .inr (y,u) at step
    unfold Provider.work at step
    rw [ref.token] at step
    cases step
    refine ⟨logged w (v,(0:Nat),j,f,t),⟨ref.apart,ref.present,rfl,ref.cell,ref.word⟩,⟨fun _ e => e,?_,fun _ _ => rfl⟩,
      fun s hs => logRun w v j f t s hs trivial⟩
    exact fun _ hj => outside w.memory v (Nat.zero_le 32) hj)
    (absent .log3 (by rintro _ ⟨_|_,p⟩ <;> exact fun h => nomatch h))⟩

private def load (h : Nat) : Lower.EffectCode runtime .load h :=
  ⟨.returning .sload (some 2100) (by
    intro cd x s y u w pre step ref
    have own : s.2 (wrap256 x) = some pre.px.1 := keep pre.sep (Heap.PointsTo.cell pre.px.2)
    change machine (⟨.load,x⟩,s) = .inr (y,u) at step
    rw [loadStep own] at step
    cases step
    refine ⟨w,ref,runtime.refl,?_⟩
    intro l hs
    change RunsWith _ cd _ (x::l) w (pre.px.1::l) w _
    rw [← ref.word _ _ own, ← ref.cell _ _ own]
    exact RunsWith.sload hs w (show s.2 (wrap256 x) ≠ none from fun e => nomatch own.symm.trans e))
    (absent .load (by
      intro x s
      change Sum.map Sum.inl (fun y => (y.1,s.1,y.2))
        (Heap.loadOut (s.2 (wrap256 x)) s.2) ≠ _
      cases s.2 (wrap256 x) <;> exact fun e => nomatch e))⟩

private def store (h : Nat) : Lower.EffectCode runtime .store h :=
  ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨x,v⟩ s y u w pre step ref
    have own : s.2 (wrap256 x) = some pre.px.1 := keep pre.sep (Heap.PointsTo.cell pre.px.2)
    have ok : s.2 (wrap256 x) ≠ none := fun e => nomatch own.symm.trans e
    have free {i} : s.2 i = none → i ≠ wrap256 x := fun miss e => ok (e ▸ miss)
    change machine (⟨.store,(x,v)⟩,s) = .inr (y,u) at step
    rw [storeStep own] at step
    cases step
    refine ⟨{ w with storage := Machine.store w.storage x v },⟨ref.apart,ref.present,ref.token,?_,?_⟩,
      ⟨fun _ e => (PMap.set_other _ (free e) _).trans e,fun _ _ => rfl,
        fun _ e => Machine.store_other _ (free e) _⟩,
      fun _ hs => RunsWith.sstorePresent (x := x) (y := v) hs w ref.present ok⟩
    intro k b e
    change s.2.set (wrap256 x) (wrap256 v) k = some b at e
    change Machine.store w.storage x v k = b
    by_cases eq : k = wrap256 x
    · subst k
      rw [PMap.set_same] at e
      cases e
      exact Machine.store_same _ _ _
    · rw [PMap.set_other _ eq] at e
      rw [Machine.store_other _ eq]
      exact ref.cell k b e
    intro k b e
    change s.2.set (wrap256 x) (wrap256 v) k = some b at e
    by_cases eq : k = wrap256 x
    · subst k
      rw [PMap.set_same] at e
      cases e
      exact wrap256_idempotent v
    · rw [PMap.set_other _ eq] at e
      exact ref.word k b e)
    (absent .store (by
      rintro ⟨x,v⟩ s
      change Sum.map Sum.inl (fun y => (y.1,s.1,y.2))
        (Heap.storeOut (s.2 (wrap256 x)) (s.2.set (wrap256 x) (wrap256 v))) ≠ _
      cases s.2 (wrap256 x) <;> exact fun e => nomatch e))⟩

def compileEffect : Lower.EffectCompiler runtime
  | _,_,.caller,h => some (readField .caller h (fun _ => sender) (fun _ _ => rfl)
      (.plain .caller) 2 (by
        rintro cd x s rfl
        exact Runs.plain .caller (h := s.length) rfl rfl rfl))
  | _,_,.size,h => some (readField .size h (fun _ cd => wrap256 cd.size) (fun _ _ => rfl)
      (.plain .calldatasize) 2 (by
        rintro cd x s rfl
        exact Runs.plain .calldatasize (h := s.length) rfl rfl rfl))
  | _,_,.callvalue,h => some (readField .callvalue h (fun _ cd => wrap256 cd.callvalue) (fun _ _ => rfl)
      (.plain .callvalue) 2 (by
        rintro cd x s rfl
        exact Runs.plain .callvalue (h := s.length) rfl rfl rfl))
  | _,_,.wordAt,h => some (readField .wordAt h (fun x cd => wrap256 (cd.word x))
      (fun _ _ => rfl) .calldataload 3 (fun _ x _ hs => Runs.calldataload (x := x) hs))
  | _,_,.slot,h => some (hashOp h)
  | _,_,.load,h => some (load h)
  | _,_,.store,h => some (store h)
  | _,_,.log3,h => some (emit h)
  | _,_,.revert,_ => some ⟨.emptyRevert (fun _ _ e => e.2)⟩

end Sonatina.Examples.Erc20
