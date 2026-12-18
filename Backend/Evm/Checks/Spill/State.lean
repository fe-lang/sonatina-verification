import Backend.Evm.Checks.Spill.Inputs
import Backend.Evm.Driver
import Backend.Evm.Lower.Spill
import Backend.Evm.Dialects.Abort
import Backend.Evm.Dialects.Compose
import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Dialects.WordArith

/-! # Deep reads across loop back edges and storage writes

The loop adds all eighteen captured words to an accumulator on each pass.
The storage command writes their sum to an owned cell and returns that
same word through the memory scratch region. -/

set_option autoImplicit false
namespace Sonatina.Checks.Spill.State
open Prelude Sequent Binding Typed Typed.Lower

abbrev L := Sig.sum (WordArith true) (KVStorage true true) (fun _ _ => Empty) Abort
abbrev Mem := Heap Nat Nat
abbrev Stop := Unit ⊕ Unit
abbrev Result := Relational.Out Mem Stop (ExitVal V [W])
abbrev Term (n : Nat) := Command L [W] (env n)

def ops : PureOp L V :=
  PureOp.sum (WordArith.nat (V := V) (w := true) rfl) (fun op => Empty.elim op)

def clean (e : Stop) (data : Bytes) := e = .inr () ∧ data = []

def rt : Runtime L Mem Stop :=
  WordStorage.runtime (Sig.sumEvidence
    ((KVStorage.evidence (P := WordArith true) (V := V) (k := true) (v := true)
      wrap256 wrap256).mapStop (Sum.inl : Unit → Stop))
    (Abort.evidence (V := V) (R := Mem) (.inr () : Stop))) False clean

def Bad : Stop → Type
  | .inl () => Unit
  | .inr () => Empty

def framing : Framing rt Bad :=
  WordStorage.framing (Sig.sumLocal
    (Container.Machine.Local.mapStop (Bad' := Bad) Sum.inl (fun _ _ => ())
      (KVStorage.localMachine (P := WordArith true) (V := V) (k := true) (v := true)
        wrap256 wrap256))
    (Abort.localMachine (V := V) (R := Mem) (.inr () : Stop) Bad))
    (by intro err data h; cases h.1; exact fun bad => nomatch bad)

def words : PureCompiler (L := L) ops :=
  PureCompiler.sum (E₁ := (WordArith.sig true).Eff) (E₂ := Abort)
    (P₂ := (Abort.sig Bool).Pure) (g := fun op => Empty.elim op)
    (compileWord true) (fun op => nomatch op)

def effects : EffectCompiler (rt.protect 64) :=
  EffectCompiler.sum (rt.protect 64)
    (compileKVProtected true true (Sum.inl : Unit → Stop) False clean (fun _ h => nomatch h.1))
    (compileAbort _ (by intro e data h; exact h.2))

/-- One variable per operand. The deepest one sits below seventeen others. -/
def addAll (n : Nat) : Producer L W (env n) :=
  reduceWords (.inl .zero) (.inl .add) n

/-- Sum consecutive big-endian calldata words, matching the loader's
two-byte offset field. No sequent evaluation occurs in this specification. -/
def sumWords (cd : CallData) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, off => wrap256 (wrap256 (cd.word (off % 65536)) + sumWords cd n (off + 32))

theorem evalSum (cd : CallData) (n off : Nat) :
    (addAll n).evalVal V ops ((inputs n off).read cd) = sumWords cd n off := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    change wrap256 (Nat.add (wrap256 (cd.word (off % 65536)))
      ((addAll n).evalVal V ops ((Cover.allRight (env n)).split
          ((inputs n (off + 32)).read cd)).2)) = _
    rw [Cover.splitAllRight, ih]
    rfl

def amount (ρ : Env V (env 18)) : Nat := (addAll 18).evalVal V ops ρ

abbrev Pair := Ty.tensor W W

def update (src : Producer L W (env 18)) : Command L [Pair] (env 20) :=
  .cut (.pair (.prim (.inl .pred) .var) (.left (Cover.allRight (env 19)))
      (.prim (.inl .add) (.pair .var (.left (Cover.allRight (env 18))) src)))
    (Cover.allRight (env 20)).flip .covar

def test : Consumer L (.sum .one .one) [Pair,W] (env 20) :=
  .caseSum (.drop (update (addAll 18))) (.left (.right .nil)) (.left (.both (Cover.allRight (env 18)).flip))
    (.drop (.cut .var (.left .nil) .covar))

def step : Consumer L Pair [Pair,W] (env 18) :=
  .splitBoth (.cut (.prim (.inl .iszero) .var) (.both (Cover.allRight (env 19))) test)

def loop : Term 19 :=
  .loop (.pair .var (.left .nil) (.const (.inl .zero))) (.left (Cover.allRight (env 18))) step

def accumulate (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => accumulate x n (wrap256 (acc + x))

def Done (v : Nat) (P : Mem → Type) : Result → Type
  | .inl _ => Empty
  | .inr (z,s) => PLift (z = .inl v) × P s

private theorem nonzero {m : Nat} (h : m+1 < wordMod) :
    ops (.inl .iszero) (m+1) = .inl () := by
  change (if wrap256 (m+1) = 0 then Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt h, if_neg (show m+1 ≠ 0 from fun e => nomatch e)]
  rfl

private def advance {Q : Relational.Out Mem Stop (ExitVal V [Pair,W]) → Type}
    {s : Mem} (src : Producer L W (env 18)) (m acc : Nat) (ρ : Env V (env 18))
    (h : Q (.inr (.inl (WordArith.prev m, wrap256 (Nat.add acc (src.evalVal V ops ρ))),s))) :
    Command.VerifyIn ops rt.spec true (.keep (.skip .nil)) Q (update src) ⟨m,acc,ρ⟩ s := by
  refine .cut ?_
  erw [Sep.splitFlip, Cover.splitAllRight]
  exact .covar h

def verifyLoop (s : Mem) (n : Nat) (bound : n < wordMod) (ρ : Env V (env 18)) :
    Command.Verify ops rt.spec true (Done (accumulate (amount ρ) n 0) (fun t => PLift (t = s)))
      loop ⟨n, ρ⟩ s := by
  let inv := fun (m : Nat) (a : Val V Pair) (t : Mem) => PLift
    (a.1 = m ∧ m < wordMod ∧ accumulate (amount ρ) m a.2 = accumulate (amount ρ) n 0 ∧ t = s)
  refine .loopCount inv n ⟨rfl, bound, rfl, rfl⟩ ?_
  rintro m ⟨k,acc⟩ t ⟨eq,lt,res,h⟩
  change Nat at acc
  change k = m at eq
  subst k
  refine .split (.cut ?_)
  cases m with
  | zero => exact .inr (.drop (.cut (.covar ⟨⟨congrArg Sum.inl res⟩,⟨h⟩⟩)))
  | succ m =>
    change Consumer.Verify ops rt.spec true _ test ⟨m+1,acc,ρ⟩ (ops (.inl .iszero) (m+1)) t
    rw [nonzero lt]
    refine .inl (.drop ?_)
    change Command.VerifyIn ops rt.spec true (.keep (.skip .nil)) _ (update (addAll 18)) ⟨m+1,acc,ρ⟩ t
    refine advance (addAll 18) (m+1) acc ρ ⟨m,⟨Nat.lt_succ_self m⟩,⟨?_,Nat.lt_of_succ_lt lt,res,h⟩⟩
    change WordArith.prev (m+1) = m
    unfold WordArith.prev
    rw [wrap256_of_lt lt]

/-- The continuation shares the full support with the store argument. -/
def store : Term 18 :=
  .perform (.inl .store)
    (.pair (.const (.inl .zero)) (Cover.allRight (env 18)) (addAll 18))
    (Cover.diag (env 18)) (.drop (.cut (addAll 18) (Cover.allRight (env 18)).flip .covar))

def verifyStore {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s) (ρ : Env V (env 18)) :
    Command.Verify ops rt.spec true (Done (amount ρ) (Heap.PointsTo 0 (wrap256 (amount ρ))))
      store ρ s :=
  .perform ⟨old,own⟩ (fun _ bad => PEmpty.elim bad.2)
    (fun _ _ written => .drop (.cut (.covar ⟨⟨rfl⟩,written.down⟩)))

def target {n : Nat} (d : Term n) : Typed.Driver.Target Nat (Nat × Option Nat) where
  Lowered _ := (slots : Nat) ×
    StateProgram.{0,0,0,0,0,0} (rt.protect (addr slots)) ops (inputs n) d
  lower limit := compilePlacedExcept (rt := rt) (ops := ops) words effects WordStorage.spillSafe
    limit ⟨1, by decide⟩ (inputs n) d .word
  fragment p := p.2.fragment
  gas p := (p.1, p.2.gas)
  memoryEnd cost := some (addr cost.1)

/-- The actual artifact carries the high-memory frame, starting exactly
after its reported allocation. -/
theorem certified {n : Nat} {d : Term n} (a : Typed.Driver.Artifact (target d)) :
    ∃ p : StateProgram.{0,0,0,0,0,0} (rt.protect (addr a.gas.1)) ops (inputs n) d,
      assemble p.fragment = some a.code ∧ p.gas = a.gas.2 := by
  obtain ⟨⟨slots,p⟩,_,asm,_,_,gas⟩ := a.assembled
  rw [← gas]
  exact ⟨p,asm,rfl⟩

/-- This covers intermediate instructions in the loop, the storage
operation and the return sequence, for arbitrary entry memory. -/
theorem highMemory {n : Nat} {d : Term n} (a : Typed.Driver.Artifact (target d))
    {cd w g m} (path : Machine.Reaches cd a.code ⟨0, [], w⟩ g m)
    (i : Nat) (hi : addr a.gas.1 ≤ i) : m.world.memory i = w.memory i :=
  a.memoryFrame (limit := addr a.gas.1) rfl path i hi

def answer (cd : CallData) : Nat :=
  accumulate (sumWords cd 18 32) (wrap256 (cd.word 0)) 0

/-- For arbitrary calldata the first word counts down to zero. With no
sent cells the machine may neither read nor write storage, nor emit logs. -/
theorem loopRuns (a : Typed.Driver.Artifact (target loop)) (cd : CallData) (w : World) (present : w.present cd = true) :
    ∃ g st, Machine.EndsIn cd a.code (fun _ => False) ⟨0,[],w⟩ g
      (.returned (beBytes 32 (answer cd)) st w.logs w.transient w.snapshot) ∧ ∀ i, st i = w.storage i := by
  unfold answer
  rw [← evalSum]
  obtain ⟨p,asm,_⟩ := certified a
  have proof := verifyLoop (fun _ => none) (wrap256 (cd.word 0))
    (Nat.mod_lt _ (by decide : 0 < wordMod)) ((inputs 18 32).read cd)
  obtain ⟨out,run,post⟩ := proof.total rt.ev
  cases out with
  | inl => exact Empty.elim post
  | inr z =>
    obtain ⟨⟨hz⟩,_⟩ := post
    obtain ⟨g,dst,_,ends,_,_⟩ := p.sound asm cd (w := w) proof run
      ⟨(by intro _ _ h; cases h),present⟩
    have none : ∀ a, rt.Allowed (fun _ => none) a → False := by
      intro a h
      cases a with
      | tload | tstore | selfbalance | external | query | log => exact h
      | sload => exact h.1
      | sstore => exact h rfl
    have safe := ends.mono (larger := fun _ => False) none
    rw [safe.frame.2 (fun h => h), safe.noTransient (fun _ h => h) (fun _ h => h), safe.noSnapshot (fun _ h => h), hz] at safe
    exact ⟨g,dst.storage,safe,fun i => safe.frame.1 (fun _ h => h) i (fun h => h)⟩

/-- The only successful access is a write to the owned cell. The precise
caller frame is rejoined, including slots omitted from the local heap. -/
theorem storeRuns (a : Typed.Driver.Artifact (target store)) (cd : CallData) (w : World) (present : w.present cd = true)
    {sent frame whole : Mem} {old : Nat} (own : Heap.PointsTo 0 old sent)
    (σ : PRSA.Sep sent frame whole) (ref : WordStorage.Refines whole w.storage) :
    let v := sumWords cd 18 0
    ∃ g st whole', Within a.gas.2 g ∧
      Machine.EndsIn cd a.code (WordStorage.permits False (fun q => sent q ≠ none ∧ frame q = none))
        ⟨0,[],w⟩ g (.returned (beBytes 32 v) st w.logs w.transient w.snapshot) ∧
      wrap256 (st 0) = wrap256 v ∧ (∀ q, sent q = none → st q = w.storage q) ∧
      WordStorage.Refines whole' st ∧
      Nonempty (PRSA.Sep (PMap.single 0 (wrap256 v) : Mem) frame whole') := by
  rw [← evalSum]
  obtain ⟨p,asm,gas⟩ := certified a
  have proof := verifyStore own ((inputs 18).read cd)
  obtain ⟨out,run,post⟩ := proof.total rt.ev
  cases out with
  | inl => exact Empty.elim post
  | inr z =>
    obtain ⟨⟨hz⟩,cell⟩ := post
    obtain ⟨g,dst,whole',le,ends,localRef,big,kept,logs,_,⟨sep⟩⟩ :=
      p.framed (framing.protect _) asm cd σ w ⟨ref,present⟩ proof run
    rw [logs (fun bad => bad), ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h), hz] at ends
    rw [← gas]
    exact ⟨g,dst.storage,whole',le,ends.mono (WordStorage.permitsFrame σ),
      (localRef.1 _ _ cell.cell).trans (wrap256_idempotent _),
      fun q free => kept (fun _ h => h) q (fun h => h free),big.1,
      ⟨PRSA.resp cell (PRSA.eqvRefl _) (PRSA.eqvRefl _) sep⟩⟩

/-- A save never affects either scratch word. -/
theorem slotsKeepScratch {w w' : World} {i j : Nat}
    (pr : Preserves i j w w') (a : Nat) (h : a < 64) : w'.memory a = w.memory a :=
  pr a (.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))

/-- RETURN writes its result at zero. Even a write to the second scratch
word leaves every slot in the compiler region intact. -/
theorem scratchKeepsSlots {w : World} {i : Nat} {xs : List Nat}
    (live : Stored w i xs) (off value : Nat) (fits : off + 32 ≤ 64) :
    Stored {w with memory := memWriteWord w.memory off value} i xs :=
  live.scratch (fun _ h => memWriteBytes_outside _ _ _ (.inr (by
    rw [length_beBytes]
    exact Nat.le_trans fits h)))

structure Sample where
  bytes : Nat
  peak : Nat
  slots : Nat
  cap : Option Nat
  used : Nat
  result : Nat
  owned : Nat
  retained : Nat
  deriving DecidableEq

set_option backward.match.sparseCases false in
def measure {n : Nat} (d : Term n) (args : List Nat) : Option Sample := do
  let ⟨a,_⟩ ← ((target d).prepare 14).toOption
  let st : Storage := fun i => if i = 0 then 5 else wordMod + 77
  let some (gas, .returned data dst [] _ _) := Machine.run (.ofWords 0 0 args)
      a.code (a.code.length * 3) ⟨0,[], World.entry st⟩ | none
  return ⟨a.bytes, a.peak, a.gas.1, a.gas.2, gas, readBE 32 data, dst 0, dst 1⟩

def loopMetrics := measure loop (2 :: List.range' 1 18)
def storeMetrics := measure store (List.range' 1 18)

/-- Two traversals of 1,…,18 add 171 on each trip, with slot 1 untouched. -/
theorem twoRounds :
    loopMetrics = some ⟨282,20,21,none,826,342,5,wordMod + 77⟩ := by decide +kernel

/-- The store and return agree. Even the high bits of the retained
cell survive, and the cost of memory expansion lies below the static bound. -/
theorem stored :
    storeMetrics = some ⟨316,19,18,some 24522,22716,171,171,wordMod + 77⟩ := by decide +kernel

end Sonatina.Checks.Spill.State
