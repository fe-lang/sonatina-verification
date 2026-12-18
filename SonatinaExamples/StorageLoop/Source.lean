import Sonatina.Sequent.Verify
import Sonatina.Sequent.Context
import Sonatina.Dialects.KVStorage
import Sonatina.Dialects.WordArith
import Sonatina.Dialects.Abort
import Sonatina.Dialects.Compose
import Backend.Evm.EvmMachine

/-! # A storage countdown with a post-loop rollback guard

Each iteration stores the decremented counter in slot zero. The join
receives the original guard and either returns zero or rolls back. -/

set_option autoImplicit false
namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Binding

abbrev T : Ty Unit := .base ()
abbrev Bit : Ty Unit := .sum .one .one
abbrev State : Ty Unit := .tensor T Bit

abbrev L := Sig.sum (WordArith ()) (KVStorage () ()) (fun _ _ => Empty) Abort
abbrev V : Unit → Type := fun _ => Nat
abbrev Flag := Val V Bit

def ops : PureOp L V :=
  PureOp.sum
    (WordArith.nat (V := V) (w := ()) rfl) (fun op => Empty.elim op)

abbrev Mem := Heap Nat Nat
abbrev Stop := Unit ⊕ Unit

def Bad : Stop → Type
  | .inl () => Unit
  | .inr () => Empty

open Container

/-- A missing cell faults. A clean rollback uses the other stop. -/
def machine : Container.Machine (Eff L.Base L.Eff V) Mem Stop :=
  Sig.sumMachine ((KVStorage.machine wrap256 wrap256).mapStop Sum.inl)
    (Abort.machine (.inr ()))

def spec : DepPoly.{_,_,0,0} ((Eff L.Base L.Eff V).runtime Mem Stop) :=
  Sig.sumSpec ((KVStorage.spec wrap256 wrap256).mapStop Sum.inl)
    (Abort.spec (.inr ()))

def evidence : Evidence spec machine :=
  Sig.sumEvidence
    ((KVStorage.evidence (V := V) (k := ()) (v := ())
      wrap256 wrap256).mapStop Sum.inl)
    (Abort.evidence (V := V) (R := Mem) (.inr () : Stop))

def localMachine : machine.Local Bad :=
  Sig.sumLocal
    (Container.Machine.Local.mapStop (Bad' := Bad) Sum.inl (fun _ _ => ())
      (KVStorage.localMachine (V := V) (k := ()) (v := ()) wrap256 wrap256))
    (Abort.localMachine (V := V) (R := Mem) (.inr () : Stop) Bad)

abbrev relation := ElgotModel.rel machine ops
abbrev Result := Relational.Out Mem Stop (ExitVal V [T])

abbrev abortIn : Thin [] [T] := .skip .nil

def abort : Command L [] [] := .perform (.inr .revert) .unit .nil .absurd

def writeAbort (k : WordArith () .one T) : Command L [] [] :=
  .perform (.inl .store) (.pair (.const (.inl k)) .nil (.const (.inl .one))) .nil (.drop abort)

def advance : Consumer L T [Bit] [State] :=
  .muTilde
    (.perform (.inl .store) (.pair (.const (.inl .zero)) (.right .nil) .var)
      (.both (.right .nil)) (.drop
        (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) .covar)))

def step : Command L [T,Bit] [State] :=
  .cut (.prim (.inl .pred) .var) (.left (.right .nil)) advance

def test : Consumer L Bit [T,Bit] [State,Bit] :=
  .caseSum (.drop step) (.left (.both .nil)) (.left (.right .nil))
    (.drop (.cut .var (.left .nil) .covar))

def body : Consumer L State [] [State,Bit] :=
  .splitBoth (.cut (.prim (.inl .iszero) .var) (.both (.right .nil)) test)

def initial : Producer L State [T,Bit] := .pair .var (.left (.right .nil)) .var

def countdown : Command L [T,Bit] [Bit] := .cut initial (.left (.left .nil)) (.loop body)

def finish : Consumer L Bit [] [T] :=
  .caseSum (.drop (.cut (.const (.inl .zero)) .nil .covar)) .nil (.left .nil) (.drop abort)

def finishCtx : Context L (.cmd [Bit]) [T,Bit] (.cmd [T]) [T,Bit] :=
  .push .hole (.joinLeft (.left (.left .nil)) (.right .nil) finish)

def count : Command L [T,Bit] [T] := finishCtx.plug countdown

theorem storeStep {s : Mem} (k v : Nat) (own : s (wrap256 k) ≠ none) :
    machine (⟨.inl .store,(k,v)⟩,s) = .inr ((),s.set (wrap256 k) (wrap256 v)) := by
  have step := KVStorage.storeStep (V := V) (k := ()) (v := ())
    wrap256 wrap256 k v s
  refine (congrArg (Sum.map (Sum.inl : Unit → Stop) id) step).trans ?_
  cases h : s (wrap256 k) with
  | none => exact (own h).elim
  | some _ => rfl

open Relational

def safe : ∀ req pre e, spec.Post req pre (.inl e) → Bad e → Empty := by
  rintro ⟨⟨op,x⟩,s⟩ pre e post bad
  cases op with
  | inl h =>
    cases h with
    | load => exact PEmpty.elim post.2
    | store => exact PEmpty.elim post.2
  | inr h =>
    cases h
    cases Sum.inl.inj post.down.down
    exact bad

def noFrameWrite {tot : Bool} {Q : Result → Type} {s : Mem} (free : s 1 = none) :
    Command.VerifyIn ops spec tot abortIn Q (writeAbort .one) ⟨⟩ s → Empty
  | .perform ⟨_,h⟩ _ _ => nomatch h.cell.symm.trans free

def finalWord (old : Nat) : Nat → Nat
  | 0 => old
  | _ + 1 => 0

structure Progress (old initial left : Nat) (s : Mem) where
  remaining : left < wordMod
  writes : Nat
  total : left + writes = initial
  last : Nat
  owns : Heap.PointsTo 0 last s
  final : left = 0 → last = finalWord old initial

def Receipt (old n : Nat) (b : Flag) : Result → Type
  | .inl (.inr ()) => {ticks : Nat // 0 + ticks = n ∧ b = .inr ()}
  | .inl (.inl ()) => Empty
  | .inr (z, t) => Progress old n 0 t × PLift (b = .inl () ∧ z = .inl (0 : Nat))

private theorem notZero {n : Nat} (h : n+1 < wordMod) :
    ops (.inl .iszero) (n+1) = .inl () := by
  change (if wrap256 (n+1) = 0 then Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt h, if_neg (show n+1 ≠ 0 from fun e => nomatch e)]
  rfl

private theorem decrement {n : Nat} (h : n+1 < wordMod) :
    WordArith.prev (n+1) = n := by
  unfold WordArith.prev
  rw [wrap256_of_lt h]

/-- The same invariant accounts for the writes on both sides of the final guard.
The count is a witness about the source, independent of target gas. -/
def verify {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s)
    (n : Nat) (bound : n < wordMod) (b : Flag) :
    Command.Verify ops spec true (Receipt old n b) count ⟨n,b,⟨⟩⟩ s := by
  let mid := fun (flag : Flag) t => Progress old n 0 t × PLift (flag = b)
  let inv := fun (m : Nat) (a : Val V State) t =>
    PLift (a.1 = m) × Progress old n m t × PLift (a.2 = b)
  refine .join mid (.cut (.loopCount inv n
    ⟨⟨rfl⟩,⟨bound,0,rfl,old,own,fun e => congrArg (finalWord old) e.symm⟩,⟨rfl⟩⟩ ?_)) ?_
  · rintro m ⟨left,flag⟩ t ⟨⟨eq⟩,h,e⟩
    change left = m at eq
    subst m
    refine .splitBoth (.cut ?_)
    cases left with
    | zero => exact .inr (.drop (.cut (.covar ⟨h,e⟩)))
    | succ x =>
      change Consumer.VerifyIn ops spec true (.keep (.keep (.skip .nil))) _ test ⟨_,flag,⟨⟩⟩ (ops (.inl .iszero) (x+1)) t
      rw [notZero h.remaining]
      refine .inl (.drop (.cut ?_))
      change Consumer.VerifyIn ops spec true (.keep (.skip (.skip .nil))) _ advance ⟨flag,⟨⟩⟩ (WordArith.prev (x+1)) t
      rw [decrement h.remaining]
      refine .muTilde (.perform ⟨h.last,h.owns⟩ (fun _ bad => PEmpty.elim bad.2) ?_)
      intro _ t' updated
      have lt := Nat.lt_of_succ_lt h.remaining
      have cell := updated.down
      change Heap.PointsTo 0 (wrap256 x) t' at cell
      rw [wrap256_of_lt lt] at cell
      exact .drop (.cut (.covar ⟨x,⟨Nat.lt_succ_self x⟩,⟨rfl⟩,⟨lt,h.writes+1,(Nat.succ_add x h.writes).symm.trans h.total,
        x,cell,fun hz => by rw [← h.total, Nat.succ_add]; exact hz⟩,e⟩))
  · rintro flag t ⟨h,⟨e⟩⟩
    cases flag with
    | inl => exact .inl (.drop (.cut (.covar ⟨h,⟨e.symm,rfl⟩⟩)))
    | inr =>
      refine .inr (.drop (.perform ⟨⟩ ?_ (fun z => PEmpty.elim z)))
      intro err post
      cases Sum.inl.inj post.down.down
      exact ⟨h.writes,h.total,e.symm⟩

/-- A test can inspect the stop, or the returned exit and one storage cell. -/
abbrev SlotResult := Stop ⊕ (ExitVal V [T] × Option Nat)

def project (q : Nat) : Result → SlotResult
  | .inl e => .inl e
  | .inr (z,t) => .inr (z,t q)

/-- The guard decides whether any heap is visible. On a normal exit, the
counter value is unchanged when no iteration ran and zero otherwise. -/
def finalView (old n : Nat) (b : Flag) (q : Nat) : SlotResult :=
  match b with
  | .inl () => .inr (.inl (0 : Nat), (PMap.single 0 (finalWord old n) : Mem) q)
  | .inr () => .inl (.inr ())

def Summary (old n : Nat) (b : Flag) (o : Result) :=
  PLift (∀ q, project q o = finalView old n b q)

def Receipt.summary {old n : Nat} {b : Flag} {o : Result}
    (h : Receipt old n b o) : Summary old n b o := by
  cases o with
  | inl e =>
    cases e with
    | inl => exact Empty.elim h
    | inr => cases h.property.2; exact ⟨fun _ => rfl⟩
  | inr p =>
    obtain ⟨z,t⟩ := p
    obtain ⟨p,⟨hb,hz⟩⟩ := h
    cases hb
    cases hz
    have final : Heap.PointsTo 0 (finalWord old n) t := p.final rfl ▸ p.owns
    exact ⟨fun q => congrArg (fun v => (Sum.inr (.inl (0 : Nat),v) : SlotResult)) (final q).down.down⟩

private def keepGuard : Command L [Bit] [Bit] :=
  .cut .var (.left .nil) .covar

private def lastWrite : Consumer L Bit [Bit] [Bit] :=
  .caseSum (.drop (.perform (.inl .store)
    (.pair (.const (.inl .zero)) .nil (.const (.inl .zero))) (.right .nil)
    (.drop keepGuard))) (.both .nil) (.both .nil) (.drop keepGuard)

/-- Only a nonempty countdown writes slot zero. The final guard still
executes after the store, so either branch can roll back. -/
def collapsed : Command L [T,Bit] [T] :=
  finishCtx.plug
    (.cut (.prim (.inl .iszero) .var) (.left (.right .nil)) lastWrite)

def verifyCollapsed {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s)
    (n : Nat) (bound : n < wordMod) (b : Flag) :
    Command.Verify ops spec true (Summary old n b) collapsed ⟨n,b,⟨⟩⟩ s := by
  let mid := fun (flag : Flag) t => Heap.PointsTo 0 (finalWord old n) t × PLift (flag = b)
  refine .join mid (.cut ?_) ?_
  · cases n with
    | zero => exact .inr (.drop (.cut (.covar ⟨own,⟨rfl⟩⟩)))
    | succ n =>
      change Consumer.VerifyIn ops spec true (.keep (.skip .nil)) _ lastWrite ⟨b,⟨⟩⟩ (ops (.inl .iszero) (n+1)) s
      rw [notZero bound]
      exact .inl (.drop (.perform ⟨old,own⟩ (fun _ bad => PEmpty.elim bad.2)
        (fun _ _ written => .drop (.cut (.covar ⟨written.down,⟨rfl⟩⟩)))))
  · rintro flag t ⟨last,⟨rfl⟩⟩
    cases flag with
    | inl =>
      refine .inl (.drop (.cut (.covar ⟨?_⟩)))
      exact fun q => congrArg (fun v => (Sum.inr (.inl (0 : Nat),v) : SlotResult)) (last q).down.down
    | inr =>
      refine .inr (.drop (.perform ⟨⟩ ?_ (fun z => PEmpty.elim z)))
      intro err post
      cases Sum.inl.inj post.down.down
      exact ⟨fun _ => rfl⟩

def unrolled : Command L [T,Bit] [T] :=
  finishCtx.plug (.cut initial (.left (.left .nil)) (.loop body.twice))

/-- The same stored words and rollback decision survive grouping the
iterations in pairs. Only the number of executed back-edges changes. -/
theorem unroll (ρ : Env V [T,Bit]) :
    Relational.Agree (count.eval relation ρ) (unrolled.eval relation ρ) :=
  let M := LawfulElgotModel.rel machine ops
  finishCtx.plugCongr M (Command.loopUnroll2 M initial (.left (.left .nil)) body) ρ

/-- The loop body carries the same heap invariant across either half of a pair. -/
def verifyUnrolled {ρ : Env V [T,Bit]} {s : Mem} {Q : Result → Type} :
    Command.Verify ops spec true Q count ρ s → Command.Verify ops spec true Q unrolled ρ s
  | .join mid (.cut (.loopCount inv n entry step)) post =>
    .join mid (.cut (.loopCount inv n entry (Consumer.VerifyIn.twiceCount (body := body) step))) post

def Rolled : Result → Type
  | .inl (.inr ()) => Unit
  | .inl (.inl ()) => Empty
  | .inr _ => Empty

def verifyAbort (s : Mem) : Command.VerifyIn ops spec true abortIn Rolled abort ⟨⟩ s :=
  .perform ⟨⟩ (fun _ p => by cases Sum.inl.inj p.down.down; exact ()) (fun z => PEmpty.elim z)

def verifyWriteAbort {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s) :
    Command.VerifyIn ops spec true abortIn Rolled (writeAbort .zero) ⟨⟩ s :=
  .perform ⟨old,own⟩ (fun _ bad => PEmpty.elim bad.2) (fun _ t _ => .drop (verifyAbort t))

end Sonatina.Examples.StorageLoop
