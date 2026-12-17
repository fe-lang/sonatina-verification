import Sonatina.Sequent.Verify
import Sonatina.Resources.HeapMachine
import Backend.Evm.EvmMachine

/-! # A storage countdown with a post-loop rollback guard

Each iteration stores the decremented counter in slot zero. The join
receives the original guard and either returns zero or rolls back. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Binding

abbrev T : Ty Unit := .base ()
abbrev Bit : Ty Unit := .sum .one .one
abbrev State : Ty Unit := .tensor T Bit

inductive Pure : Ty Unit → Ty Unit → Type where
  | zero : Pure .one T
  | one : Pure .one T
  | iszero : Pure T Bit
  | pred : Pure T T

inductive Op : Ty Unit → Ty Unit → Type where
  | store : Op (.tensor T T) .one
  | revert : Op .one .zero

abbrev L : Sig := ⟨Unit, Pure, Op⟩
abbrev V : Unit → Type := fun _ => Nat
abbrev Flag := Val V Bit

def prev (x : Nat) := match wrap256 x with
  | 0 => wordMod - 1
  | n+1 => n

def ops : PureOp L V
  | _, _, .zero, _ => (0 : Nat)
  | _, _, .one, _ => (1 : Nat)
  | _, _, .iszero, x => if wrap256 x = 0 then .inr () else .inl ()
  | _, _, .pred, x => prev x

abbrev Mem := Heap Nat Nat
abbrev Stop := Unit ⊕ Unit

def Bad : Stop → Type
  | .inl () => Unit
  | .inr () => Empty

open Container

/-- Storage and rollback share one heap. The sum tag chooses the provider
before the request is run. Only the original heap error is a fault. -/
private def parts : Bool → Container
  | false => Heap.container Nat Nat
  | true => ⟨Unit, fun _ => PEmpty⟩

private def providers : (tag : Bool) → Container.Machine (parts tag) Mem Stop
  | false => Heap.machine.mapStop Sum.inl
  | true => fun _ => .inl (.inr ())

private def locality : (tag : Bool) → (providers tag).Local Bad
  | false => Heap.machineLocal.mapStop Sum.inl (fun _ _ => ())
  | true => fun _ _ => .inr ⟨⟨rfl⟩⟩

set_option backward.match.sparseCases false in
private def calls : Impl (Eff L V) (Container.sigma parts)
  | ⟨.store, x⟩ => Free.call (C := Container.sigma parts) ⟨false, Heap.Op.store (wrap256 x.1) (wrap256 x.2)⟩
  | ⟨.revert, _⟩ => Free.call (C := Container.sigma parts) ⟨true, ()⟩

def machine : Container.Machine (Eff L V) Mem Stop :=
  (Container.Machine.copair providers).impl calls

def localMachine : machine.Local Bad :=
  Container.Machine.Local.impl (m := Container.Machine.copair providers)
    (Container.Machine.Local.copair locality) calls

abbrev relation := ElgotModel.rel machine ops
abbrev Result := Relational.Out Mem Stop (ExitVal V [T])

def abort : Command L [T] [] := .perform .revert .unit .nil .absurd

def writeAbort (k : Pure .one T) : Command L [T] [] :=
  .perform .store (.pair (.const k) .nil (.const .one)) .nil (.drop abort)

def advance : Consumer L T [State,Bit,T] [Bit] :=
  .muTilde
    (.perform .store (.pair (.const .zero) (.right .nil) .var)
      (.both (.right .nil)) (.drop
        (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) (.covar .here))))

def step : Command L [State,Bit,T] [T,Bit] :=
  .cut (.prim .pred .var) (.left (.right .nil)) advance

def test : Consumer L Bit [State,Bit,T] [T,Bit] :=
  .caseSum (.drop step) (.left (.both .nil))
    (.drop (.cut .var (.left .nil) (.covar (.there .here))))

def body : Consumer L State [State,Bit,T] [] :=
  .splitBoth (.cut (.prim .iszero .var) (.both (.right .nil)) test)

def initial : Producer L State [T,Bit] := .pair .var (.left (.right .nil)) .var

def countdown : Command L [Bit,T] [T,Bit] := .loop initial (.left (.left .nil)) body

def finish : Consumer L Bit [T] [] :=
  .caseSum (.drop (.cut (.const .zero) .nil (.covar .here))) .nil (.drop abort)

def finishCtx : Context L (.cmd [Bit,T]) [T,Bit] (.cmd [T]) [T,Bit] :=
  .push .hole (.joinLeft (.left (.left .nil)) finish)

def count : Command L [T] [T,Bit] := finishCtx.plug countdown

theorem storeResult (k v : Nat) (s : Mem) :
    machine (⟨.store,(k,v)⟩,s) =
      Sum.map Sum.inl id (Heap.storeOut (s (wrap256 k)) (s.set (wrap256 k) (wrap256 v))) := by
  let key := wrap256 k
  let value := wrap256 v
  change (Free.resume (C := Container.sigma parts) (E := Stop) Free.pure
    (Sum.map Sum.inl id (Heap.storeOut (s key) (s.set key value)))).run
      (Container.Machine.copair providers) = _
  cases s (wrap256 k) <;> rfl

theorem storeStep {s : Mem} (k v : Nat) (own : s (wrap256 k) ≠ none) :
    machine (⟨.store,(k,v)⟩,s) = .inr ((),s.set (wrap256 k) (wrap256 v)) := by
  rw [storeResult]
  cases h : s (wrap256 k) with
  | none => exact (own h).elim
  | some _ => rfl

open Container Relational

private def abortPost : Stop ⊕ (PEmpty × Mem) → Type
  | .inl (.inr ()) => Unit
  | .inl (.inl ()) => Empty
  | .inr (x, _) => PEmpty.elim x

set_option backward.match.sparseCases false in
def spec : DepPoly ((Eff L V).runtime Mem Stop) where
  Pre
    | (⟨.store, x⟩, s) => (v : Nat) × Heap.PointsTo (wrap256 x.1) v s
    | (⟨.revert, _⟩, _) => Unit
  Post
    | (⟨.store, x⟩, _), _, .inr (_, t) => Heap.PointsTo (wrap256 x.1) (wrap256 x.2) t
    | (⟨.store, _⟩, _), _, .inl _ => Empty
    | (⟨.revert, _⟩, _), _, o => abortPost o

private def contracts : (tag : Bool) → DepPoly ((parts tag).runtime Mem Stop)
  | false => Heap.spec.mapStop Sum.inl
  | true => ⟨fun _ => Unit, fun _ _ => abortPost⟩

private def providerEvidence : (tag : Bool) → Evidence (contracts tag) (providers tag)
  | false => Heap.evidence.mapStop Sum.inl
  | true => fun _ _ => ()

private def verifiedCalls : ImplDep spec (DepPoly.sigmaRuntime contracts) calls.thread := by
  intro req pre
  obtain ⟨⟨op, arg⟩, s⟩ := req
  cases op with
  | revert =>
    refine .request pre ?_
    intro o post
    cases o <;> exact .pure post
  | store =>
    refine .request pre ?_
    intro o post
    cases o with
    | inl => exact PEmpty.elim post.2
    | inr => exact .pure post.down

def evidence : Evidence spec machine :=
  verifiedCalls.run (Evidence.copair (m := providers) (t := contracts) providerEvidence)

def safe : ∀ req pre e, spec.Post req pre (.inl e) → Bad e → Empty := by
  intro req pre e post bad
  obtain ⟨⟨op, arg⟩, s⟩ := req
  cases op with
  | store => exact post
  | revert =>
    cases e with
    | inl => exact post
    | inr => exact bad

def noFrameWrite {tot : Bool} {Q : Result → Type} {s : Mem} (free : s 1 = none) :
    Command.Verify ops spec tot Q (writeAbort .one) ⟨⟩ s → Empty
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
    ops .iszero (n+1) = .inl () := by
  change (if wrap256 (n+1) = 0 then Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt h, if_neg (show n+1 ≠ 0 from fun e => nomatch e)]
  rfl

private theorem decrement {n : Nat} (h : n+1 < wordMod) :
    prev (n+1) = n := by
  unfold prev
  rw [wrap256_of_lt h]

/-- The same invariant accounts for the writes on both sides of the final guard.
The count is a witness about the source, independent of target gas. -/
def verify {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s)
    (n : Nat) (bound : n < wordMod) (b : Flag) :
    Command.Verify ops spec true (Receipt old n b) count ⟨n,b,⟨⟩⟩ s := by
  let mid := fun (flag : Flag) t => Progress old n 0 t × PLift (flag = b)
  let inv := fun (m : Nat) (a : Val V State) t =>
    PLift (a.1 = m) × Progress old n m t × PLift (a.2 = b)
  refine .join mid (.loopCount inv n
    ⟨⟨rfl⟩,⟨bound,0,rfl,old,own,fun e => congrArg (finalWord old) e.symm⟩,⟨rfl⟩⟩ ?_) ?_
  · rintro m ⟨left,flag⟩ t ⟨⟨eq⟩,h,e⟩
    change left = m at eq
    subst m
    refine .split (.cut ?_)
    cases left with
    | zero => exact .inr (.drop (.cut (.covar ⟨h,e⟩)))
    | succ x =>
      change Consumer.Verify ops spec true _ test ⟨_,flag,⟨⟩⟩ (ops .iszero (x+1)) t
      rw [notZero h.remaining]
      refine .inl (.drop (.cut ?_))
      change Consumer.Verify ops spec true _ advance ⟨flag,⟨⟩⟩ (prev (x+1)) t
      rw [decrement h.remaining]
      refine .muTilde (.perform ⟨h.last,h.owns⟩ (fun _ bad => Empty.elim bad) ?_)
      intro _ t' updated
      have lt := Nat.lt_of_succ_lt h.remaining
      change Heap.PointsTo 0 (wrap256 x) t' at updated
      rw [wrap256_of_lt lt] at updated
      exact .drop (.cut (.covar ⟨x,⟨Nat.lt_succ_self x⟩,⟨rfl⟩,⟨lt,h.writes+1,(Nat.succ_add x h.writes).symm.trans h.total,
        x,updated,fun hz => by rw [← h.total, Nat.succ_add]; exact hz⟩,e⟩))
  · rintro flag t ⟨h,⟨e⟩⟩
    cases flag with
    | inl => exact .inl (.drop (.cut (.covar ⟨h,⟨e.symm,rfl⟩⟩)))
    | inr =>
      refine .inr (.drop (.perform () ?_ (fun z => PEmpty.elim z)))
      intro err post
      cases err with
      | inl => exact Empty.elim post
      | inr => exact ⟨h.writes,h.total,e.symm⟩

def unrolled : Command L [T] [T,Bit] :=
  finishCtx.plug (.loop initial (.left (.left .nil)) body.twice)

/-- The same stored words and rollback decision survive grouping the
iterations in pairs. Only the number of executed back-edges changes. -/
theorem unroll (ρ : Env V [T,Bit]) :
    Relational.Agree (count.eval relation ρ) (unrolled.eval relation ρ) :=
  let M := LawfulElgotModel.rel machine ops
  finishCtx.plugCongr M (Command.loopUnroll2 M initial (.left (.left .nil)) body) ρ

/-- The loop body carries the same heap invariant across either half of a pair. -/
def verifyUnrolled {ρ : Env V [T,Bit]} {s : Mem} {Q : Result → Type} :
    Command.Verify ops spec true Q count ρ s → Command.Verify ops spec true Q unrolled ρ s
  | .join mid (.loopCount inv n entry step) post =>
    .join mid (.loopCount inv n entry (Consumer.Verify.twiceCount (body := body) step)) post

def Rolled : Result → Type
  | .inl (.inr ()) => Unit
  | .inl (.inl ()) => Empty
  | .inr _ => Empty

def verifyAbort (s : Mem) : Command.Verify ops spec true Rolled abort ⟨⟩ s :=
  .perform () (fun _ p => by cases ‹Stop› <;> exact p) (fun z => PEmpty.elim z)

def verifyWriteAbort {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s) :
    Command.Verify ops spec true Rolled (writeAbort .zero) ⟨⟩ s :=
  .perform ⟨old,own⟩ (fun _ bad => Empty.elim bad) (fun _ t _ => .drop (verifyAbort t))

end Sonatina.Examples.StorageLoop
