import Sonatina.Analysis.PrivateWrite
import Backend.Evm.EvmMachine
import Sonatina.Sequent.Verify
import Sonatina.Sequent.Fuel

/-!
# A private storage update under a caller frame

Each request is implemented by one access to the normalized slot.
The observer records the returned word and the contents of any named
slot. Requiring agreement at each slot avoids function extensionality.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Storage

open Prelude Prelude.Container Sonatina.Sequent Sonatina.Binding

abbrev T : Ty Unit := .base ()

inductive Sym : Ty Unit → Ty Unit → Type where
  | constant (n : Nat) : Sym .one T

inductive Req : Ty Unit → Ty Unit → Type where
  | load : Req T T
  | store : Req (.tensor T T) .one

abbrev L : Sig := ⟨Unit, Sym, Req⟩
abbrev V (_ : Unit) := Nat
abbrev Mem := Heap Nat Nat

def ops : PureOp L V
  | _, _, .constant n, _ => wrap256 n

def impl : Impl (Eff L V) (Heap.container Nat Nat)
  | ⟨Req.load, x⟩ => .request (.load (wrap256 x)) fun y => .pure (wrap256 y)
  | ⟨Req.store, p⟩ => .request (.store (wrap256 p.1) (wrap256 p.2)) fun _ => .pure ()

def machine : Container.Machine (Eff L V) Mem Unit := Heap.machine.impl impl

def machineLocal : machine.Local (fun _ => Unit) := Heap.machineLocal.impl impl

theorem loadStep (x : Nat) (s : Mem) :
    machine (⟨Req.load,x⟩,s) = Heap.loadOut ((s (wrap256 x)).map wrap256) s := by
  change Heap.afterLoad (fun y => .pure (wrap256 y)) (s (wrap256 x)) s = _
  cases s (wrap256 x) <;> rfl

theorem storeStep (x y : Nat) (s : Mem) :
    machine (⟨Req.store,(x,y)⟩,s) = Heap.storeOut (s (wrap256 x)) (s.set (wrap256 x) (wrap256 y)) := by
  change Heap.afterStore (fun _ => .pure ()) (s (wrap256 x)) (s.set (wrap256 x) (wrap256 y)) = _
  cases s (wrap256 x) <;> rfl

def translated {X : Type} (p : Free (Eff L V) X) : Free (Heap.container Nat Nat) X :=
  p.subst impl

theorem translatedRun {X : Type} (p : Free (Eff L V) X) (s : Mem) :
    Heap.machine.run (translated p) s = machine.run p s :=
  Container.Machine.runSubst impl Heap.machine p s

def i (cd : CallData) := wrap256 (cd.word 0)
def j (cd : CallData) := wrap256 (cd.word 32)
def k (cd : CallData) := wrap256 (cd.word 64)

abbrev Term := Thinned (Acyclic L [T]) [T,T,T]

def inputs (cd : CallData) : Env V [T,T,T] := ⟨i cd, j cd, k cd, ⟨⟩⟩

def eval (d : Term) (cd : CallData) : Free (Eff L V) (ExitVal V [T]) :=
  d.term.val.evalFree V ops d.term.property (d.thin.select (inputs cd))

structure Input where
  cd : CallData
  sent : Mem
  frame : Mem
  whole : Mem
  split : PRSA.Sep sent frame whole

structure Admission (x : Input) where
  same : i x.cd = k x.cd
  disjoint : i x.cd ≠ j x.cd
  old : Nat
  seen : Nat
  ownI : x.sent (i x.cd) = some old
  ownJ : x.sent (j x.cd) = some seen
  ticket : Nat

abbrev Out := Unit ⊕ (ExitVal V [T] × Mem)

structure Receipt {x : Input} (a : Admission x) (z : Nat) where
  ticket : Nat
  returned : z = wrap256 a.seen

def Safe (d : Term) : Prop :=
  ∀ (x : Input), Admission x → machine.run (eval d x.cd) x.sent ≠ .inl ()

abbrev Program := {d : Term // Safe d}

def observe (slot : Nat) : Out → Unit ⊕ (Nat × Option Nat)
  | .inl _ => .inl ()
  | .inr r => .inr (r.1.get, r.2 slot)

def tests : Contextual.Tests Program (Unit ⊕ (Nat × Option Nat)) :=
  .ofEq ((x : Input) × Admission x × Nat) fun t p => observe t.2.2 (machine.run (eval p.val t.1.cd) t.1.sent)

/-! ## Factor the store and discharge the exact contextual obligation -/

private def pairArg (v : Nat) : Producer L (.tensor T T) [T] :=
  .pair .var (.left .nil) (.const (Sym.constant v))

private def tail {D : Ctx Unit} (exit : Elem T D) : Consumer L .one D [T,T] :=
  .drop (.perform Req.load .var (.left (.right .nil)) (.muTilde
    (.perform Req.store (pairArg 0) (.right (.left .nil)) (.drop
      (.cut .var (.left .nil) (.covar exit))))))

private def splitStore : Cover [T] [T,T] [T,T,T] := .left (.right (.right .nil))

def body {D : Ctx Unit} (exit : Elem T D) : Command L D [T,T,T] :=
  .perform Req.store (pairArg 1) splitStore (tail exit)

def original : Term := .full ⟨body .here, trivial⟩

def eliminated : Term := PrivateWrite.residual splitStore (tail .here) trivial

private def suffix (a b : Nat) : Free (Heap.container Nat Nat) (ExitVal V [T]) :=
  .request (.load a) fun r => .request (.store b 0) fun _ => .pure (.inl (wrap256 r))

theorem tailTree (cd : CallData) :
    translated (eval eliminated cd) = suffix (j cd) (k cd) := by
  change suffix (wrap256 (wrap256 _)) (wrap256 (wrap256 _)) = _
  rw [wrap256_idempotent, wrap256_idempotent]
  rfl

theorem sourceTree (cd : CallData) :
    translated (eval original cd) =
      .request (.store (i cd) 1) (fun _ => translated (eval eliminated cd)) := by
  have first : eval original cd = Free.request (C := Eff L V)
      ⟨Req.store, (i cd, (1 : Nat))⟩ (fun _ => eval eliminated cd) :=
    PrivateWrite.peel (L := L) (D' := [T]) V ops Req.store (pairArg 1) splitStore (tail .here) trivial (inputs cd)
  rw [first]
  change Free.request (C := Heap.container Nat Nat) (.store (wrap256 (wrap256 (cd.word 0))) 1)
    (fun _ => translated (eval eliminated cd)) = _
  rw [wrap256_idempotent]
  rfl

/-- Uniform over initial heaps. A single heap can mask the first write if
the cell already holds one. -/
def Need (cd : CallData) : Prop :=
  ∀ (s : Mem) (slot : Nat), PrivateWrite.Need (observe slot)
    (i cd) 1 (translated (eval eliminated cd)) s

theorem exactNeed (cd : CallData) : Need cd ↔ ∀ (s : Mem) (slot : Nat),
    observe slot (machine.run (eval original cd) s) =
      observe slot (machine.run (eval eliminated cd) s) := by
  constructor
  · intro h s slot
    rw [← translatedRun, ← translatedRun, sourceTree]
    exact h s slot
  · intro h s slot
    have ok := h s slot
    rw [← translatedRun, ← translatedRun, sourceTree] at ok
    exact ok

private theorem suffixRun (a b : Nat) (s : Mem) {v w : Nat}
    (ha : s a = some v) (hb : s b = some w) :
    Heap.machine.run (suffix a b) s = .inr (.inl (wrap256 v), s.set b 0) := by
  change Heap.afterLoad (fun x => .request (.store b 0) fun _ => .pure (.inl (wrap256 x) : ExitVal V [T]))
    (s a) s = _
  rw [ha]
  change Heap.afterStore (fun _ => .pure (.inl (wrap256 v) : ExitVal V [T])) (s b) (s.set b 0) = _
  rw [hb]
  rfl

private def zero : Mem := fun _ => some 0

private theorem total (a b : Nat) : ∃ n, zero.set a 1 b = some n := by
  by_cases h : b = a
  · cases h
    exact ⟨1, PMap.set_same zero a 1⟩
  · exact ⟨0, PMap.set_other zero h 1⟩

/-- Agreement for all initial states forces both an overwrite and an
independent load. One all-zero heap distinguishes either violation. -/
theorem aliasCriterion (cd : CallData) : Need cd ↔ i cd = k cd ∧ i cd ≠ j cd := by
  constructor
  · intro ok
    have e := ok zero (i cd)
    rw [tailTree] at e
    change observe (i cd) (Heap.machine.run (suffix (j cd) (k cd)) (zero.set (i cd) 1)) =
      observe (i cd) (Heap.machine.run (suffix (j cd) (k cd)) zero) at e
    obtain ⟨v, hv⟩ := total (i cd) (j cd)
    obtain ⟨w, hw⟩ := total (i cd) (k cd)
    rw [suffixRun _ _ _ hv hw, suffixRun _ _ zero (v := 0) (w := 0) rfl rfl] at e
    have eq := Sum.inr.inj e
    constructor
    · by_cases same : i cd = k cd
      · exact same
      · have bad : (zero.set (i cd) 1).set (k cd) 0 (i cd) = zero.set (k cd) 0 (i cd) :=
          congrArg Prod.snd eq
        rw [PMap.set_other _ same, PMap.set_other _ same, PMap.set_same] at bad
        cases bad
    · intro same
      rw [← same, PMap.set_same] at hv
      have bad : wrap256 v = 0 := congrArg Prod.fst eq
      rw [← Option.some.inj hv] at bad
      cases bad
  · intro h s slot
    rw [tailTree]
    apply PrivateWrite.throughLoads
    · intro z t u agree
      exact congrArg (fun cell => Sum.inr (z.get, cell)) (agree slot)
    · exact ⟨h.2, fun _ _ => h.1⟩

def check (cd : CallData) : Decidable (Need cd) :=
  if h : i cd = k cd ∧ i cd ≠ j cd then .isTrue ((aliasCriterion cd).mpr h)
  else .isFalse (fun yes => h ((aliasCriterion cd).mp yes))

theorem eliminatedRun (x : Input) (a : Admission x) :
    machine.run (eval eliminated x.cd) x.sent =
      .inr (.inl (wrap256 a.seen), x.sent.set (k x.cd) 0) := by
  rw [← translatedRun, tailTree]
  exact suffixRun _ _ _ a.ownJ ((congrArg x.sent a.same.symm).trans a.ownI)

theorem agreement (x : Input) (a : Admission x) (slot : Nat) :
    observe slot (machine.run (eval original x.cd) x.sent) =
      .inr (wrap256 a.seen, x.sent.set (k x.cd) 0 slot) := by
  have ok := (aliasCriterion x.cd).mpr ⟨a.same, a.disjoint⟩
  rw [(exactNeed x.cd).mp ok x.sent slot, eliminatedRun x a]
  rfl

def baseline : Program :=
  ⟨original, fun x a stop => by
    have eq := agreement x a (i x.cd)
    rw [stop] at eq
    cases eq⟩

def deletion : Candidate tests baseline :=
  ⟨⟨eliminated, fun x a stop => nomatch stop.symm.trans (eliminatedRun x a)⟩,
    fun ⟨x,a,slot⟩ =>
      (exactNeed x.cd).mp ((aliasCriterion x.cd).mpr ⟨a.same, a.disjoint⟩) x.sent slot⟩

def success (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    {r // machine.run (eval c.term.val x.cd) x.sent = .inr r} := by
  cases h : machine.run (eval c.term.val x.cd) x.sent with
  | inl u => exact (c.term.property x a h).elim
  | inr r => exact ⟨r, rfl⟩

theorem result (c : Candidate tests baseline) (x : Input) (a : Admission x) (slot : Nat) :
    ((success c x a).val.1.get, (success c x a).val.2 slot) =
      (wrap256 a.seen, x.sent.set (k x.cd) 0 slot) := by
  have ok := (c.correct ⟨x, a, slot⟩).symm.trans (agreement x a slot)
  change observe slot (machine.run (eval c.term.val x.cd) x.sent) = _ at ok
  rw [(success c x a).property] at ok
  exact Sum.inr.inj ok

theorem finalCell (c : Candidate tests baseline) (x : Input) (a : Admission x) (slot : Nat) :
    (success c x a).val.2 slot = x.sent.set (k x.cd) 0 slot :=
  congrArg Prod.snd (result c x a slot)

/-! ## Transport a dependent receipt through the winning computation -/

/-- The specification observes successful delivery of one word. A stop
cannot satisfy any admission, even when the expected word is zero. -/
abbrev interface : Container := ⟨Input, fun _ => Unit ⊕ Nat⟩

def reply : Out → Unit ⊕ Nat
  | .inl _ => .inl ()
  | .inr r => .inr r.1.get

def spec : DepPoly interface where
  Pre := Admission
  Post _ a := Sum.elim (fun _ => Empty) (Receipt a)

def provider (d : Term) : Section interface :=
  fun x => reply (machine.run (eval d x.cd) x.sent)

private theorem project (r : Out) (slot : Nat) :
    (observe slot r).map id Prod.fst = reply r := by
  cases r <;> rfl

/-- Projecting any one of the pointwise tests gives the result word. -/
theorem originalReply (x : Input) (a : Admission x) :
    provider original x = .inr (wrap256 a.seen) :=
  (project _ _).symm.trans (congrArg (Sum.map id Prod.fst) (agreement x a (i x.cd)))

def sourceProof : Evidence spec (provider original) :=
  fun x a => Eq.rec (motive := fun r _ => spec.Post x a r)
    (show spec.Post x a (.inr (wrap256 a.seen)) from
      (⟨a.ticket, rfl⟩ : Receipt a (wrap256 a.seen)))
    (originalReply x a).symm

theorem correctReply (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    provider original x = provider c.term.val x :=
  (project _ _).symm.trans ((congrArg (Sum.map id Prod.fst)
    (c.correct ⟨x,a,i x.cd⟩)).trans (project _ _))

/-- The runtime extension carries the exact caller frame from the split. -/
def extension (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    LocalStep x.frame (success c x a).val
      (Heap.machine.run (translated (eval c.term.val x.cd)) x.whole) := by
  let tr := translated (eval c.term.val x.cd)
  have h := Heap.machineLocal.run tr x.split
  have small : Heap.machine.run tr x.sent = .inr (success c x a).val :=
    (translatedRun _ _).trans (success c x a).property
  rw [small] at h
  exact h.down

def access (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    FreeDep (FixedProvider.along (Heap.outside x.frame) Heap.machine)
      (fun _ => Unit) ((translated (eval c.term.val x.cd)).thread x.whole) :=
  Heap.avoids _ x.split ((translatedRun _ _).trans (success c x a).property)

private theorem wholeReply (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    provider original x =
      reply (Heap.machine.run (translated (eval c.term.val x.cd)) x.whole) := by
  have eq := correctReply c x a
  change provider original x = reply (machine.run (eval c.term.val x.cd) x.sent) at eq
  rw [(success c x a).property] at eq
  rw [(extension c x a).eq]
  exact eq

abbrev Delivered {x : Input} (a : Admission x) (r : Out) := spec.Post x a (reply r)

/-- Reindex the source evidence along the candidate certificate and the
frame extension. Keep each request's admission at the actual reply. -/
def verifySelected (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    FreeDep (FixedProvider.along (Heap.outside x.frame) Heap.machine)
      (Delivered a) ((translated (eval c.term.val x.cd)).thread x.whole) :=
  FixedProvider.withResult (S := Heap.outside x.frame) (Q := Delivered a)
    Heap.machine _ (access c x a)
    (Eq.rec (motive := fun r _ => spec.Post x a r) (sourceProof x a) (wholeReply c x a))

/-- Running the access proof returns exactly the transported source
witness, including the data chosen at admission. -/
theorem runVerification (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    (verifySelected c x a).run (FixedProvider.actual (Heap.outside x.frame) Heap.machine) =
      Eq.rec (motive := fun r _ => spec.Post x a r) (sourceProof x a) (wholeReply c x a) :=
  FixedProvider.runWithResult (S := Heap.outside x.frame) (Q := Delivered a)
    Heap.machine _ (access c x a) _

/-- Read the winning receipt by executing its dependent proof on the
provider. The successful result agrees with the small-footprint run. -/
def winning (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    Receipt a (success c x a).val.1.get :=
  Eq.rec (motive := fun r _ => spec.Post x a r)
    ((verifySelected c x a).run (FixedProvider.actual (Heap.outside x.frame) Heap.machine))
    (congrArg reply (extension c x a).eq)

private def ticketAt {x : Input} {a : Admission x} :
    {r : Unit ⊕ Nat} → spec.Post x a r → Nat
  | .inl _, p => nomatch p
  | .inr _, p => p.ticket

private theorem transportTicket {x : Input} {a : Admission x} {r t : Unit ⊕ Nat}
    (p : spec.Post x a r) (h : r = t) :
    ticketAt (Eq.rec (motive := fun y _ => spec.Post x a y) p h) = ticketAt p := by
  cases h
  rfl

/-- The source picks the admission's ticket. The candidate, frame and
provider transport that choice even when other tickets satisfy the postcondition. -/
theorem winningTicket (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    (winning c x a).ticket = a.ticket := by
  unfold winning
  refine (transportTicket (a := a) _ (congrArg reply (extension c x a).eq)).trans ?_
  rw [runVerification]
  refine (transportTicket (sourceProof x a) (wholeReply c x a)).trans ?_
  unfold sourceProof
  exact transportTicket (a := a) _ (originalReply x a).symm

/-! ## Command-level certificates for the physical storage operations -/

/-- Each storage request has to return successfully on its sent heap.
A request that depends on the caller's frame cannot supply this admission. -/
def requirement : DepPoly ((Eff L V).runtime Mem Unit) where
  Pre req := PLift (machine req ≠ .inl ())
  Post req _ out := PLift (machine req = out)

abbrev permitsCalls := requirement.frame (fun _ => PUnit.{1})

def callEvidence : Evidence permitsCalls machine :=
  Evidence.frame _ machineLocal (fun _ h _ failed _ => (h.down failed.down).elim)
    (fun _ _ => ⟨rfl⟩)

private def extendDelivered {x : Input} {a : Admission x} {small big : Out} {f : Mem}
    (h : Delivered a small) (ext : LocalAt (fun _ => Unit) f small big) :
    Delivered a big := by
  cases small with
  | inl => exact Empty.elim h
  | inr r => rw [ext.down.eq]; exact h

/-- The graph postcondition fixes the sent part of each reply. At the
continuation, locality extends the remaining successful computation over
the retained part without changing its receipt. -/
private def permitTree {x : Input} {a : Admission x} :
    (d : Free (Eff L V) (ExitVal V [T])) → (s : Mem) →
    Delivered a (machine.run d s) → FreeDep permitsCalls (Delivered a) (d.thread s)
  | .pure _, _, h => .pure h
  | .request op k, s, h => by
    change Delivered a ((Free.resume k (machine (op,s))).run machine) at h
    have enabled : machine (op,s) ≠ .inl () := by
      intro bad
      rw [bad] at h
      exact Empty.elim h
    let pre : permitsCalls.Pre (op,s) :=
      {left := s, right := PRSA.unit, sep := PRSA.idRight s, px := ⟨enabled⟩, qx := ⟨⟩}
    refine .request pre ?_
    intro outcome post
    cases outcome with
    | inl err => exact (enabled post.down.down).elim
    | inr pair =>
      obtain ⟨u,sep,eq⟩ := post
      change PLift (machine (op,s) = .inr (pair.1,u)) at eq
      rw [eq.down] at h
      exact permitTree (k pair.1) pair.2 (extendDelivered h (machineLocal.run _ sep))

/-- Verify the exact winning command and its routed operands. -/
def certificate (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    Command.Verify ops permitsCalls true (Delivered a) c.term.val.term.val
      (c.term.val.thin.select (inputs x.cd)) x.sent :=
  Command.Verify.ofFreeDep ops _ c.term.val.term.property _ _
    (permitTree (eval c.term.val x.cd) x.sent
      (Eq.rec (motive := fun out _ => Delivered a out)
        (show Delivered a (.inr (success c x a).val) from winning c x a) (success c x a).property.symm))

/-- The same provider specification discharges every invocation on the whole heap. -/
def framedCertificate (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    Command.Verify ops permitsCalls true (Framed (Delivered a) x.frame) c.term.val.term.val
      (c.term.val.thin.select (inputs x.cd)) x.whole :=
  (certificate c x a).frameIn x.split

end Sonatina.Examples.Storage
