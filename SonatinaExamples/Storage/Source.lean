import Sonatina.Analysis.PrivateWrite
import Sonatina.Dialects.WordArith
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
namespace Sonatina.Examples.Storage

open Prelude Prelude.Container Sonatina.Sequent Sonatina.Binding

abbrev T : Ty Unit := .base ()

abbrev L : Sig := ⟨Unit, WordArith (), KVStorage () ()⟩
abbrev V (_ : Unit) := Nat
abbrev Mem := Heap Nat Nat

def ops : PureOp L V := WordArith.nat (V := V) (w := ()) rfl

def impl : Impl (Eff L.Base L.Eff V) (Heap.container Nat Nat) :=
  KVStorage.impl wrap256 wrap256

def machine : Container.Machine (Eff L.Base L.Eff V) Mem Unit := KVStorage.machine wrap256 wrap256

def machineLocal : machine.Local (fun _ => Unit) :=
  KVStorage.localMachine (k := ()) (v := ()) (V := V) wrap256 wrap256

def translated {X : Type} (p : Free (Eff L.Base L.Eff V) X) : Free (Heap.container Nat Nat) X :=
  p.subst impl

theorem translatedRun {X : Type} (p : Free (Eff L.Base L.Eff V) X) (s : Mem) :
    Heap.machine.run (translated p) s = machine.run p s :=
  Container.Machine.runSubst impl Heap.machine p s

def i (cd : CallData) := wrap256 (cd.word 0)
def j (cd : CallData) := wrap256 (cd.word 32)
def k (cd : CallData) := wrap256 (cd.word 64)

abbrev Term := Thinned (Acyclic.onInputs L [T]) [T,T,T]

def inputs (cd : CallData) : Env V [T,T,T] := ⟨i cd, j cd, k cd, ⟨⟩⟩

def eval (d : Term) (cd : CallData) : Free (Eff L.Base L.Eff V) (ExitVal V [T]) :=
  d.term.val.evalFree V ops d.term.property (d.thin.select (inputs cd))

structure Input where
  cd : CallData
  sent : Mem
  frame : Mem
  whole : Mem
  split : PRSA.Sep sent frame whole
  present : cd.present = true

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

private def pairArg (v : L.Pure .one T) : Producer L (.tensor T T) [T] :=
  .pair .var (.left .nil) (.const v)

private def tail : Consumer L .one [T,T] [T] :=
  .drop (.perform .load .var (.left (.right .nil)) (.muTilde
    (.perform .store (pairArg .zero) (.right (.left .nil)) (.drop
      (.cut .var (.left .nil) .covar)))))

private def splitStore : Cover [T] [T,T] [T,T,T] := .left (.right (.right .nil))

def body : Command L [T,T,T] [T] :=
  .perform .store (pairArg .one) splitStore tail

def original : Term := .full ⟨body, trivial⟩

private def scan : PrivateWrite.Recognizer L V Nat :=
  PrivateWrite.recognize (L := L) (V := V) (.here (k := ()) (v := ())) wrap256 wrap256

private def heap : PrivateWrite.Lowering scan where
  Result X := X
  run := translated
  store op f h _ x k := by cases op; cases h; rfl

private def site := (PrivateWrite.find scan ops original).get (by decide +kernel)

/-- Deleting the recognized store also removes the unused calldata word. -/
def eliminated : Term := site.replacement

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
  have step := site.lower heap (inputs cd)
  change translated (eval original cd) =
    Free.request (C := Heap.container Nat Nat) (.store (wrap256 (wrap256 (cd.word 0))) 1)
      (fun _ => translated (eval eliminated cd)) at step
  rw [wrap256_idempotent] at step
  exact step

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

private def Full (s : Mem) : Prop := ∀ q, ∃ n, s q = some n

private theorem total {s : Mem} (full : Full s) (a x : Nat) : Full (s.set a x) := by
  intro b
  by_cases h : b = a
  · cases h
    exact ⟨x, PMap.set_same s a x⟩
  · rw [PMap.set_other s h x]
    exact full b

/-- EVM storage supplies every slot. All three normalized requests therefore
succeed without any distinctness or overwrite hypothesis. -/
theorem sourceTotal (cd : CallData) (st : Nat → Nat) :
    ∃ z t, machine.run (eval original cd) (fun q => some (st q)) = .inr (z,t) ∧
      ∀ q, ∃ n, t q = some n := by
  let s : Mem := fun q => some (st q)
  have full : Full s := fun q => ⟨st q, rfl⟩
  have written := total full (i cd) 1
  obtain ⟨v,hv⟩ := written (j cd)
  obtain ⟨_,hw⟩ := written (k cd)
  rw [← translatedRun,sourceTree,tailTree]
  exact ⟨.inl (wrap256 v),_,suffixRun _ _ _ hv hw, total written (k cd) 0⟩

/-- Agreement for all initial states forces both an overwrite and an
independent load. One all-zero heap distinguishes either violation. -/
theorem aliasCriterion (cd : CallData) : Need cd ↔ i cd = k cd ∧ i cd ≠ j cd := by
  constructor
  · intro ok
    have e := ok zero (i cd)
    rw [tailTree] at e
    change observe (i cd) (Heap.machine.run (suffix (j cd) (k cd)) (zero.set (i cd) 1)) =
      observe (i cd) (Heap.machine.run (suffix (j cd) (k cd)) zero) at e
    obtain ⟨v, hv⟩ := total (s := zero) (fun _ => ⟨0,rfl⟩) (i cd) 1 (j cd)
    obtain ⟨w, hw⟩ := total (s := zero) (fun _ => ⟨0,rfl⟩) (i cd) 1 (k cd)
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

/-! ## On-chain alias test -/

private abbrev Bit : Ty Unit := .sum .one .one

private def compareKeys : Producer L Bit [T,T] :=
  .prim .eq (.pair .var (.left (.right .nil)) .var)

/-- Return the fallback flag. A distinct last key always needs both stores.
When the keys agree, a load of the first key still needs both stores. -/
private def fallback : Command L [T,T,T] [Bit] :=
  .cut compareKeys (.both (.right (.left .nil))) (.caseSum
    (.drop (.cut (.inr .unit) .nil .covar)) (.right (.right .nil)) (.both .nil)
    (.drop (.cut compareKeys (.left (.left .nil)) .covar)))

/-- The join shares a single copy of the fallback and deleted bodies. -/
def guarded : Term :=
  .full ⟨.join fallback (Cover.diag _) (.right .nil) (.caseSum (.drop eliminated.term.val) (.right (.both (.both .nil)))
    (.both .nil) (.drop original.term.val)),
    ⟨⟨trivial,trivial⟩, trivial,trivial⟩⟩

private def flag (x y : Nat) : Val V Bit :=
  if x = y then .inr ⟨⟩ else .inl ⟨⟩

private theorem fallbackEval (cd : CallData) :
    fallback.evalFreeIn V ops (Thin.keep (Thin.skip Thin.nil) : Thin [Bit] [Bit,T]) ⟨trivial,trivial⟩ (inputs cd) =
      .pure (.inl (if i cd = k cd then flag (i cd) (j cd) else .inr ⟨⟩)) := by
  let answer := fun b : Val V Bit => Free.pure (C := Eff L.Base L.Eff V) (.inl b : ExitVal V [Bit,T])
  change Sum.elim (fun _ => answer (.inr ⟨⟩))
    (fun _ => answer (flag (wrap256 (i cd)) (wrap256 (j cd))))
    (flag (wrap256 (i cd)) (wrap256 (k cd))) = _
  unfold i j k
  rw [wrap256_idempotent, wrap256_idempotent, wrap256_idempotent]
  unfold flag
  by_cases same : wrap256 (cd.word 0) = wrap256 (cd.word 64)
  · rw [if_pos same, if_pos same]
    rfl
  · rw [if_neg same, if_neg same]
    rfl

theorem evalGuarded (cd : CallData) :
    eval guarded cd =
      if i cd = k cd ∧ i cd ≠ j cd then eval eliminated cd else eval original cd := by
  let branch := fun b : Val V Bit =>
    Sum.elim (fun _ => eval eliminated cd) (fun _ => eval original cd) b
  change resume (Model.free L V ops) (fallback.evalFreeIn V ops (Thin.keep (Thin.skip Thin.nil) : Thin [Bit] [Bit,T]) ⟨trivial,trivial⟩ (inputs cd))
    branch = _
  rw [fallbackEval]
  unfold flag
  by_cases overwrite : i cd = k cd
  · rw [if_pos overwrite]
    by_cases aliasing : i cd = j cd
    · rw [if_pos aliasing,if_neg (fun h => h.2 aliasing)]
      rfl
    · rw [if_neg aliasing,if_pos ⟨overwrite,aliasing⟩]
      rfl
  · rw [if_neg overwrite,if_neg (fun h => overwrite h.1)]
    rfl

def allTests : Contextual.Tests Term (Unit ⊕ (Nat × Option Nat)) :=
  .ofEq (CallData × Mem × Nat) fun t d => observe t.2.2 (machine.run (eval d t.1) t.2.1)

/-- Applies to all calldata and all initial heaps, including ownership faults. -/
def guardedCandidate : Candidate allTests original :=
  ⟨guarded, by
    rintro ⟨cd, s, slot⟩
    change observe slot (machine.run (eval original cd) s) = observe slot (machine.run (eval guarded cd) s)
    rw [evalGuarded]
    split
    · rename_i ok
      exact (exactNeed cd).mp ((aliasCriterion cd).mpr ok) s slot
    · rfl⟩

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
def requirement : DepPoly ((Eff L.Base L.Eff V).runtime Mem Unit) where
  Pre req := PLift (machine req ≠ .inl ())
  Post req _ out := PLift (machine req = out)

abbrev permitsCalls := requirement.frame (fun _ => PUnit.{1})

def callEvidence : Evidence permitsCalls machine :=
  Evidence.frame _ machineLocal (fun _ h _ failed _ => (h.down failed.down).elim)
    (fun _ _ => ⟨rfl⟩)

private def extendDelivered {Q : Unit ⊕ Nat → Type} (noStop : Q (.inl ()) → False)
    {small big : Out} {f : Mem} (h : Q (reply small)) (ext : LocalAt (fun _ => Unit) f small big) :
    Q (reply big) := by
  cases small with
  | inl => exact (noStop h).elim
  | inr r => rw [ext.down.eq]; exact h

/-- The graph postcondition fixes the sent part of each reply. At the
continuation, locality extends the remaining successful computation over
the retained part without changing its receipt. -/
private def permitTree {Q : Unit ⊕ Nat → Type} (noStop : Q (.inl ()) → False) :
    (d : Free (Eff L.Base L.Eff V) (ExitVal V [T])) → (s : Mem) →
    Q (reply (machine.run d s)) → FreeDep permitsCalls (fun r => Q (reply r)) (d.thread s)
  | .pure _, _, h => .pure h
  | .request op k, s, h => by
    change Q (reply ((Free.resume k (machine (op,s))).run machine)) at h
    have enabled : machine (op,s) ≠ .inl () := by
      intro bad
      rw [bad] at h
      exact (noStop h).elim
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
      exact permitTree noStop (k pair.1) pair.2 (extendDelivered noStop h (machineLocal.run _ sep))

/-- The unconditional guard only requires the winning tree to finish. -/
def completed (d : Term) (cd : CallData) (s : Mem)
    (ok : machine.run (eval d cd) s ≠ .inl ()) :
    Command.Verify ops permitsCalls true (fun r => PLift (reply r ≠ .inl ()))
      d.term.val (d.thin.select (inputs cd)) s :=
  Command.Verify.ofFreeDep ops _ d.term.property _ _
    (permitTree (Q := fun z => PLift (z ≠ .inl ())) (fun h => h.down rfl) (eval d cd) s
      ⟨by cases h : machine.run (eval d cd) s with
          | inl => exact (ok h).elim
          | inr => intro bad; cases bad⟩)

/-- Verify the exact winning command and its routed operands. -/
def certificate (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    Command.Verify ops permitsCalls true (Delivered a) c.term.val.term.val
      (c.term.val.thin.select (inputs x.cd)) x.sent :=
  Command.Verify.ofFreeDep ops _ c.term.val.term.property _ _
    (permitTree (Q := spec.Post x a) Empty.elim (eval c.term.val x.cd) x.sent
      (Eq.rec (motive := fun out _ => Delivered a out)
        (show Delivered a (.inr (success c x a).val) from winning c x a) (success c x a).property.symm))

/-- The same provider specification discharges every invocation on the whole heap. -/
def framedCertificate (c : Candidate tests baseline) (x : Input) (a : Admission x) :
    Command.Verify ops permitsCalls true (Framed (Delivered a) x.frame) c.term.val.term.val
      (c.term.val.thin.select (inputs x.cd)) x.whole :=
  (certificate c x a).frameIn x.split

end Sonatina.Examples.Storage
