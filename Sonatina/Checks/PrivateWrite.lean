import Sonatina.Analysis.PrivateWrite
import Sonatina.Sequent.Heap
import Sonatina.Dialects.Abort
import Sonatina.Dialects.Compose

/-! Runtime operands, observable successors and retained cells. -/

set_option autoImplicit false
namespace Sonatina.Checks.PrivateWrite
open Prelude Container Sequent Sequent.PrivateWrite

private abbrev Mem := Heap Nat Cell

private def scan : Recognizer HeapSig HeapVal Cell
  | _, HeapEff.store (A := A) => some (fun x => (x.1, ⟨A,x.2⟩))
  | _, HeapEff.publish => none

private abbrev heap : Lowering scan where
  Result X := X × List Cell
  run t := lowerRequests t []
  store op decode h _ x k := by
    cases op with
    | store => cases h; rfl
    | publish => cases h

private abbrev bit := Ty.sum (Base := Unit) .one .one
private abbrev exits := [Ty.one (Base := Unit)]
private def low : Producer HeapSig bit [] := .inl .unit
private def high : Producer HeapSig bit [] := .inr .unit
private def old : Cell := ⟨bit, Sum.inl ()⟩
private def held : Cell := ⟨.one, ()⟩

private def entry {Γ : Ctx Unit} (ρ : Env HeapVal Γ) : Input HeapVal Cell Γ :=
  let frame : Mem := PMap.single 1 held
  { env := ρ, sent := PMap.single 0 old, frame, whole := frame.set 0 old
    split := PMap.singleSep (A := fun _ : Nat => Cell) 0 old frame rfl }

private abbrev Snapshot (Δ : Ctx Unit) :=
  Unit ⊕ ((ExitVal HeapVal Δ × List Cell) × Option Cell × Option Cell)

private def view {Δ : Ctx Unit} : Out heap Δ → Snapshot Δ
  | .inl _ => .inl ()
  | .inr (a, t) => .inr (a, t 0, t 1)

private theorem ext {Δ : Ctx Unit} : Extensional (view (Δ := Δ)) := by
  intro v s t e
  change Sum.inr (v, s 0, s 1) = (Sum.inr (v, t 0, t 1) : Snapshot Δ)
  rw [e 0, e 1]

private def result (v : Val HeapVal bit) : Snapshot exits :=
  .inr ((Sum.inl (), []), some ⟨bit, v⟩, some held)

set_option backward.match.sparseCases false in
/-- Count up to two leading stores. -/
private def price {Γ Δ : Ctx Unit} (d : Code HeapSig Γ Δ) : Nat :=
  match d.term.val with
  | .perform HeapEff.store _ _ (.drop (.perform HeapEff.store _ _ _)) => 2
  | .perform HeapEff.store _ _ _ => 1
  | _ => 0

private def closed : Program heap HeapPure.eval exits (entry (Γ := [])) :=
  ⟨.full ⟨.perform HeapEff.store (.pair (.key 0) .nil high) .nil
    (.drop (.perform HeapEff.store (.pair (.key 0) .nil low) .nil .covar)), trivial⟩,
    by intro ρ h; cases h⟩

private def closedSite := (find scan HeapPure.eval closed.val).get (by rfl)

private theorem closedOK : obligation heap entry view (find scan HeapPure.eval closed.val) :=
  Site.byOverwrite (p := closed) closedSite ext (fun _ => ⟨rfl, rfl⟩)

theorem constants :
    let found := find scan HeapPure.eval closed.val
    price (select heap entry view closed found (some (.isTrue closedOK)) price).winner.term.val = 1 ∧
    (select heap entry view closed found none price).winner.term.val = closed.val := ⟨rfl, rfl⟩

private abbrev args := [Key, bit, bit]
private abbrev Values := Val HeapVal bit × Val HeapVal bit

private def inputs (i : Nat) (v : Values) : Input HeapVal Cell args :=
  let frame : Mem := PMap.single (i+1) held
  { env := ⟨i, v.1, v.2, ⟨⟩⟩, sent := PMap.single i old, frame, whole := frame.set i old
    split := PMap.singleSep (A := fun _ : Nat => Cell) i old frame
      (PMap.single_other (A := fun _ : Nat => Cell) (Nat.ne_of_lt (Nat.lt_succ_self i)) held) }

private def lastStore : Command HeapSig [Key, bit] exits :=
  .perform HeapEff.store (.pair .var (.left (.right .nil)) .var)
    (.left (.left .nil)) .covar

private def runtime : Code HeapSig args exits :=
  .full ⟨.perform HeapEff.store (.pair .var (.left (.right .nil)) .var)
    (.both (.left (.right .nil))) (.drop lastStore), trivial⟩

private def surviving : Code HeapSig args exits :=
  ⟨[Key, bit], .keep (.skip (.keep .nil)), lastStore, trivial⟩

/-- The caller skips one ambient input. The first store alone uses the first
payload. Its key stays live because the handler needs it for the final store. -/
theorem keptByHandler :
    let d : Code HeapSig (bit :: args) exits :=
      ⟨args, .skip (.keep (.keep (.keep .nil))),
        .join (.perform HeapEff.store (.pair .var (.left (.right .nil)) .var)
          (.left (.left .nil)) .covar) (.both (.left (.right .nil)))
          (.right .nil) (.drop lastStore), trivial, trivial⟩
    ((find scan HeapPure.eval d).get (by rfl)).replacement =
      ⟨[Key, bit], .skip (.keep (.skip (.keep .nil))),
        .join (.cut .unit .nil .covar) (.right (.right .nil)) (.right .nil) (.drop lastStore), trivial, trivial⟩ := rfl

private def observe (i : Nat) : Out heap exits → Snapshot exits
  | .inl _ => .inl ()
  | .inr (a, t) => .inr (a, t i, t (i+1))

private def ret : ExitVal HeapVal exits × List Cell := (Sum.inl (), [])

private theorem single (i : Nat) (v : Values) (t : Mem) {x : Cell} (h : t i = some x) :
    Heap.machine.run (surviving.lower (inputs i v).env) t = .inr (ret, t.set i ⟨bit, v.2⟩) := by
  change Heap.afterStore (fun _ => .pure ret) (t i) (t.set i ⟨bit, v.2⟩) = _
  rw [h]
  rfl

private def program (i : Nat) : Program heap HeapPure.eval exits (inputs i) :=
  ⟨runtime, by
    intro v bad
    let a := inputs i v
    change Heap.afterStore (fun _ => surviving.lower a.env) (a.sent i)
      (a.sent.set i ⟨bit, v.1⟩) = .inl () at bad
    have h : a.sent i = some old := PMap.single_same (A := fun _ : Nat => Cell) i old
    rw [h] at bad
    exact nomatch bad.symm.trans (single i v _ (PMap.set_same a.sent i ⟨bit, v.1⟩))⟩

private def runtimeSite := (find scan HeapPure.eval runtime).get (by rfl)

private theorem accepted (i : Nat) : obligation heap (inputs i) (observe i) (find scan HeapPure.eval (program i).val) := by
  have e : Extensional (observe i) := by
    intro x s t eq
    change Sum.inr (x, s i, s (i+1)) = (Sum.inr (x, t i, t (i+1)) : Snapshot exits)
    rw [eq i, eq (i+1)]
  exact Site.byOverwrite (p := program i) runtimeSite e (fun _ => ⟨rfl, rfl⟩)

private def pool (i : Nat) := alternatives heap (inputs i) (observe i) (program i) (find scan HeapPure.eval runtime)
  (some (.isTrue (accepted i)))

private def winner (i : Nat) (cost : Code HeapSig args exits → Nat) :=
  (Candidate.choose (fun c => cost c.val) (pool i)).winner

theorem eliminates (i : Nat) : (winner i price).term.val = surviving ∧
    (winner i (fun _ => 0)).term.val = runtime := ⟨rfl, rfl⟩

private theorem source (i : Nat) (v : Values) :
    (tests heap HeapPure.eval (inputs i) (observe i)).observe v (program i) = result v.2 := by
  have h := (winner i price).correct v
  refine h.trans ?_
  let x := inputs i v
  change observe i (Heap.machine.run (surviving.lower x.env) x.whole) = _
  erw [single i v x.whole (PMap.set_same x.frame i old)]
  change Sum.inr (ret, x.whole.set i ⟨bit, v.2⟩ i,
    x.whole.set i ⟨bit, v.2⟩ (i+1)) = (result v.2)
  have ne := Nat.succ_ne_self i
  rw [PMap.set_same, PMap.set_other x.whole ne]
  have kept : x.whole (i+1) = some held :=
    (PMap.set_other x.frame ne old).trans (PMap.single_same (A := fun _ : Nat => Cell) _ _)
  rw [kept]
  rfl

theorem selected (i : Nat) (cost : Code HeapSig args exits → Nat) (v : Values) :
    let x := inputs i v
    observe i (Heap.machine.run ((winner i cost).term.val.lower x.env) x.whole) = result v.2 :=
  ((winner i cost).correct v).symm.trans (source i v)

def selectedFrame (i : Nat) (cost : Code HeapSig args exits → Nat) (v : Values) :=
  rejoin (winner i cost).term v

theorem nonempty (i : Nat) (v : Values) : (inputs i v).frame (i+1) = some held :=
  PMap.single_same (A := fun _ : Nat => Cell) _ _

private def Receipt (v : Values) (r : Snapshot exits) := {n : Nat // r = result v.2 ∧ 0 < n}

private theorem tag {v : Values} {r s : Snapshot exits} (x : Receipt v r) (e : r = s) :
    (Eq.rec (motive := fun z _ => Receipt v z) x e).val = x.val := by
  cases e
  rfl

theorem recorded (i : Nat) (cost : Code HeapSig args exits → Nat) (v : Values) (n : Nat) :
    ((verifySelected cost (pool i) v (Receipt v) ⟨n+1, source i v, Nat.zero_lt_succ n⟩).run
      (FixedProvider.actual (Heap.outside (inputs i v).frame) Heap.machine)).val = n+1 := by
  rw [runSelected cost (pool i) v (Receipt v) ⟨n+1, source i v, Nat.zero_lt_succ n⟩]
  exact tag _ _

namespace Dynamic

private abbrev keys := [Key, Key, Key]
private abbrev reply := Ty.sum bit .one
private abbrev finish := [reply]
private def fresh : Cell := ⟨bit, Sum.inr ()⟩

-- Every address initially holds the low tag. The observer records the
-- loaded tag and the final contents of the first address.
private def initial : Mem := fun _ => some old

private def sample (i j k : Nat) (_ : Unit) : Input HeapVal Cell keys :=
  ⟨⟨i, j, k, ⟨⟩⟩, initial, PRSA.unit, initial, PRSA.idRight initial⟩

private def observe (i : Nat) : Out heap finish → Unit ⊕ (Val HeapVal reply × Option Cell)
  | .inl _ => .inl ()
  | .inr ((z, _), t) => .inr (z.get, t i)

private def after : Command HeapSig [Key, Key] finish :=
  .perform (HeapEff.load bit) .var (.left (.right .nil)) (.muTilde
    (.perform HeapEff.store (.pair .var (.left .nil) low) (.right (.left .nil))
      (.drop (.cut .var (.left .nil) .covar))))

private def code : Code HeapSig keys finish :=
  .full ⟨.perform HeapEff.store (.pair .var (.left .nil) high) (.left (.right (.right .nil))) (.drop after), trivial⟩

private def site := (find scan HeapPure.eval code).get (by rfl)

private def answer (v : Cell) : ExitVal HeapVal finish × List Cell :=
  (Sum.inl (Cell.read bit v), [])

private theorem residual (i j k : Nat) (t : Mem) {x y : Cell}
    (load : t j = some x) (store : t k = some y) :
    Heap.machine.run (site.replacement.lower (sample i j k ()).env) t =
      .inr (answer x, t.set k old) := by
  change Heap.afterLoad (fun v => .request (.store k old) (fun _ => .pure (answer v))) (t j) t = _
  rw [load]
  change Heap.afterStore (fun _ => .pure (answer x)) (t k) (t.set k old) = _
  rw [store]
  rfl

private def cell (i j : Nat) := if j = i then fresh else old

private theorem lookup (i j : Nat) : initial.set i fresh j = some (cell i j) := by
  change _ = some (if j = i then fresh else old)
  by_cases h : j = i
  · rw [if_pos h, h, PMap.set_same]
  · rw [if_neg h]
    exact PMap.set_other _ h _

private theorem original (i j k : Nat) :
    Heap.machine.run (code.lower (sample i j k ()).env) initial =
      .inr (answer (cell i j), (initial.set i fresh).set k old) := by
  change Heap.machine.run (heap.eval HeapPure.eval code (sample i j k ()).env) initial = _
  rw [site.lower heap]
  exact residual i j k _ (lookup i j) (lookup i k)

private def program (i j k : Nat) : Program heap HeapPure.eval finish (sample i j k) :=
  ⟨code, fun _ err => nomatch err.symm.trans (original i j k)⟩

/-- The exact alias criterion depends on the observer and initial heap.
The final cell forces an overwrite and the returned load forces separation. -/
theorem aliasCriterion (i j k : Nat) :
    site.Need heap (sample i j k) (observe i) ↔ i = k ∧ i ≠ j := by
  constructor
  · intro ok
    have h := ((site.exactNeed heap _ _).mp ok).2 ()
    change observe i (Heap.machine.run (code.lower (sample i j k ()).env) initial) =
      observe i (Heap.machine.run (site.replacement.lower (sample i j k ()).env) initial) at h
    erw [original, residual i j k initial (x := old) (y := old) rfl rfl] at h
    have e := Sum.inr.inj h
    constructor
    · by_cases same : i = k
      · exact same
      · have bad : (initial.set i fresh).set k old i = initial.set k old i := congrArg Prod.snd e
        rw [PMap.set_other _ same, PMap.set_other _ same, PMap.set_same] at bad
        cases bad
    · intro same
      subst j
      have bad : Cell.read bit (cell i i) = Cell.read bit old := congrArg Prod.fst e
      unfold cell at bad
      rw [if_pos rfl] at bad
      cases bad
  · rintro ⟨rfl, ne⟩
    apply site.byOverwrite (p := program _ _ _)
    · intro z t u eq
      exact congrArg (fun x => Sum.inr (z.1.get, x)) (eq _)
    · intro _
      exact ⟨⟨ne, fun _ _ => rfl⟩, ⟨ne, fun _ _ => rfl⟩⟩

/-- A caller can decide the obligation heap with just two address comparisons. -/
private def decision (i j k : Nat) :
    Decidable (obligation heap (sample i j k) (observe i) (find scan HeapPure.eval code)) :=
  if h : i = k ∧ i ≠ j then .isTrue ((aliasCriterion i j k).mpr h)
  else .isFalse (fun ok => h ((aliasCriterion i j k).mp ok))

private def optimize (i j k : Nat) (cost : Code HeapSig keys finish → Nat) :=
  (select heap (sample i j k) (observe i) (program i j k) (find scan HeapPure.eval code)
    (some (decision i j k)) cost).winner.term.val

theorem throughLoad (i j : Nat) (ne : i ≠ j) : optimize i j i price = site.replacement := by
  unfold optimize decision
  rw [dif_pos (And.intro rfl ne)]
  rfl

theorem aliasRejected (i : Nat) (cost : Code HeapSig keys finish → Nat) :
    ¬ site.Need heap (sample i i i) (observe i) ∧ optimize i i i cost = code := by
  refine ⟨fun h => ((aliasCriterion i i i).mp h).2 rfl, ?_⟩
  unfold optimize decision
  rw [dif_neg (fun h => h.2 rfl)]
  rfl

theorem differentKeys (i j k : Nat) (ne : i ≠ k)
    (cost : Code HeapSig keys finish → Nat) :
    ¬ site.Need heap (sample i j k) (observe i) ∧ optimize i j k cost = code := by
  refine ⟨fun h => ne ((aliasCriterion i j k).mp h).1, ?_⟩
  unfold optimize decision
  rw [dif_neg (fun h => ne h.1)]
  rfl


/-- With the same aliased load, retaining only the first cell suffices.
The candidate is safe on the sent heap and changes an unobserved answer. -/
private def finalCell (i : Nat) (r : Out heap finish) := (observe i r).map id Prod.snd

private theorem weaker (i : Nat) : site.Need heap (sample i i i) (finalCell i) := by
  apply (site.exactNeed heap _ _).mpr
  constructor
  · intro _ bad
    exact nomatch bad.symm.trans (residual i i i initial (x := old) (y := old) rfl rfl)
  · intro _
    change finalCell i (Heap.machine.run (code.lower (sample i i i ()).env) initial) =
      finalCell i (Heap.machine.run (site.replacement.lower (sample i i i ()).env) initial)
    erw [original, residual i i i initial (x := old) (y := old) rfl rfl]
    change Sum.inr ((initial.set i fresh).set i old i) =
      (Sum.inr (initial.set i old i) : Unit ⊕ Option Cell)
    rw [PMap.set_same, PMap.set_same]

theorem weakerObserver (i : Nat) :
    (select heap (sample i i i) (finalCell i) (program i i i) (find scan HeapPure.eval code)
      (some (.isTrue (weaker i))) price).winner.term.val = site.replacement := rfl

end Dynamic


namespace Branch

private def arm (value : Producer HeapSig bit []) : Consumer HeapSig .one [] exits :=
  .drop (.perform HeapEff.store (.pair (.key 0) .nil value) .nil .covar)

private def handler : Consumer HeapSig .one [bit] exits :=
  .drop (.cut .var (.left .nil) (.caseSum (arm low) .nil (.both .nil) (arm high)))

private def chooseExit (halt : Bool) : Command HeapSig [] [.one,.one] :=
  .cut (bitFlag halt) .nil (.caseSum .covar .nil (.left (.right .nil)) .covar)
where
  bitFlag (x : Bool) : Producer HeapSig bit [] := if x then high else low

private def program (halt : Bool) : Program heap HeapPure.eval exits (entry (Γ := [bit])) :=
  ⟨.full ⟨.join (.perform HeapEff.store (.pair (.key 0) .nil high) .nil
      (.drop (chooseExit halt))) (.right .nil) (.both .nil) handler, ⟨⟨trivial,trivial⟩, trivial, trivial⟩⟩, by
    rintro ⟨x, _⟩ bad
    cases halt <;> cases x <;> cases bad⟩

private def site (halt : Bool) := (find scan HeapPure.eval (program halt).val).get (by rfl)

private theorem both : (site false).DisjointOverwrite heap entry := by
  rintro ⟨x, _⟩
  cases x <;> exact ⟨rfl, rfl⟩

/-- Both arms overwrite the same key. The winning join retains the handler. -/
theorem overwrite :
    let p := program false
    let ok := (site false).byOverwrite (p := p) ext both
    (select heap entry view p (find scan HeapPure.eval p.val) (some (.isTrue ok))
      (fun d => (find scan HeapPure.eval d).isSome.toNat)).winner.term.val =
        .full ⟨.join (chooseExit false) (.right .nil) (.both .nil) handler, ⟨⟨trivial,trivial⟩, trivial, trivial⟩⟩ := rfl

/-- The replacement still uses the flag to choose the final tag. -/
theorem routes (x : Val HeapVal bit) :
    let t := entry (Γ := [bit]) ⟨x, ⟨⟩⟩
    view (Heap.machine.run ((site false).replacement.lower t.env) t.whole) = result x := by
  cases x <;> rfl

/-- Taking the outer exit skips both overwrites. -/
theorem bypass : ¬ (site true).Need heap entry view :=
  fun h => nomatch h.2 ⟨Sum.inl (), ⟨⟩⟩

theorem earlyExit (cost : Code HeapSig [bit] exits → Nat) :
    let p := program true
    (select heap entry view p (find scan HeapPure.eval p.val) (some (.isFalse bypass)) cost).winner.term.val = p.val :=
  rfl

end Branch

private def writeThen {Δ : Ctx Unit} (k : Command HeapSig [] Δ) (hk : k.isAcyclic) : Code HeapSig [] Δ :=
  .full ⟨.perform HeapEff.store (.pair (.key 0) .nil high) .nil (.drop k), hk⟩

private def overwriteLow : Command HeapSig [] exits :=
  .perform HeapEff.store (.pair (.key 0) .nil low) .nil .covar

private def readBack : Program heap HeapPure.eval [.sum bit .one] (entry (Γ := [])) :=
  ⟨writeThen (.perform (HeapEff.load bit) (.key 0) .nil (.muTilde
    (.perform HeapEff.store (.pair (.key 0) .nil low) (.right .nil)
      (.drop (.cut .var (.left .nil) .covar))))) trivial, by intro ρ h; cases h⟩

private def publish : Program heap HeapPure.eval exits (entry (Γ := [])) :=
  ⟨writeThen (.perform (HeapEff.load bit) (.key 0) .nil (.muTilde
    (.perform HeapEff.publish .var (.left .nil) (.drop overwriteLow)))) trivial, by intro ρ h; cases h⟩

private def Refused {Δ : Ctx Unit} (p : Program heap HeapPure.eval Δ (entry (Γ := []))) : Prop :=
  let found := find scan HeapPure.eval p.val
  ∃ bad : ¬ obligation heap entry view found,
    ∀ cost, (select heap entry view p found (some (.isFalse bad)) cost).winner.term.val = p.val

theorem readReturned : Refused readBack :=
  ⟨(fun h => nomatch h.2 ⟨⟩), fun _ => rfl⟩

theorem publication : Refused publish :=
  ⟨(fun h => nomatch h.2 ⟨⟩), fun _ => rfl⟩

private def snoop : Command HeapSig [] exits :=
  .perform (HeapEff.load .one) (.key 1) .nil (.drop overwriteLow)

private def restore : Command HeapSig [] exits :=
  .perform HeapEff.store (.pair (.key 1) .nil high) .nil
    (.drop (.perform HeapEff.store (.pair (.key 1) .nil .unit) .nil (.drop overwriteLow)))

/-- The first write guards the protected operation. Removing it makes the
low arm reachable, yet the observation on the whole heap stays unchanged. -/
private def guarded (bad : Command HeapSig [] exits) (hb : bad.isAcyclic) : Program heap HeapPure.eval exits (entry (Γ := [])) :=
  ⟨writeThen (.perform (HeapEff.load bit) (.key 0) .nil
    (.caseSum (.caseSum (.drop bad) .nil (.both .nil) (.drop overwriteLow)) .nil (.both .nil) (.drop overwriteLow))) ⟨⟨hb, trivial⟩, trivial⟩,
    by intro ρ h; cases h⟩

private def blocked (bad : Command HeapSig [] exits) (hb : bad.isAcyclic) : Prop :=
  let p := guarded bad hb
  let s := (find scan HeapPure.eval p.val).get (by rfl)
  let t := (entry (Γ := []) ⟨⟩).whole
  let run := s.replacement.lower ⟨⟩
  (∀ ρ, view (Heap.machine.run (p.val.lower ρ) t) =
      view (Heap.machine.run (s.replacement.lower ρ) t)) ∧
  (FreeDep (Heap.outside (entry (Γ := []) ⟨⟩).frame) (fun _ => Unit)
    (run.thread t) → False) ∧ Refused p

theorem retained : blocked snoop trivial ∧ blocked restore trivial := by
  constructor
  · refine ⟨fun _ => rfl, fun proof => ?_, ⟨fun h => h.1 ⟨⟩ rfl, fun _ => rfl⟩⟩
    exact nomatch (proof.parts.2 _ ⟨rfl⟩).parts.1.down
  · refine ⟨fun _ => rfl, fun proof => ?_, ⟨fun h => h.1 ⟨⟩ rfl, fun _ => rfl⟩⟩
    exact nomatch (proof.parts.2 _ ⟨rfl⟩).parts.1.down

namespace Composite

private abbrev S := Sig.sum (fun _ _ => Empty) (KVStorage () ()) (fun _ _ => Empty) Abort
private def ops : PureOp S HeapVal := fun op => Sum.elim Empty.elim Empty.elim op
private def probe : Recognizer S HeapVal Nat :=
  recognize (L := S) (V := HeapVal) (StoreCap.here.left Abort) id id

private def beforeAbort : Code S [Key, Key] [] :=
  .full ⟨.perform (.inl .store) (.pair .var (.left (.right .nil)) .var)
    (.left (.left .nil)) (.drop (.perform (.inr .revert) .unit .nil .absurd)), trivial⟩

/-- The left slice is recognized even when the suffix aborts. Permission
to delete the store still requires the observer and ownership checks. -/
theorem recognized :
    (find probe ops beforeAbort).map (·.replacement) =
      some ⟨[], .skip (.skip .nil), .perform (.inr .revert) .unit .nil .absurd, trivial⟩ := rfl

/-- Capture a rollback separately from an ownership fault. -/
private def translate {X : Type} : Free (Eff S.Base S.Eff HeapVal) X →
    Free (Heap.container Nat Nat) (Option X)
  | .pure x => .pure (some x)
  | .request ⟨.inl .load,x⟩ k => .request (.load x) fun v => translate (k v)
  | .request ⟨.inl .store,x⟩ k => .request (.store x.1 x.2) fun _ => translate (k ⟨⟩)
  | .request ⟨.inr .revert,_⟩ _ => .pure none

private def lowered : Lowering probe where
  Result := Option
  run := translate
  store op f h _ x k := by
    cases op with
    | inl o => cases o; cases h; rfl
    | inr o => cases o

private def state (s : Heap Nat Nat) (_ : Unit) : Input HeapVal Nat [Key,Key] :=
  ⟨⟨(0 : Nat),(1 : Nat),⟨⟩⟩,s,PRSA.unit,s,PRSA.idRight _⟩

private def outcome : Out lowered [] → Unit ⊕ Option (ExitVal HeapVal [])
  | .inl err => .inl err
  | .inr r => .inr r.1

/-- A rollback hides an owned store. It cannot hide a prior ownership fault. -/
theorem ownership :
    let site := (find probe ops beforeAbort).get (by decide +kernel)
    site.Need lowered (state (PMap.single 0 7)) outcome ∧
      ¬ site.Need lowered (state (fun _ => none)) outcome := by
  intro site
  exact ⟨⟨fun _ bad => (by cases bad), fun _ => rfl⟩,fun h => by cases h.2 ()⟩

end Composite

end Sonatina.Checks.PrivateWrite
