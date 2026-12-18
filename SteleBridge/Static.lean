import SteleBridge.Mode
import SonatinaExamples.Stele.Link

/-!
# Static scalar execution

One monitored program runs with a fixed frame permission. In a static frame the
provider stops at the first store or event. The compiled code still contains
the corresponding SSTORE, TSTORE or LOG0. Monitoring supplies a read-only
prefix and exhibits the pending machine step, even for
an attempted write of the current value followed by an infinite loop.
Mutable execution uses the same assembled fragment and permits the write.
-/

set_option autoImplicit false
namespace SteleBridge.Static
open Prelude Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele

def allowed (write : Bool) : Access → Prop
  | .sload _ | .tload _ | .selfbalance => True
  | .sstore _ | .log | .tstore _ => write = true

def input (cd : CallData) (st tr : Storage) (r : Bool) : State :=
  { fields := callFields cd, store := st, reads := fun _ => r, writes := fun _ => r
    hash := hashPair cd, logs := true
    aux := { enabled := true, read := envData cd, transient := tr, imm := cd.imm, present := cd.present } }

def runtime : Runtime L Frame Bool where
  machine := monitor
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev _ _ := ⟨⟩
  Refines s cd w := refines s.2 cd w ∧ s.2.aux.enabled = true
  Change s t w dst := s.1 = t.1 ∧ ∀ j, 64 ≤ j → dst.memory j = w.memory j
  Reverts flag data := flag = false ∧ data = []
  Allowed s := allowed s.1
  allowedMono := by
    intro s t a b same q h
    rw [same.1]
    exact h
  refl := ⟨rfl,fun _ _ => rfl⟩
  trans x y := ⟨x.1.trans y.1,fun j h => (y.2 j h).trans (x.2 j h)⟩

private def fields : EffectCompiler
    (runtime.restrict (P₁ := (CallEnv.sig ()).Pure) (E₁ := CallEnv ()) Sum.inl) :=
  compileCallEnv _ (by
    intro req s cd w ref
    change Sum.inr (CallEnv.read (V := Lower.V) s.2.fields req.op req.arg,s) = _
    rw [ref.1.1])
    (by intro _ _ _ _ bad; cases bad)

/-- Recognized at the exact step the external interpreter would check
permissions, before modifying the frame. -/
private theorem first {h : Nat} :
    Detects runtime (· = true) (.inr (.inl .store)) h (.sstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .sstore
  refine ⟨0,_,⟨pc+1,l,{w with storage := if cd.present then Machine.store w.storage k x else w.storage}⟩,.refl _,?_,.inl ⟨wrap256 k,?_⟩⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem firstTransient {h : Nat} :
    Detects runtime (· = true) (.inr (.inr (.extra .tstore))) h (.tstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .tstore
  let tr := if cd.present then Machine.store w.transient k x else w.transient
  refine ⟨0,_,⟨pc+1,l,{w with transient := tr}⟩,.refl _,?_,.inr (.inr ⟨wrap256 k,?_⟩)⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem firstLog {h : Nat} :
    Detects runtime (· = true) (.inr (.inr .log)) h (eventCode h) := by
  rintro cd _ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨_,push₁,rest⟩ := p.before
  obtain ⟨k,push₂,emit⟩ := rest.before
  obtain ⟨atPc,_,limit⟩ := emit.op (.log _)
  have go := (Runs.push0 (s := l) (cd := cd) rfl w push₁).trans
    (Runs.push0 (s := 0::l) rfl w push₂)
  refine AtForbidden.before (go.mono (fun _ h => h.elim)) ?_
  refine ⟨0,_,⟨k+1,l,eventWorld w⟩,.refl _,?_,.inr (.inl ?_)⟩
  · change Machine.step cd code ⟨k,0::0::l,w⟩ = _
    change l.length + 2 ≤ 1024 at limit
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨k,0::0::l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem returning {L : Sig.{0,0,0}} {runtime : Runtime L Frame Bool}
    {A B : Sequent.Ty L.Base} {h : Nat} {op : L.Eff A B}
    (reply : Lower.Reply runtime h op)
    (no : ∀ s x e, runtime.machine (⟨op,x⟩,s) = .inl e → False) :
    reply.detects (· = true) := by
  cases reply <;> intro cd x s e w pre eq <;> exact (no _ _ _ eq).elim

private def observers : Observers runtime (· = true) := by
  intro A B op h
  cases op with
  | inl op =>
    refine (fields op h).map fun p => ⟨Reply.inject runtime Sum.inl p.reply,?_⟩
    exact returning _ (fun _ _ _ eq => by cases eq)
  | inr op => cases op with
    | inl op => cases op with
      | load =>
        refine some ⟨.returning .sload (some 2100) ?_ ?_,?_⟩
        · intro cd x s y t w pre eq ref
          cases eq
          refine ⟨w,ref,runtime.refl,?_⟩
          intro l hl
          change RunsWith _ cd _ (x :: l) w (wrap256 (s.2.store (wrap256 x)) :: l) w _
          rw [ref.1.2.1]
          exact RunsWith.sload hl w trivial
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | store =>
        refine some ⟨.returning .sstore (some 22100) ?_ ?_,?_⟩
        · rintro cd ⟨k,x⟩ ⟨_|_,s⟩ y t w pre eq ref <;> cases eq
          refine ⟨{w with storage := if cd.present then Machine.store w.storage k x else w.storage},
            ⟨⟨ref.1.1,?_,ref.1.2.2⟩,ref.2⟩,⟨rfl,fun _ _ => rfl⟩,fun _ hl => RunsWith.sstore hl w (rfl : true = true)⟩
          change (if s.aux.present then Machine.store s.store k x else s.store) =
            if cd.present then Machine.store w.storage k x else w.storage
          have hs : s.store = w.storage := ref.1.2.1
          have hp : s.aux.present = cd.present := ref.1.2.2.2.1
          rw [hs,hp]
        · rintro x ⟨_|_,s⟩ e data eq clean <;> cases eq
          cases clean.1
        · exact first (h := h)
    | inr op => cases op with
      | revert =>
        refine some ⟨.emptyRevert (fun _ _ h => h.2),?_⟩
        intro cd x s e w pre eq mark
        cases eq
        cases mark
      | hash =>
        refine some ⟨.returning (hashCode h) (some 73) ?_ ?_,?_⟩
        · rintro cd ⟨key,base⟩ s y t w _ eq ref
          cases eq
          refine ⟨hashed w key base,ref,⟨rfl,hashScratch w key base⟩,?_⟩
          intro l hl
          change RunsWith _ cd _ (key :: base :: l) w (s.2.hash key base :: l) _ _
          rw [ref.1.2.2.1]
          exact hashRun w key base l hl
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | extra f => cases f with
        | tstore =>
          refine some ⟨.returning .tstore (some 100) ?_ ?_,?_⟩
          · rintro cd ⟨k,x⟩ ⟨_|_,s⟩ y t w pre eq ref <;> cases eq
            refine ⟨{w with transient := if cd.present then Machine.store w.transient k x else w.transient},
              ⟨⟨ref.1.1,ref.1.2.1,ref.1.2.2.1,ref.1.2.2.2.1,fun _ => ?_⟩,ref.2⟩,
              ⟨rfl,fun _ _ => rfl⟩,fun _ hl => RunsWith.tstore hl w (rfl : true = true)⟩
            have aux := ref.1.2.2.2.2 ref.2
            refine ⟨aux.1,?_,aux.2.2⟩
            change (if s.aux.present then Machine.store s.aux.transient k x else s.aux.transient) =
              if cd.present then Machine.store w.transient k x else w.transient
            have ht : s.aux.transient = w.transient := aux.2.1
            have hp : s.aux.present = cd.present := ref.1.2.2.2.1
            rw [ht,hp]
          · rintro x ⟨_|_,s⟩ e data eq clean <;> cases eq
            cases clean.1
          · exact firstTransient
        | tload =>
          refine some ⟨.returning .tload (some 100) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            change RunsWith _ cd _ (x :: l) w (wrap256 (s.2.aux.transient (wrap256 x)) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2).2.1]
            exact RunsWith.tload hl w trivial
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | env field =>
          refine some ⟨.returning (readCode h field) (some (readGas field)) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            change RunsWith _ cd _ l w (wrap256 (s.2.aux.read field) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2).1]
            exact envRun h field cd w _ trivial l hl
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | bitNot =>
          refine some ⟨.returning (.plain .not) (some 3) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            change Sum.inr (α := Bool) ((Scalar.lnot (Scalar.ofNat x)).val,s) = Sum.inr (y,t) at eq
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            subst h
            apply Runs.withWorld
            refine Runs.plain .not ?_ ?_ ?_ <;> rfl
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | binary op =>
          refine some ⟨.returning (mathCode h op) (mathGas op) ?_ ?_,?_⟩
          · rintro cd ⟨x,y⟩ s z t w pre eq ref
            cases eq
            exact ⟨w,ref,runtime.refl,mathRun h op x y cd w _⟩
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | immutable name =>
          refine some ⟨.returning (.pushSymbol name) (some 3) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            change RunsWith _ cd _ l w (wrap256 (s.2.aux.imm name) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2).2.2]
            exact Runs.withWorld (Runs.pushSymbol name hl) w
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
      | log =>
        refine some ⟨.returning (eventCode h) (some 379) ?_ ?_,?_⟩
        · rintro cd x ⟨_|_,s⟩ y t w _ eq ref <;> cases eq
          exact ⟨eventWorld w,ref,⟨rfl,fun _ _ => rfl⟩,fun _ hs => eventRun w hs (rfl : true = true)⟩
        · rintro x ⟨_|_,s⟩ e data eq clean <;> cases eq
          cases clean.1
        · exact firstLog (h := h)

abbrev Term := Command L [Pair] []
abbrev Program (d : Term) :=
  Monitored.{0,0,0,0,0,0} runtime ops .empty d encodePair (· = true)

/-- Each effect reply certifies ordinary execution and detection of the
first forbidden access, so assembly produces a single two-mode artifact. -/
def target : Typed.Driver.Target Term (Option Nat) where
  Lowered := Program
  lower d := compileWatching pureCode observers widthPC .empty d mixedReturn
  fragment p := p.fragment
  gas p := p.gas

abbrev Out := Relational.Out State Bool (ExitVal Lower.V [Pair])

end SteleBridge.Static
