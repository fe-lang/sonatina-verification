import SteleBridge.Mode
import SonatinaExamples.Stele.Link

/-!
# Static scalar execution

Compile the same source with a provider that stops at its first store or event. The
target code still contains the real SSTORE or LOG0. Its monitored interpretation
supplies a read-only prefix and exhibits the pending machine step, even for
an attempted write of the current value followed by an infinite loop.
The check compares the entire opcode list with ordinary assembly.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Static
open Prelude Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele

def reads (r : Bool) : Access → Prop
  | .sload _ => r = true
  | .tload _ | .selfbalance => True
  | .sstore _ | .log | .tstore _ => False

def input (cd : CallData) (st tr : Storage) (r : Bool) : State :=
  { fields := callFields cd, store := st, reads := fun _ => r, writes := fun _ => r
    hash := hashPair cd, logs := true
    aux := { enabled := true, read := envData cd, transient := tr, imm := cd.imm, present := cd.present } }

def runtime (r : Bool) : Runtime L State Bool where
  machine := machine
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev _ _ := ⟨⟩
  Refines s cd w := refines s cd w ∧ s.aux.enabled = true
  Change _ _ w t := t.logs = w.logs ∧ ∀ j, 64 ≤ j → t.memory j = w.memory j
  Reverts flag data := flag = false ∧ data = []
  Allowed _ := reads r
  allowedMono _ _ h := h
  refl := ⟨rfl,fun _ _ => rfl⟩
  trans x y := ⟨y.1.trans x.1,fun j h => (y.2 j h).trans (x.2 j h)⟩

private def fields (r : Bool) : EffectCompiler
    ((runtime r).restrict (P₁ := (CallEnv.sig ()).Pure) (E₁ := CallEnv ()) Sum.inl) :=
  compileCallEnv _ (by
    intro req s cd w ref
    change Sum.inr (CallEnv.read (V := Lower.V) s.fields req.op req.arg,s) = _
    rw [ref.1.1])
    (by intro _ _ _ _ bad; cases bad)

/-- Recognized at the exact step the external interpreter would check
permissions, before modifying the frame. -/
private theorem first {r : Bool} {h : Nat} :
    Detects (runtime r) (· = true) (.inr (.inl .store)) h (.sstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .sstore
  refine ⟨0,_,⟨pc+1,l,{w with storage := if cd.present then Machine.store w.storage k x else w.storage}⟩,.refl _,?_,.inl ⟨wrap256 k,?_⟩⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem firstTransient {r : Bool} {h : Nat} :
    Detects (runtime r) (· = true) (.inr (.inr (.extra .tstore))) h (.tstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .tstore
  let tr := if cd.present then Machine.store w.transient k x else w.transient
  refine ⟨0,_,⟨pc+1,l,{w with transient := tr}⟩,.refl _,?_,.inr (.inr ⟨wrap256 k,?_⟩)⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem firstLog {r : Bool} {h : Nat} :
    Detects (runtime r) (· = true) (.inr (.inr .log)) h (eventCode h) := by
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

private theorem returning {L : Sig.{0,0,0}} {runtime : Runtime L State Bool}
    {A B : Sequent.Ty L.Base} {h : Nat} {op : L.Eff A B}
    (reply : Lower.Reply runtime h op)
    (no : ∀ s x e, runtime.machine (⟨op,x⟩,s) = .inl e → False) :
    reply.detects (· = true) := by
  cases reply <;> intro cd x s e w pre eq <;> exact (no _ _ _ eq).elim

private def observers (r : Bool) : Observers (runtime r) (· = true) := by
  intro A B op h
  cases op with
  | inl op =>
    refine (fields r op h).map fun p => ⟨Reply.inject (runtime r) Sum.inl p.reply,?_⟩
    exact returning _ (fun _ _ _ eq => by cases eq)
  | inr op => cases op with
    | inl op => cases op with
      | load =>
        by_cases hr : r = true
        case neg => exact none
        refine some ⟨.returning .sload (some 2100) ?_ ?_,?_⟩
        · intro cd x s y t w pre eq ref
          cases eq
          refine ⟨w,ref,(runtime r).refl,?_⟩
          intro l hl
          change RunsWith _ cd _ (x :: l) w (wrap256 (s.store (wrap256 x)) :: l) w _
          rw [ref.1.2.1]
          exact RunsWith.sload hl w hr
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | store =>
        refine some ⟨.returning .sstore (some 22100) ?_ ?_,?_⟩
        · intro cd x s y t w pre eq; cases eq
        · intro x s e data eq clean; cases eq; cases clean.1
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
          change RunsWith _ cd _ (key :: base :: l) w (s.hash key base :: l) _ _
          rw [ref.1.2.2.1]
          exact hashRun w key base l hl
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | extra f => cases f with
        | tstore =>
          refine some ⟨.returning .tstore (some 100) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq; cases eq
          · intro x s e data eq clean; cases eq; cases clean.1
          · exact firstTransient
        | tload =>
          refine some ⟨.returning .tload (some 100) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,(runtime r).refl,?_⟩
            intro l hl
            change RunsWith _ cd _ (x :: l) w (wrap256 (s.aux.transient (wrap256 x)) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2).2.1]
            exact RunsWith.tload hl w trivial
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | env field =>
          refine some ⟨.returning (readCode h field) (some (readGas field)) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,(runtime r).refl,?_⟩
            intro l hl
            change RunsWith _ cd _ l w (wrap256 (s.aux.read field) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2).1]
            exact envRun h field cd w _ trivial l hl
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | bitNot =>
          refine some ⟨.returning (.plain .not) (some 3) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            change Sum.inr (α := Bool) ((Scalar.lnot (Scalar.ofNat x)).val,s) = Sum.inr (y,t) at eq
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
            refine ⟨w,ref,(runtime r).refl,?_⟩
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
            exact ⟨w,ref,(runtime r).refl,mathRun h op x y cd w _⟩
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | immutable name =>
          refine some ⟨.returning (.pushSymbol name) (some 3) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,(runtime r).refl,?_⟩
            intro l hl
            change RunsWith _ cd _ l w (wrap256 (s.aux.imm name) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2).2.2]
            exact Runs.withWorld (Runs.pushSymbol name hl) w
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
      | log =>
        refine some ⟨.returning (eventCode h) (some 379) ?_ ?_,?_⟩
        · intro cd x s y t w pre eq; cases eq
        · intro x s e data eq clean; cases eq; cases clean.1
        · exact firstLog (h := h)

abbrev Term := Command L [Pair] []
abbrev Program (d : Term) (r : Bool) := Monitored.{0,0,0,0,0,0} (runtime r) ops .empty d encodePair (· = true)

def lower (d : Term) (r : Bool) : Checked (Program d r) :=
  compileWatching pureCode (observers r) widthPC .empty d mixedReturn

def checked (d : Term) (code : List Opcode) (r : Bool := true) : Bool :=
  match lower d r with
  | .error _ => false
  | .ok p => decide (assemble p.fragment = some code)

variable {r : Bool} {d : Term} {cd : CallData} {code : List Opcode} {st tr : Storage}

theorem assembled (ok : checked d code r = true) : ∃ p : Program d r, assemble p.fragment = some code := by
  unfold checked at ok
  split at ok
  · cases ok
  · exact ⟨_,of_decide_eq_true ok⟩

abbrev Out := Relational.Out State Bool (ExitVal Lower.V [Pair])

def Witness (r : Bool) (cd : CallData) (st tr : Storage) (code : List Opcode) : Out → Prop
  | .inl true => AtForbidden cd code (reads r) ⟨0,[],{World.entry st with transient := tr}⟩
  | .inl false => ∃ g, Machine.EndsIn cd code (reads r) ⟨0,[],{World.entry st with transient := tr}⟩ g (.reverted [])
  | .inr (z,t) => t.aux.present = cd.present ∧ ∃ g, Machine.EndsIn cd code (reads r) ⟨0,[],{World.entry st with transient := tr}⟩ g
      (.returned (encodePair (ExitVal.get z)) t.store [] t.aux.transient)

theorem staticRun {out : Out} (compiled : checked d code r = true)
    (run : d.eval (ElgotModel.rel machine ops) ⟨⟩ (input cd st tr r) out) : Witness r cd st tr code out := by
  obtain ⟨p,asm⟩ := assembled compiled
  have ref : (runtime r).Refines (input cd st tr r) cd ({World.entry st with transient := tr}) := ⟨⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,rfl⟩
  have safe := Command.Verify.trivial (E := Bool) ops d ⟨⟩ (input cd st tr r)
  rcases out with (_|_) | ⟨z,t⟩
  · obtain ⟨g,_,ends⟩ := p.abort asm cd safe run (data := []) ⟨rfl,rfl⟩ ref
    exact ⟨g,ends⟩
  · exact p.trap asm cd safe run rfl ref
  · obtain ⟨g,w,_,ends,fresh,same⟩ := p.sound asm cd safe run ref
    refine ⟨fresh.1.2.2.2.1,g,?_⟩
    change Machine.EndsIn _ _ _ _ g (.returned _ w.storage w.logs w.transient) at ends
    rw [← fresh.1.2.1,same.1, ← (fresh.1.2.2.2.2 fresh.2).2.1] at ends
    exact ends

theorem diverges (compiled : checked d code r = true)
    (div : ∀ k, d.eval (ElgotModel.fuel machine ops) ⟨⟩ (input cd st tr r) k = none) (k : Nat) :
    ∃ g m, k ≤ g ∧ Machine.ReachesIn cd code (reads r) ⟨0,[],{World.entry st with transient := tr}⟩ g m := by
  obtain ⟨p,asm⟩ := assembled compiled
  have ref : (runtime r).Refines (input cd st tr r) cd ({World.entry st with transient := tr}) := ⟨⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,rfl⟩
  exact p.diverges asm cd (Command.Verify.trivial ops d ⟨⟩ _) ref div k

end SteleBridge.Static
