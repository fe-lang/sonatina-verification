import SonatinaExamples.Stele.Link

/-!
# Static scalar execution

Compile the same source with a provider that stops at its first store. The
target code still contains the real SSTORE. Its monitored interpretation
supplies a read-only prefix and exhibits the pending machine step, even for
an attempted write of the current value followed by an infinite loop.
The check compares the entire opcode list with ordinary assembly.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Static
open Prelude Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele

def reads : Access → Prop
  | .sload _ => True
  | .sstore _ => False
  | .log => False

def input (cd : CallData) (st : Storage) : State :=
  ⟨callFields cd,st,fun _ => true,fun _ => true⟩

/-- False denotes a clean revert. True is a forbidden static write. -/
def step {A B : Sequent.Ty Unit} (s : State) :
    L.Eff A B → Val Lower.V A → Relational.Out State Bool (Val Lower.V B)
  | .inl op, x => .inr (CallEnv.read (V := Lower.V) s.fields op x,s)
  | .inr (.inl .load), k => .inr (wrap256 (s.store (wrap256 k)),s)
  | .inr (.inl .store), _ => .inl true
  | .inr (.inr .revert), _ => .inl false

def machine : Container.Machine (Eff L Lower.V) State Bool :=
  fun q => step q.2 q.1.op q.1.arg

def runtime : Runtime L State Bool where
  machine := machine
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev _ _ := ⟨⟩
  Refines := refines
  Change _ _ w t := w = t
  Reverts flag data := flag = false ∧ data = []
  Allowed _ := reads
  allowedMono _ _ h := h
  refl := rfl
  trans := Eq.trans

private def fields : EffectCompiler
    (runtime.restrict (P₁ := (CallEnv.sig ()).Pure) (E₁ := CallEnv ()) Sum.inl) :=
  compileCallEnv _ (by
    intro req s cd w ref
    change Sum.inr (CallEnv.read (V := Lower.V) s.fields req.op req.arg,s) = _
    rw [ref.1])
    (by intro _ _ _ _ bad; cases bad)

/-- Recognized at the exact step the external interpreter would check
permissions, before modifying the frame. -/
private theorem first {h : Nat} :
    Detects runtime (· = true) (.inr (.inl .store)) h (.sstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .sstore
  refine ⟨0,_,⟨pc+1,l,{w with storage := Machine.store w.storage k x}⟩,wrap256 k,.refl _,?_,?_⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem returning {L : Sig.{0,0,0}} {runtime : Runtime L State Bool}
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
          refine ⟨w,ref,rfl,?_⟩
          intro l hl
          change RunsWith _ cd _ (x :: l) w (wrap256 (s.store (wrap256 x)) :: l) w _
          rw [ref.2]
          exact RunsWith.sload hl w True.intro
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | store =>
        refine some ⟨.returning .sstore (some 22100) ?_ ?_,?_⟩
        · intro cd x s y t w pre eq; cases eq
        · intro x s e data eq clean; cases eq; cases clean.1
        · exact first (h := h)
    | inr op =>
      cases op
      refine some ⟨.emptyRevert (fun _ _ h => h.2),?_⟩
      intro cd x s e w pre eq mark
      cases eq
      cases mark

abbrev Term := Command L [Pair] []
abbrev Program (d : Term) := Monitored.{0,0,0,0,0,0} runtime ops .empty d encodePair (· = true)

def lower (d : Term) : Checked (Program d) :=
  compileWatching pureCode observers widthPC .empty d mixedReturn

def checked (d : Term) (code : List Opcode) : Bool :=
  match lower d with
  | .error _ => false
  | .ok p => decide (assemble p.fragment = some code)

variable {d : Term} {cd : CallData} {code : List Opcode} {st : Storage}

theorem assembled (ok : checked d code = true) : ∃ p : Program d, assemble p.fragment = some code := by
  unfold checked at ok
  split at ok
  · cases ok
  · exact ⟨_,of_decide_eq_true ok⟩

abbrev Out := Relational.Out State Bool (ExitVal Lower.V [Pair])

def Witness (cd : CallData) (st : Storage) (code : List Opcode) : Out → Prop
  | .inl true => AtStore cd code reads ⟨0,[],World.entry st⟩
  | .inl false => ∃ g, Machine.EndsIn cd code reads ⟨0,[],World.entry st⟩ g (.reverted [])
  | .inr (z,t) => ∃ g, Machine.EndsIn cd code reads ⟨0,[],World.entry st⟩ g
      (.returned (encodePair (ExitVal.get z)) t.store [])

theorem staticRun {out : Out} (compiled : checked d code = true)
    (run : d.eval (ElgotModel.rel machine ops) ⟨⟩ (input cd st) out) : Witness cd st code out := by
  obtain ⟨p,asm⟩ := assembled compiled
  have ref : runtime.Refines (input cd st) cd (World.entry st) := ⟨rfl,rfl⟩
  have safe := Command.Verify.trivial (E := Bool) ops d ⟨⟩ (input cd st)
  rcases out with (_|_) | ⟨z,t⟩
  · obtain ⟨g,_,ends⟩ := p.abort asm cd safe run (data := []) ⟨rfl,rfl⟩ ref
    exact ⟨g,ends⟩
  · exact p.trap asm cd safe run rfl ref
  · obtain ⟨g,w,_,ends,fresh,same⟩ := p.sound asm cd safe run ref
    cases same
    refine ⟨g,?_⟩
    rw [fresh.2]
    exact ends

theorem diverges (compiled : checked d code = true)
    (div : ∀ k, d.eval (ElgotModel.fuel machine ops) ⟨⟩ (input cd st) k = none) (k : Nat) :
    ∃ g m, k ≤ g ∧ Machine.ReachesIn cd code reads ⟨0,[],World.entry st⟩ g m := by
  obtain ⟨p,asm⟩ := assembled compiled
  have ref : runtime.Refines (input cd st) cd (World.entry st) := ⟨rfl,rfl⟩
  exact p.diverges asm cd (Command.Verify.trivial ops d ⟨⟩ _) ref div k

end SteleBridge.Static
