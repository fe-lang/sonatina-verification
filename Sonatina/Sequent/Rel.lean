import Sonatina.Sequent
import Prelude.Container.Frame

/-!
# Finite runs of stateful sequents

An outcome is either a stop or a value with its new state. The computation
remembers a run in `Type`. The laws compare existence of a run for each
outcome, so changing the grouping or the number of steps is unobservable.
-/

set_option autoImplicit false
universe s p e v r err b

namespace Sonatina.Sequent
open Prelude

namespace Relational

abbrev Out (R : Type r) (E : Type err) (X : Type v) := E ⊕ (X × R)
abbrev Comp (R : Type r) (E : Type err) (X : Type v) :=
  Rel.{r, max v r err, max v r err} R (Out R E X)

variable {R : Type r} {E : Type err} {X Y Z A B C : Type v}

abbrev Agree (x y : Comp R E X) : Prop := ∀ s out, Nonempty (x s out) ↔ Nonempty (y s out)

abbrev ret (x : X) : Comp R E X :=
  fun s out => ULift.{max v r err} (PLift (Sum.inr (x, s) = out))

/-- A stop skips the continuation and carries no post-state. -/
def resume (k : X → Comp R E Y) : Out R E X → Out R E Y → Type (max v r err)
  | .inl e, out => ULift.{max v r err} (PLift (Sum.inl e = out))
  | .inr (x, t), out => k x t out

abbrev bind (x : Comp R E X) (k : X → Comp R E Y) : Comp R E Y := Rel.seq x (resume k)

/-- `Loop` places the exit on the left. The sequent places the back edge first.
Only a continuing result carries the state to another iteration. -/
def pack : Out R E B ⊕ (A × R) → Out R E (A ⊕ B)
  | .inl (.inl e) => .inl e
  | .inl (.inr (b,t)) => .inr (.inr b,t)
  | .inr (a,s) => .inr (.inl a,s)

abbrev body (f : A → Comp R E (A ⊕ B)) (x : A × R) (y : Out R E B ⊕ (A × R)) :=
  f x.1 x.2 (pack y)

abbrev iter (f : A → Comp R E (A ⊕ B)) (a : A) : Comp R E B :=
  fun s out => Loop (body f) (a,s) out

end Relational

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {R : Type r} {E : Type err}

/-- Interpret an effect with the named provider and iterate by finite runs. -/
@[reducible] def ElgotModel.rel (m : Container.Machine (Eff L.Base L.Eff V) R E)
    (ops : PureOp L V) : ElgotModel L where
  ValBase := V
  pureOp := ops
  Comp := Relational.Comp R E
  ret := Relational.ret
  bind := Relational.bind
  effOp op a k := fun s => Relational.resume k (m (⟨op,a⟩,s))
  iter := Relational.iter

namespace Relational

variable {X Y Z A B C : Type v}

theorem resumeCongr {k l : X → Comp R E Y} (h : ∀ x, Agree (k x) (l x))
    (mid : Out R E X) (out : Out R E Y) :
    Nonempty (resume k mid out) ↔ Nonempty (resume l mid out) := by
  cases mid with
  | inl _ => exact Iff.rfl
  | inr xs => exact h xs.1 xs.2 out

theorem bindCongr {x y : Comp R E X} {f g : X → Comp R E Y}
    (a : Agree x y) (b : ∀ z, Agree (f z) (g z)) : Agree (bind x f) (bind y g) := by
  intro s out
  constructor
  · rintro ⟨mid, u, v⟩
    obtain ⟨w⟩ := (a s mid).mp ⟨u⟩
    obtain ⟨z⟩ := (resumeCongr b mid out).mp ⟨v⟩
    exact ⟨mid, w, z⟩
  · rintro ⟨mid, u, v⟩
    obtain ⟨w⟩ := (a s mid).mpr ⟨u⟩
    obtain ⟨z⟩ := (resumeCongr b mid out).mpr ⟨v⟩
    exact ⟨mid, w, z⟩

theorem retBind (x : X) (k : X → Comp R E Y) : Agree (bind (ret x) k) (k x) := by
  intro s out
  constructor
  · rintro ⟨mid, eq, done⟩
    cases eq.down.down
    exact ⟨done⟩
  · rintro ⟨done⟩
    exact ⟨.inr (x,s), ⟨⟨rfl⟩⟩, done⟩

theorem bindRet (x : Comp R E X) : Agree (bind x ret) x := by
  intro s out
  constructor
  · rintro ⟨mid, u, eq⟩
    have w : mid = out := by cases mid <;> exact eq.down.down
    exact ⟨w ▸ u⟩
  · rintro ⟨u⟩
    exact ⟨out, u, by cases out <;> exact ⟨⟨rfl⟩⟩⟩

theorem resumeBind (mid : Out R E X) (f : X → Comp R E Y) (g : Y → Comp R E Z)
    (out : Out R E Z) : Nonempty (Rel.seq (resume f) (resume g) mid out) ↔
      Nonempty (resume (fun a => bind (f a) g) mid out) := by
  cases mid with
  | inl e =>
    constructor
    · rintro ⟨next, eq, done⟩
      cases eq.down.down
      exact ⟨done⟩
    · rintro ⟨done⟩
      exact ⟨.inl e, ⟨⟨rfl⟩⟩, done⟩
  | inr _ => exact Iff.rfl

theorem bindAssoc (x : Comp R E X) (f : X → Comp R E Y) (g : Y → Comp R E Z) :
    Agree (bind (bind x f) g) (bind x (fun a => bind (f a) g)) := by
  intro s out
  constructor
  · rintro ⟨next, ⟨mid, u, v⟩, w⟩
    obtain ⟨z⟩ := (resumeBind mid f g out).mp ⟨next, v, w⟩
    exact ⟨mid, u, z⟩
  · rintro ⟨mid, u, z⟩
    obtain ⟨next, v, w⟩ := (resumeBind mid f g out).mpr ⟨z⟩
    exact ⟨next, ⟨mid, u, v⟩, w⟩

/-- Congruence only assumes equivalent existence of witnesses. Each step
of a finite run can be transferred within the proposition. -/
private theorem loops {I : Type s} {J : Type p} {F G : Rel.{s, max p s, e} I (J ⊕ I)}
    (h : ∀ a z, Nonempty (F a z) ↔ Nonempty (G a z)) {a : I} {b : J} :
    Nonempty (Loop F a b) ↔ Nonempty (Loop G a b) := by
  have go {P Q : Rel.{s, max p s, e} I (J ⊕ I)}
      (step : ∀ a z, Nonempty (P a z) ↔ Nonempty (Q a z)) :
      Nonempty (Loop P a b) → Nonempty (Loop Q a b) := by
    rintro ⟨run⟩
    induction run with
    | exit u =>
      obtain ⟨v⟩ := (step _ _).mp ⟨u⟩
      exact ⟨.exit v⟩
    | next u _ ih =>
      obtain ⟨v⟩ := (step _ _).mp ⟨u⟩
      obtain ⟨w⟩ := ih
      exact ⟨.next v w⟩
  exact ⟨go h, go fun a z => (h a z).symm⟩

theorem iterCongr {f g : A → Comp R E (A ⊕ B)} (h : ∀ a, Agree (f a) (g a))
    (a : A) : Agree (iter f a) (iter g a) :=
  fun _ _ => loops (fun x y => h x.1 x.2 (pack y))

theorem iterFix (f : A → Comp R E (A ⊕ B)) (a : A) :
    Agree (iter f a) (bind (f a) (Sum.elim (iter f) ret)) := by
  intro s out
  let iso := Loop.fixpoint (body f) (a,s) out
  constructor
  · rintro ⟨run⟩
    obtain ⟨tag, u, k⟩ := iso.to run
    cases tag with
    | inl z => cases z <;> exact ⟨_, u, k⟩
    | inr z => exact ⟨_, u, k.down⟩
  · rintro ⟨tag, u, k⟩
    apply Nonempty.intro
    apply iso.inv
    match tag with
    | .inl e => exact ⟨.inl (.inl e), u, k⟩
    | .inr (.inr b,t) => exact ⟨.inl (.inr (b,t)), u, k⟩
    | .inr (.inl a',t) => exact ⟨.inr (a',t), u, ⟨k⟩⟩

/-! ### Pure maps on outcomes -/

private def mapOut (h : X → Y) : Out R E X → Out R E Y
  | .inl e => .inl e
  | .inr (x,t) => .inr (h x,t)

private theorem mapEq (h : X → Y) {x : Out R E X} {y : Out R E Y}
    (p : resume (fun a => ret (h a)) x y) : mapOut h x = y := by
  cases x <;> exact p.down.down

private def mapRun (h : X → Y) (x : Out R E X) :
    resume (fun a => ret (h a)) x (mapOut h x) := by
  cases x <;> exact ⟨⟨rfl⟩⟩

private def unpack : Out R E (A ⊕ B) → Out R E B ⊕ (A × R)
  | .inl e => .inl (.inl e)
  | .inr (.inl a,t) => .inr (a,t)
  | .inr (.inr b,t) => .inl (.inr (b,t))

private theorem packUnpack (x : Out R E (A ⊕ B)) : pack (unpack x) = x := by
  rcases x with _ | ⟨_ | _, _⟩ <;> rfl

private theorem unpackPack (x : Out R E B ⊕ (A × R)) : unpack (pack x) = x := by
  rcases x with (_ | _) | _ <;> rfl

/-! ### Naturality -/

private abbrev after (k : B → Comp R E C) : A ⊕ B → Comp R E (A ⊕ C) :=
  Sum.elim (fun x => ret (.inl x)) (fun y => bind (k y) (fun z => ret (.inr z)))

private theorem afterStep (k : B → Comp R E C)
    (x : Out R E B ⊕ (A × R)) (y : Out R E C ⊕ (A × R)) :
    Nonempty (Rel.onExit (resume k) x y) ↔
    Nonempty (resume (after k) (pack x) (pack y)) := by
  rcases x with (e | ⟨b,t⟩) | ⟨a,t⟩
  · rcases y with (e' | z) | z
    · constructor <;> rintro ⟨h⟩ <;> cases Sum.inl.inj h.down.down <;> exact ⟨⟨⟨rfl⟩⟩⟩
    · constructor <;> rintro ⟨h⟩ <;> cases h.down.down
    · constructor
      · rintro ⟨h⟩; cases h
      · rintro ⟨h⟩; cases h.down.down
  · constructor
    · rintro ⟨h⟩
      cases y with
      | inl out => cases out <;> exact ⟨_, h, mapRun Sum.inr _⟩
      | inr _ => cases h
    · rintro ⟨mid, run, eq⟩
      have e := congrArg unpack (mapEq (Sum.inr (α := A)) eq)
      rw [unpackPack] at e
      cases mid <;> cases e <;> exact ⟨run⟩
  · constructor
    · rintro ⟨h⟩
      cases y with
      | inl _ => cases h
      | inr _ => cases h.down.down; exact ⟨⟨⟨rfl⟩⟩⟩
    · rintro ⟨h⟩
      have e := congrArg unpack h.down.down
      rw [unpackPack] at e
      cases e; exact ⟨⟨⟨rfl⟩⟩⟩

theorem iterNatural (f : A → Comp R E (A ⊕ B)) (k : B → Comp R E C) (a : A) :
    Agree (bind (iter f a) k) (iter (fun x => bind (f x) (after k)) a) := by
  intro s out
  let G := Rel.seq (body f) (Rel.onExit (resume k))
  apply Iff.trans (b := Nonempty (Loop G (a,s) out))
  · constructor
    · rintro ⟨_, run, next⟩
      exact ⟨Loop.naturalFrom run next⟩
    · rintro ⟨run⟩
      exact ⟨Loop.naturalTo run⟩
  · apply loops
    intro u y
    constructor
    · rintro ⟨x, run, next⟩
      obtain ⟨step⟩ := (afterStep k x y).mp ⟨next⟩
      exact ⟨pack x, run, step⟩
    · rintro ⟨mid, run, next⟩
      have h := (afterStep k (unpack mid) y).mpr
      rw [packUnpack] at h
      obtain ⟨step⟩ := h ⟨next⟩
      exact ⟨unpack mid, by unfold body; rw [packUnpack]; exact run, step⟩

/-! ### Codiagonal

Move the inner loop's exit to the two outer labels. Its continuation label
stays in place. This makes the two-level control sum of `Loop.codiagonalTo`.
-/

private abbrev nested (f : A → Comp R E (A ⊕ (A ⊕ B))) (x : A × R)
    (y : (Out R E B ⊕ (A × R)) ⊕ (A × R)) :=
  body f x (Sum.map pack id y)

private theorem inner (f : A → Comp R E (A ⊕ (A ⊕ B))) (x : A × R)
    (y : Out R E B ⊕ (A × R)) :
    Nonempty (Loop (nested f) x y) ↔ Nonempty (body (iter f) x y) := by
  change _ ↔ Nonempty (Loop (body f) x (pack y))
  constructor
  · rintro ⟨run⟩
    induction run with
    | exit p => exact ⟨.exit p⟩
    | next p _ ih =>
      obtain ⟨q⟩ := ih
      exact ⟨.next p q⟩
  · rintro ⟨run⟩
    generalize e : pack y = z at run
    induction run with
    | exit p => cases e; exact ⟨.exit p⟩
    | next p _ ih =>
      obtain ⟨q⟩ := ih e
      exact ⟨.next p q⟩

private theorem collapse (t : (Out R E B ⊕ (A × R)) ⊕ (A × R)) :
    mapOut (Sum.elim Sum.inl id : A ⊕ (A ⊕ B) → A ⊕ B) (pack (Sum.map pack id t)) = pack (Sum.elim id Sum.inr t) := by
  rcases t with ((_ | _) | _) | _ <;> rfl

theorem iterCodiag (f : A → Comp R E (A ⊕ (A ⊕ B))) (a : A) :
    Agree (iter (iter f) a)
      (iter (fun x => bind (f x) (fun z => ret (Sum.elim Sum.inl id z))) a) := by
  intro s out
  apply Iff.trans (b := Nonempty (Loop (Loop (nested f)) (a,s) out))
  · exact (loops (inner f)).symm
  apply Iff.trans (b := Nonempty (Loop (Rel.merged (nested f)) (a,s) out))
  · exact ⟨fun ⟨u⟩ => ⟨Loop.codiagonalFrom u⟩, fun ⟨u⟩ => ⟨Loop.codiagonalTo u⟩⟩
  apply loops
  intro x y
  constructor
  · rintro ⟨tag, run, eq⟩
    cases eq
    exact ⟨_, run, by rw [← collapse]; exact mapRun (Sum.elim Sum.inl id) _⟩
  · rintro ⟨mid, run, eq⟩
    have u := mapEq (Sum.elim Sum.inl id) eq
    rcases mid with e | ⟨a' | (a' | b),t⟩
    · refine ⟨.inl (.inl (.inl e)), run, ?_⟩
      exact (congrArg unpack u).trans (unpackPack y)
    · refine ⟨.inr (a',t), run, ?_⟩
      exact (congrArg unpack u).trans (unpackPack y)
    · refine ⟨.inl (.inr (a',t)), run, ?_⟩
      exact (congrArg unpack u).trans (unpackPack y)
    · refine ⟨.inl (.inl (.inr (b,t))), run, ?_⟩
      exact (congrArg unpack u).trans (unpackPack y)

/-! ### Uniformity

The premise relates inhabited run families. For the forward map we can
therefore carry the image step in a lifted proposition. In the reverse
direction recover a preimage only for the particular next step of a
finite run. This does not require a choice function for the state map.
-/

private theorem uniform {I : Type s} {J : Type p} {K : Type v}
    {F : Rel.{s, max v s, e} I (K ⊕ I)} {G : Rel.{p, max v p, e} J (K ⊕ J)}
    (h : J → I)
    (step : ∀ z t, Nonempty (F (h z) t) ↔ Nonempty (Loop.UniformLift h G z t))
    (z : J) (out : K) :
    Nonempty (Loop F (h z) out) ↔ Nonempty (Loop G z out) := by
  constructor
  · rintro ⟨run⟩
    generalize eq : h z = a at run
    induction run generalizing z with
    | exit u =>
      cases eq
      obtain ⟨tag, v, w⟩ := (step z _).mp ⟨u⟩
      exact ⟨Loop.uniformExit h tag v w⟩
    | next u _ ih =>
      cases eq
      obtain ⟨tag, v, w⟩ := (step z _).mp ⟨u⟩
      cases tag with
      | inl _ => cases w
      | inr z' =>
        obtain ⟨tail⟩ := ih z' (Sum.inr.inj w)
        exact ⟨.next v tail⟩
  · rintro ⟨run⟩
    let P : Rel.{s, max v s, e} I (K ⊕ I) := fun i t => ULift.{e} (PLift (Nonempty (F i t)))
    have eq (i : I) (t : K ⊕ I) : Nonempty (P i t) ↔ Nonempty (F i t) :=
      ⟨fun ⟨u⟩ => u.down.down, fun u => ⟨⟨⟨u⟩⟩⟩⟩
    exact (loops eq).mp ⟨Loop.uniformTo h (fun x y p =>
      ⟨⟨(step x _).mpr ⟨y, p, rfl⟩⟩⟩) run⟩

theorem iterUniform (f : A → Comp R E (A ⊕ B)) (g : C → Comp R E (C ⊕ B)) (h : C → A)
    (step : ∀ z, Agree (f (h z)) (bind (g z) (fun t => ret (Sum.map h id t))))
    (z : C) : Agree (iter f (h z)) (iter g z) := by
  intro s out
  apply uniform (F := body f) (G := body g) (Prod.map h id) _ (z,s) out
  intro x t
  apply (step x.1 x.2 (pack t)).trans
  have eq (y : Out R E B ⊕ (C × R)) :
      mapOut (Sum.map h id) (pack y) = pack (Sum.map id (Prod.map h id) y) := by
    rcases y with (_ | _) | _ <;> rfl
  constructor
  · rintro ⟨mid, p, q⟩
    refine ⟨unpack mid, by unfold body; rw [packUnpack]; exact p, ?_⟩
    have e := eq (unpack mid)
    rw [packUnpack] at e
    exact (unpackPack _).symm.trans
      ((congrArg unpack (e.symm.trans (mapEq (Sum.map h id) q))).trans (unpackPack _))
  · rintro ⟨tag, p, q⟩
    cases q
    exact ⟨pack tag, p, by rw [← eq]; exact mapRun (Sum.map h id) _⟩

end Relational

/-- The laws compare the finite outcomes reachable from every initial state. -/
def LawfulElgotModel.rel (m : Container.Machine (Eff L.Base L.Eff V) R E)
    (ops : PureOp L V) : LawfulElgotModel L where
  toElgotModel := ElgotModel.rel m ops
  Rel := Relational.Agree
  refl _ _ _ := Iff.rfl
  symm h s out := (h s out).symm
  trans h i s out := (h s out).trans (i s out)
  bindCongr := Relational.bindCongr
  retBind := Relational.retBind
  bindRet := Relational.bindRet
  bindAssoc := Relational.bindAssoc
  effOpCongr op a := fun h s out => Relational.resumeCongr h (m (⟨op,a⟩,s)) out
  effOpBind op a k f s out := Relational.resumeBind (m (⟨op,a⟩,s)) k f out
  iterCongr := Relational.iterCongr
  iterFix := Relational.iterFix
  iterNatural := Relational.iterNatural
  iterCodiag := Relational.iterCodiag
  iterUniform := Relational.iterUniform

/-! ## Framing finite runs

A fault on a small state need not be a fault on an extension. A stop that
is not a fault must give exactly the same stop. Successful runs return a
new split with the original frame.
-/

namespace Relational


open PRSA (Sep)

variable [PRSA R] {Bad : E → Type b} {A B X Y : Type v}

def LocalResult (Bad : E → Type b) (frame : R)
    (Q : Out R E X → Type (max v r err)) : Out R E X → Type (max v r err)
  | .inl e => (Bad e → False) → Q (.inl e)
  | .inr (x,t) => (w : R) × Sep t frame w × Q (.inr (x,w))

abbrev Local (Bad : E → Type b) (c : Comp R E X) :=
  {sent frame whole : R} → Sep sent frame whole → {out : Out R E X} →
    c sent out → LocalResult Bad frame (c whole) out

def localRet (x : X) : Local (R := R) Bad (ret x) := by
  intro sent frame whole σ out eq
  cases eq.down.down
  exact ⟨whole, σ, ⟨⟨rfl⟩⟩⟩

def localBind {c : Comp R E X} {k : X → Comp R E Y}
    (h : Local Bad c) (g : ∀ x, Local Bad (k x)) : Local Bad (bind c k) := by
  intro sent frame whole σ out run
  obtain ⟨mid, p, q⟩ := run
  cases mid with
  | inl e =>
    cases q.down.down
    exact fun safe => ⟨.inl e, h σ p safe, ⟨⟨rfl⟩⟩⟩
  | inr xt =>
    obtain ⟨w, τ, u⟩ := h σ p
    cases out with
    | inl e => exact fun safe => ⟨.inr (xt.1,w), u, g xt.1 τ q safe⟩
    | inr yt =>
      obtain ⟨w', τ', v⟩ := g xt.1 τ q
      exact ⟨w', τ', .inr (xt.1,w), u, v⟩

private def localResume {frame : R} {k : X → Comp R E Y}
    (g : ∀ x, Local Bad (k x)) (small big : Out R E X)
    (h : Container.LocalAt Bad frame small big) {out : Out R E Y}
    (run : resume k small out) : LocalResult Bad frame (resume k big) out := by
  cases small with
  | inl e =>
    cases run.down.down
    intro safe
    cases h with
    | inl bad => exact (safe bad).elim
    | inr same => cases same.down.down; exact ⟨⟨rfl⟩⟩
  | inr xt =>
    obtain ⟨w, σ, eq⟩ := h.down
    cases eq
    exact g xt.1 σ run

def localRequest {C : Container.{s,v}} {m : Container.Machine C R E}
    (loc : m.Local Bad) (a : C.Shape) {k : C.Pos a → Comp R E X}
    (g : ∀ y, Local Bad (k y)) : Local Bad (fun s => resume k (m (a,s))) :=
  fun σ => fun run => localResume g _ _ (loc σ a) run

/-! `Container.Loop.frame` threads a split through each exit. For a clean
stop the state at the start of the stopping round witnesses that split.
No final state escapes the stop. -/

private abbrev Exit (Bad : E → Type b) (B : Type v) := { e : E // Bad e → False } ⊕ B

private def round (Bad : E → Type b) (f : A → Comp R E (A ⊕ B)) (x : A × R) :
    (Exit Bad B × R) ⊕ (A × R) → Type (max v r err)
  | .inl (.inl stop,t) => Rel.WithEq x.2 t (f x.1 x.2 (.inl stop.1))
  | .inl (.inr y,t) => f x.1 x.2 (.inr (.inr y,t))
  | .inr next => f x.1 x.2 (.inr (.inl next.1,next.2))

private def localRound {f : A → Comp R E (A ⊕ B)} (h : ∀ a, Local Bad (f a))
    (frame : R) : Container.Rel.LocalBody (round Bad f) frame := by
  intro sent whole σ a out run
  rcases out with ⟨stop | y, t⟩ | ⟨next, t⟩
  · obtain ⟨eq, p⟩ := run
    cases eq
    exact ⟨.inl (.inl stop,whole), ⟨rfl,h a σ p stop.2⟩, ⟨rfl,σ⟩⟩
  · obtain ⟨w, τ, p⟩ := h a σ run
    exact ⟨.inl (.inr y,w), p, ⟨rfl,τ⟩⟩
  · obtain ⟨w, τ, p⟩ := h a σ run
    exact ⟨.inr (next,w), p, ⟨rfl,τ⟩⟩

private def RoundRun (Bad : E → Type b) (f : A → Comp R E (A ⊕ B))
    (x : A × R) : Out R E B → Type (max r v err)
  | .inl e => (safe : Bad e → False) →
      (t : R) × Loop (round Bad f) x (.inl ⟨e,safe⟩,t)
  | .inr y => Loop (round Bad f) x (.inr y.1,y.2)

private def toRounds {f : A → Comp R E (A ⊕ B)} {x : A × R} {out : Out R E B} :
    Loop (body f) x out → RoundRun Bad f x out :=
  Loop.elim (R := RoundRun Bad f)
    (fun x y p => by
      cases y with
      | inl _ => exact fun _ => ⟨x.2, .exit ⟨rfl,p⟩⟩
      | inr _ => exact .exit p)
    (fun _ _ y p rest => by
      cases y with
      | inl _ => exact fun safe => let r := rest safe; ⟨r.1, .next p r.2⟩
      | inr _ => exact .next p rest)

private def forget {f : A → Comp R E (A ⊕ B)} {y : Exit Bad B × R} :
    {x : A × R} → Loop (round Bad f) x y →
      Loop (body f) x (Sum.elim (fun e => .inl e.val) (fun b => .inr (b,y.2)) y.1)
  | _, .exit p => by
    rcases y with ⟨e | b, _⟩
    · exact .exit p.run
    · exact .exit p
  | _, .next p rest => .next p (forget rest)

/-- Every finite run ending successfully or in a non-fault stop extends to
the whole resource. The local body proof is reused at each new split. -/
def localIter {f : A → Comp R E (A ⊕ B)} (h : ∀ a, Local Bad (f a))
    (a : A) : Local Bad (iter f a) := by
  intro sent frame whole σ out run
  cases out with
  | inl e =>
    intro safe
    let path := toRounds (Bad := Bad) run safe
    let lifted := Container.Loop.frame (localRound h frame) path.2 σ
    exact forget lifted.2.1
  | inr y =>
    let lifted := Container.Loop.frame (localRound h frame) (toRounds (Bad := Bad) run) σ
    exact ⟨lifted.1,lifted.2.2,forget lifted.2.1⟩

end Relational

section Frame

open Binding
variable [PRSA R] {Bad : E → Type b} {m : Container.Machine (Eff L.Base L.Eff V) R E}

mutual
  /-- Locality of an open consumer at the supplied input. -/
  def Consumer.localEvalIn (loc : m.Local Bad) (ops : PureOp L V) :
      {A : Ty L.Base} → {Γ Δ Ω : Ctx L.Base} → (j : Thin Δ Ω) → (k : Consumer L A Γ Δ) →
      (ρ : Env V Γ) → (x : Val V A) → Relational.Local Bad (k.evalIn (ElgotModel.rel m ops) j ρ x)
    | _, _, _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _ => Relational.localRet _
    | _, _, _, _, j, .muTilde d, ρ, x => d.localEvalIn loc ops j ⟨x,ρ⟩
    | _, _, _, _, j, .drop d, ρ, _ => d.localEvalIn loc ops j ρ
    | _, _, _, _, j, .splitBoth d, ρ, x => d.localEvalIn loc ops j (x.1,x.2,ρ)
    | _, _, _, _, j, .splitFst d, ρ, x => d.localEvalIn loc ops j (x.1,ρ)
    | _, _, _, _, j, .splitSnd d, ρ, x => d.localEvalIn loc ops j (x.2,ρ)
    | _, _, _, _, j, .loop k, ρ, x =>
      Relational.localIter (k.localEvalIn loc ops (.keep j) ρ) x
    | _, _, _, _, j, .caseSum l w u r, ρ, x => by
      cases x with
      | inl a => exact l.localEvalIn loc ops (u.thinLeft.comp j) (w.split ρ).1 a
      | inr b => exact r.localEvalIn loc ops (u.thinRight.comp j) (w.split ρ).2 b

  /-- Framing a command covers cuts, handlers, effect requests and arbitrary
  finite loop executions, including clean aborts in the body. -/
  def Command.localEvalIn (loc : m.Local Bad) (ops : PureOp L V) :
      {Γ Δ Ω : Ctx L.Base} → (j : Thin Δ Ω) → (d : Command L Γ Δ) → (ρ : Env V Γ) →
      Relational.Local Bad (d.evalIn (ElgotModel.rel m ops) j ρ)
    | _, _, _, j, .cut p w k, ρ =>
      k.localEvalIn loc ops j (w.split ρ).2 (p.evalVal V ops (w.split ρ).1)
    | _, _, _, j, .perform op p w k, ρ =>
      Relational.localRequest loc ⟨op,p.evalVal V ops (w.split ρ).1⟩
        (k.localEvalIn loc ops j (w.split ρ).2)
    | _, _, _, j, .join d w u k, ρ =>
      Relational.localBind (d.localEvalIn loc ops (.keep (u.thinLeft.comp j)) (w.split ρ).1) fun z => by
        cases z with
        | inl a => exact k.localEvalIn loc ops (u.thinRight.comp j) (w.split ρ).2 a
        | inr y => exact Relational.localRet y
end

variable {Γ Δ : Ctx L.Base}

def Consumer.localEval (loc : m.Local Bad) (ops : PureOp L V) {A : Ty L.Base}
    (k : Consumer L A Γ Δ) (ρ : Env V Γ) (x : Val V A) :
    Relational.Local Bad (k.eval (ElgotModel.rel m ops) ρ x) :=
  k.localEvalIn loc ops (.id _) ρ x

def Command.localEval (loc : m.Local Bad) (ops : PureOp L V) (d : Command L Γ Δ) (ρ : Env V Γ) :
    Relational.Local Bad (d.eval (ElgotModel.rel m ops) ρ) :=
  d.localEvalIn loc ops (.id _) ρ

end Frame

section Pure
universe a post
variable {L : Sig.{s,p,e}} {Γ Γ₁ Δ : Ctx L.Base} (V : L.Base → Type v) (ops : PureOp L V)

/-- A model in which pure returns are separated by the exact exit and payload. -/
abbrev LawfulElgotModel.observe (L : Sig) (V : L.Base → Type v) (ops : PureOp L V) :=
  LawfulElgotModel.rel (L := L) (V := V) (R := Unit) (E := Unit) (fun _ => .inl ()) ops

private theorem straightEq {d : Command L Γ Δ} {Δ' : Ctx L.Base} {e : Command L Γ₁ Δ'} (j : Binding.Thin Δ' Δ)
    (hd : d.isStraight) (he : e.isStraight) (ρ : Env V Γ) (τ : Env V Γ₁)
    (h : let M := LawfulElgotModel.observe L V ops
         M.Rel (d.eval M.toElgotModel ρ) (e.evalIn M.toElgotModel j τ)) :
    d.runPure V ops hd ρ = e.runPureIn V ops j he τ := by
  let M := LawfulElgotModel.observe L V ops
  have same := M.trans (M.symm (d.evalStraight M hd ρ)) (M.trans h (e.evalStraightIn M j he τ))
  obtain ⟨eq⟩ := (same () (.inr (e.runPureIn V ops j he τ, ()))).mpr ⟨⟨⟨rfl⟩⟩⟩
  exact congrArg Prod.fst (Sum.inr.inj eq.down.down)

theorem Command.runPureEq {d e : Command L Γ Δ}
    (hd : d.isStraight) (he : e.isStraight) (ρ : Env V Γ)
    (h : let M := LawfulElgotModel.observe L V ops
         M.Rel (d.eval M.toElgotModel ρ) (e.eval M.toElgotModel ρ)) :
    d.runPure V ops hd ρ = e.runPure V ops he ρ :=
  straightEq V ops (.id _) hd he ρ ρ h

/-- Execute a residual in the original environment. Reduction supplies its
support and preserves purity and acyclicity. -/
def Command.runReduced (d : Command L Γ Δ) (h : d.isStraight) (ρ : Env V Γ) : ExitVal V Δ :=
  d.reduce.term.runPureIn V ops d.reduce.thinΔ (d.reducePermits h) (d.reduce.thinΓ.select ρ)

theorem Command.reduceRunPure (d : Command L Γ Δ) (h : d.isStraight) (ρ : Env V Γ) :
    d.runPure V ops h ρ = d.runReduced V ops h ρ :=
  straightEq V ops d.reduce.thinΔ h (d.reducePermits h) ρ (d.reduce.thinΓ.select ρ)
    (d.reduceSound (LawfulElgotModel.observe L V ops) ρ)

/-- Guarded reduction of a pure acyclic command preserves any dependent receipt. -/
def Command.reduceVerified (d : Command L Γ Δ) (h : d.isStraight)
    {S : Container.DepPoly.{_, _, a, post} (interaction V Γ Δ)}
    (good : Container.Evidence S (d.runPure V ops h)) :
    Container.Evidence S (d.runReduced V ops h) :=
  Container.Evidence.reindex (d.reduceRunPure V ops h) good

end Pure
end Sonatina.Sequent

namespace Sonatina.Contextual
open Sequent

/-- Test at every input under the model's own observation relation. In the
finite-run model this compares possible outcomes, including absence of a run. -/
def Tests.ofExactModel {L : Sig.{s,p,e}} {Γ Δ : Ctx L.Base} (M : LawfulElgotModel L) :
    Tests (Command L Γ Δ) (M.Comp (ExitVal M.ValBase Δ)) where
  Test := Env M.ValBase Γ
  observe ρ d := d.eval M.toElgotModel ρ
  Rel := M.Rel
  refl := M.refl
  symm := M.symm
  trans := M.trans

/-- A candidate may omit inputs and exits while retaining the same
ambient interface for every observation, including a subsequent edit. -/
def Tests.ofModel {L : Sig.{s,p,e}} {Γ Δ : Ctx L.Base} (M : LawfulElgotModel L) :
    Tests (Binding.BiThinned (Command L) Γ Δ) (M.Comp (ExitVal M.ValBase Δ)) where
  Test := Env M.ValBase Γ
  observe ρ d := d.term.evalIn M.toElgotModel d.thinΔ (d.thinΓ.select ρ)
  Rel := M.Rel
  refl := M.refl
  symm := M.symm
  trans := M.trans

end Sonatina.Contextual
