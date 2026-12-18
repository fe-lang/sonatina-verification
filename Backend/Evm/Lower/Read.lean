import Backend.Evm.Lower.Placement

/-!
# Producer reads from immutable locations

A read evaluates above an arbitrary stack suffix. A cover projects
locations to either child, so overlap does not duplicate a captured frame.
The only world component a read may change is the memory high-water mark.
-/

set_option autoImplicit false
universe u p e

namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {ops : PureOp L V} {A B : Ty L.Base}
  {Γ Γ₁ Θ : Ctx L.Base} {h : Nat}

structure MixedRead (ops : PureOp L V) (p : Producer L A Γ) (pl : Placement Γ) (h : Nat) where
  code : Closed h (h + width A)
  gas : Nat
  run : ∀ cd (allowed : Access → Prop) {s : List Nat}, s.length = h →
    ∀ {n w} (ρ : Env V Γ), Located n w s ρ pl →
      ∃ w', RunsWith code cd allowed s w (enc A (p.evalVal V ops ρ) ++ s) w' gas ∧
        w'.memory = w.memory ∧ nonMemory w' = nonMemory w

private def MixedRead.var (ops : PureOp L V) (A : Ty L.Base) (h : Nat)
    (pl : Placement [A]) : Option (MixedRead ops .var pl h) := by
  rcases pl with ⟨loc,tail⟩
  cases loc with
  | inMem i =>
    refine (loadSlots i (width A) h).map fun x => ?_
    exact ⟨x.code,x.gas,fun cd allow {_} hs {_ _} ρ hold =>
      x.sound (encLength _ ρ.1) hs cd allow _ hold.1.1⟩
  | onStack b =>
    let d := h - (width A + b)
    by_cases e : d + width A + b = h
    · refine (move d (width A) b true).map fun x => ?_
      have e' := congrArg (· + width A) e
      refine ⟨cast (congr (congrArg Closed e) e') x.code,x.gas,?_⟩
      intro cd allow s hs n w ρ hold
      obtain ⟨l,r,hr,eq⟩ := hold.1
      have hl : l.length = d := by
        unfold d
        rw [← hs,eq,len,len,encLength,hr,minusTail]
      refine ⟨w,Runs.withWorld (Runs.reindex (x.sound cd s (enc A ρ.1 ++ s)
        (hs.trans e.symm) ?_) e e') w,rfl,rfl⟩
      exact ⟨l,enc A ρ.1,r,hl,encLength _ _,eq.trans (cat _ _ _).symm,rfl⟩
    · exact none

private def MixedRead.unit (ops : PureOp L V) (pl : Placement []) (h : Nat) :
    MixedRead ops .unit pl h :=
  ⟨.skip,0,by
    intro _ _ _ _ _ w _ _
    refine ⟨w,?_,rfl,rfl⟩
    intro _ _ _ p
    cases p.skip
    exact ⟨0,Nat.le_refl _,.refl _⟩⟩

private def MixedRead.prim {pl : Placement Γ} {p : Producer L A Γ} {op : L.Pure A B}
    (x : MixedRead ops p pl h) (f : PureCode ops op h) : MixedRead ops (.prim op p) pl h :=
  ⟨x.code.before f.code,x.gas + f.gas,by
    intro cd allow s hs n w ρ hold
    obtain ⟨v,run,mem,stable⟩ := x.run cd allow hs ρ hold
    exact ⟨v,RunsWith.then run (Runs.withWorld (f.sound cd _ s hs) v),mem,stable⟩⟩

private theorem reheight {g : Option Nat} {m n : Nat} {f : Closed h m}
    {cd allowed s w t w'} (r : RunsWith f cd allowed s w t w' g) (e : m = n) :
    RunsWith (cast (congr (congrArg Closed rfl) e) f) cd allowed s w t w' g := by
  cases e
  exact r

private def MixedRead.pair {pl : Placement Θ} {p : Producer L A Γ} {q : Producer L B Γ₁}
    {v : Cover Γ Γ₁ Θ} (x : MixedRead ops p (v.split pl).1 (h + width B))
    (y : MixedRead ops q (v.split pl).2 h) : MixedRead ops (.pair p v q) pl h :=
  let e : h + width B + width A = h + width (.tensor A B) :=
    (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)
  ⟨cast (congr (congrArg Closed rfl) e) (y.code.before x.code),y.gas + x.gas,by
    intro cd allow s hs n w ρ hold
    have parts := hold.split v
    obtain ⟨u,yr,ym,ys⟩ := y.run cd allow hs _ parts.2
    have ht := pushed (encLength B (q.evalVal V ops (v.split ρ).2)) hs
    obtain ⟨t,xr,xm,xs⟩ := x.run cd allow ht _ (parts.1.push _
      (t := u) (fun a _ => congrArg (fun m => m a) ym))
    dsimp only [Producer.evalVal,enc]
    rw [cat]
    exact ⟨t,reheight (RunsWith.then yr xr) e,xm.trans ym,xs.trans ys⟩⟩

private def MixedRead.injection {pl : Placement Γ} {p : Producer L A Γ}
    (x : MixedRead ops p pl h) (q : Producer L B Γ) (tag : Bool) (n : Nat)
    (size : width A + n + 1 = width B)
    (encoded : ∀ ρ, enc B (q.evalVal V ops ρ) =
      tag.toNat :: (zeros n ++ enc A (p.evalVal V ops ρ))) : MixedRead ops q pl h :=
  let e : h + width A + n + 1 = h + width B := by
    rw [Nat.add_assoc h (width A) n, Nat.add_assoc, size]
  let f := x.code.before (padding _ n)
  ⟨cast (congr (congrArg Closed rfl) e) (f.before (tagWord _ tag)),
    x.gas + n*2 + (if tag then 3 else 2), by
    intro cd allow s hs next w ρ hold
    obtain ⟨v,run,mem,stable⟩ := x.run cd allow hs _ hold
    rw [encoded,List.cons_append,cat]
    have payload := pushed (encLength A (p.evalVal V ops ρ)) hs
    exact ⟨v,reheight (RunsWith.then (RunsWith.then run
      (Runs.withWorld (runPadding payload n) v))
      (Runs.withWorld (runTag (pushed (zlen n) payload) tag) v)) e,mem,stable⟩⟩

/-- How to obtain an operand. Compact code consumes its share of the
stack and leaves the continuation's share. A pinned read preserves all
locations below the operand, whether on the stack or in memory. -/
inductive Operand {S : Type u} (Γ : Ctx S) where
  | compact {Γ₁ Θ} (c : Cover Γ Γ₁ Θ) (h : Nat)
  | pinned (pl : Placement Γ) (h : Nat)

namespace Operand

def after : Operand Γ → Nat
  | .compact (Γ₁ := Γ₁) _ h => height h Γ₁
  | .pinned _ h => h

abbrev Read (ops : PureOp L V) (p : Producer L A Γ) : Operand Γ → Type
  | .compact c h => Feed ops p c h
  | .pinned pl h => MixedRead ops p pl h

private def prim {p : Producer L A Γ} {op : L.Pure A B} (m : Operand Γ)
    (x : Read ops p m) (f : PureCode ops op m.after) : Read ops (.prim op p) m := by
  cases m with
  | compact => exact Feed.prim x f
  | pinned => exact MixedRead.prim x f

private def injection {p : Producer L A Γ} (m : Operand Γ)
    (x : Read ops p m) (q : Producer L B Γ) (tag : Bool) (n : Nat)
    (size : width A + n + 1 = width B)
    (encoded : ∀ ρ, enc B (q.evalVal V ops ρ) =
      tag.toNat :: (zeros n ++ enc A (p.evalVal V ops ρ))) :
    Read ops q m := by
  cases m with
  | compact => exact Feed.injection x q tag n size encoded
  | pinned => exact MixedRead.injection x q tag n size encoded

/-- The right component is evaluated first. Compact routing adds one
retained occurrence for it. Pinned routing raises the suffix height. -/
private def parts {S : Type u} {Γ Γ₁ Θ : Ctx S} (B : Ty S) (v : Cover Γ Γ₁ Θ) :
    Operand Θ → Operand Γ × Operand Γ₁
  | .compact c h =>
    let u := v.flip.assoc c
    (.compact (.right (x := B) u.2.2) h, .compact u.2.1 h)
  | .pinned pl h =>
    let u := v.split pl
    (.pinned u.1 (h + width B), .pinned u.2 h)

private def pair {p : Producer L A Γ} {q : Producer L B Γ₁}
    (m : Operand Θ) (v : Cover Γ Γ₁ Θ)
    (x : Read ops p (parts B v m).1) (y : Read ops q (parts B v m).2) :
    Read ops (.pair p v q) m := by
  cases m with
  | compact => exact Feed.pair x y
  | pinned => exact MixedRead.pair x y

end Operand

set_option backward.match.sparseCases false in
/-- Descents and resumptions both yield to the trampoline. -/
def producer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops) :
    {A : Ty L.Base} → {Γ : Ctx L.Base} → (p : Producer L A Γ) → (m : Operand Γ) →
    (Operand.Read ops p m → Search α) → Search α
  | _, _, .var, .compact c h, done =>
    match divide c h with
    | some x => .more fun _ => done (Feed.var x)
    | none => reject path .stackReach
  | A, _, .var, .pinned pl h, done =>
    match MixedRead.var ops A h pl with
    | none => reject path .spillLimit
    | some x => .more fun _ => done x
  | _, _, .unit, .compact c h, done => .more fun _ => done (Feed.unit ops c h)
  | _, _, .unit, .pinned pl h, done => .more fun _ => done (MixedRead.unit ops pl h)
  | _, _, .prim op p, m, done =>
    match compiler op m.after with
    | none => reject path .unsupportedPureOp
    | some f => .more fun _ =>
      producer path compiler p m fun x => .more fun _ => done (m.prim x f)
  | .tensor _ B, _, .pair p v q, m, done =>
    let u := Operand.parts B v m
    .more fun _ => producer path compiler p u.1 fun x =>
      .more fun _ => producer path compiler q u.2 fun y =>
        .more fun _ => done (m.pair v x y)
  | .sum _ B, _, .inl p, m, done =>
    .more fun _ => producer path compiler p m fun x => .more fun _ =>
      done (m.injection x (.inl p) false _ (tagSize (maxL _ (width B))) (fun _ => rfl))
  | .sum A _, _, .inr p, m, done =>
    .more fun _ => producer path compiler p m fun x => .more fun _ =>
      done (m.injection x (.inr p) true _ (tagSize (maxR (width A) _)) (fun _ => rfl))

end Sonatina.Typed.Lower
