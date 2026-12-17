import Backend.Evm.Lower.Locations

/-!
# Producer reads from immutable locations

A read evaluates above an arbitrary stack suffix. A cover projects
locations to either child, so overlap does not duplicate a captured frame.
The only world component a read may change is the memory high-water mark.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u p e

namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {ops : PureOp L V} {A B : Ty L.Base}
  {Γ Δ Θ : Ctx L.Base} {h : Nat}

structure MixedRead (ops : PureOp L V) (p : Producer L A Γ) (pl : Placement Γ) (h : Nat) where
  code : Closed h (h + width A)
  gas : Nat
  run : ∀ cd (allowed : Access → Prop) {s : List Nat}, s.length = h →
    ∀ {n w} (ρ : Env V Γ), Located n w s ρ pl →
      ∃ w', RunsWith code cd allowed s w (enc A (p.evalVal V ops ρ) ++ s) w' gas ∧
        w'.memory = w.memory ∧ w'.storage = w.storage ∧ w'.logs = w.logs

/-- The memory-only case is the same read with no resident stack operands. -/
abbrev Read (ops : PureOp L V) (p : Producer L A Γ) (pl : Slots Γ) (h : Nat) :=
  MixedRead ops p (Slots.place pl) h

theorem MixedRead.sound {p : Producer L A Γ} {pl : Slots Γ} (x : Read ops p pl h)
    (cd : CallData) (allowed : Access → Prop) {s : List Nat} (hs : s.length = h)
    {n : Nat} {w : World} (ρ : Env V Γ) (hold : SlotsHold n w ρ pl) :
    ∃ w', RunsWith x.code cd allowed s w (enc A (p.evalVal V ops ρ) ++ s) w' x.gas ∧
      w'.memory = w.memory ∧ w'.storage = w.storage ∧ w'.logs = w.logs :=
  x.run cd allowed hs ρ (hold.located s)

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
        (hs.trans e.symm) ?_) e e') w,rfl,rfl,rfl⟩
      exact ⟨l,enc A ρ.1,r,hl,encLength _ _,eq.trans (cat _ _ _).symm,rfl⟩
    · exact none

private def MixedRead.unit (ops : PureOp L V) (pl : Placement []) (h : Nat) :
    MixedRead ops .unit pl h :=
  ⟨.skip,0,by
    intro _ _ _ _ _ w _ _
    refine ⟨w,?_,rfl,rfl,rfl⟩
    intro _ _ _ p
    cases p.skip
    exact ⟨0,Nat.le_refl _,.refl _⟩⟩

private def MixedRead.prim {pl : Placement Γ} {p : Producer L A Γ} {op : L.Pure A B}
    (x : MixedRead ops p pl h) (f : PureCode ops op h) : MixedRead ops (.prim op p) pl h :=
  ⟨x.code.before f.code,x.gas + f.gas,by
    intro cd allow s hs n w ρ hold
    obtain ⟨v,run,mem,st,logs⟩ := x.run cd allow hs ρ hold
    exact ⟨v,RunsWith.then run (Runs.withWorld (f.sound cd _ s hs) v),mem,st,logs⟩⟩

private theorem reheight {g : Option Nat} {m n : Nat} {f : Closed h m}
    {cd allowed s w t w'} (r : RunsWith f cd allowed s w t w' g) (e : m = n) :
    RunsWith (cast (congr (congrArg Closed rfl) e) f) cd allowed s w t w' g := by
  cases e
  exact r

private def MixedRead.pair {pl : Placement Θ} {p : Producer L A Γ} {q : Producer L B Δ}
    {v : Cover Γ Δ Θ} (x : MixedRead ops p (v.split pl).1 (h + width B))
    (y : MixedRead ops q (v.split pl).2 h) : MixedRead ops (.pair p v q) pl h :=
  let e : h + width B + width A = h + width (.tensor A B) :=
    (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)
  ⟨cast (congr (congrArg Closed rfl) e) (y.code.before x.code),y.gas + x.gas,by
    intro cd allow s hs n w ρ hold
    have parts := hold.split v
    obtain ⟨u,yr,ym,ys,yl⟩ := y.run cd allow hs _ parts.2
    have ht := pushed (encLength B (q.evalVal V ops (v.split ρ).2)) hs
    obtain ⟨t,xr,xm,xs,xl⟩ := x.run cd allow ht _ (parts.1.push _
      (t := u) (fun a _ => congrArg (fun m => m a) ym))
    dsimp only [Producer.evalVal,enc]
    rw [cat]
    exact ⟨t,reheight (RunsWith.then yr xr) e,xm.trans ym,xs.trans ys,xl.trans yl⟩⟩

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
    obtain ⟨v,run,mem,st,logs⟩ := x.run cd allow hs _ hold
    rw [encoded,List.cons_append,cat]
    have payload := pushed (encLength A (p.evalVal V ops ρ)) hs
    exact ⟨v,reheight (RunsWith.then (RunsWith.then run
      (Runs.withWorld (runPadding payload n) v))
      (Runs.withWorld (runTag (pushed (zlen n) payload) tag) v)) e,mem,st,logs⟩⟩

set_option backward.match.sparseCases false in
def mixedProducer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops) :
    {A : Ty L.Base} → {Γ : Ctx L.Base} → (p : Producer L A Γ) → (pl : Placement Γ) →
    (h : Nat) → (MixedRead ops p pl h → Search α) → Search α
  | A, _, .var, pl, h, done =>
    match MixedRead.var ops A h pl with
    | none => reject path .spillLimit
    | some x => .more fun _ => done x
  | _, _, .unit, pl, h, done => .more fun _ => done (MixedRead.unit ops pl h)
  | _, _, .prim op p, pl, h, done =>
    match compiler op h with
    | none => reject path .unsupportedPureOp
    | some f => .more fun _ =>
      mixedProducer path compiler p pl h fun x => .more fun _ => done (x.prim f)
  | .tensor _ B, _, .pair p v q, pl, h, done =>
    let parts := v.split pl
    .more fun _ => mixedProducer path compiler p parts.1 (h + width B) fun x =>
      .more fun _ => mixedProducer path compiler q parts.2 h fun y =>
        .more fun _ => done (MixedRead.pair (v := v) (pl := pl) x y)
  | .sum _ B, _, .inl p, pl, h, done =>
    .more fun _ => mixedProducer path compiler p pl h fun x => .more fun _ =>
      done (x.injection (.inl p) false _ (tagSize (maxL _ (width B))) (fun _ => rfl))
  | .sum A _, _, .inr p, pl, h, done =>
    .more fun _ => mixedProducer path compiler p pl h fun x => .more fun _ =>
      done (x.injection (.inr p) true _ (tagSize (maxR (width A) _)) (fun _ => rfl))

def readProducer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops) {A : Ty L.Base} {Γ : Ctx L.Base}
    (p : Producer L A Γ) (pl : Slots Γ) (h : Nat) (done : Read ops p pl h → Search α) : Search α :=
  mixedProducer path compiler p (Slots.place pl) h done

end Sonatina.Typed.Lower
