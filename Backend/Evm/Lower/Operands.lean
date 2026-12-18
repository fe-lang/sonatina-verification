import Backend.Evm.Lower.Simulation
import Backend.Evm.Lower.Shuffle

/-!
# Pure operands and support routing

Covers and thinnings are masks over source occurrences. Each occurrence
expands to a contiguous segment of its value's width. The suffix below
the environment belongs to enclosing handlers and loop entries.
-/

set_option autoImplicit false
universe u p e

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

section Support

variable {S : Type u} {A : Ty S} {Γ Γ₁ Θ : Ctx S} {n h : Nat}

/-- Retain the top n words while restricting a branch to its own support. -/
structure TrimCtx (i : Thin Γ Θ) (h n : Nat) where
  code : Closed (height h Θ + n) (height h Γ + n)
  gas : Nat
  sound : ∀ cd {F p : List Nat}, F.length = h → p.length = n → ∀ ρ : Env V Θ,
    Runs code cd (p ++ (stack ρ ++ F)) (p ++ (stack (i.select ρ) ++ F)) gas

private theorem prefixed (a b c : Nat) : a + (b+c) = a+c+b :=
  (Nat.add_assoc a b c).symm.trans (Nat.add_right_comm _ _ _)

private def TrimCtx.keep {i : Thin Γ Θ} (m : TrimCtx i h (n + width A)) :
    TrimCtx (i.keep (x := A)) h n :=
  let a := prefixed (height h Θ) n (width A)
  let b := prefixed (height h Γ) n (width A)
  ⟨cast (congr (congrArg Closed a) b) m.code, m.gas, by
    intro cd F p hf hp ρ code pc stop w q
    have e : (p ++ enc A ρ.1).length = n + width A := by rw [len, hp, encLength]
    have run : Runs _ _ _ _ _ := m.sound cd hf e ρ.2
    dsimp only [stack, Thin.select]
    rw [cat, cat] at run
    rw [cat (enc _ _), cat (enc _ _)]
    exact Runs.reindex run a b w q⟩

private def TrimCtx.discard {i : Thin Γ Θ} (m : TrimCtx i h n) :
    Option (TrimCtx (i.skip (x := A)) h n) := do
  let g ← release (height h Θ) n (width A)
  return ⟨g.code.before m.code, g.gas + m.gas, by
    intro cd F p hf hp ρ code pc stop w q
    dsimp only [stack, Thin.select]
    rw [cat (enc _ _)]
    exact Runs.then (g.sound cd hp (encLength A ρ.1) (heightLen hf ρ.2))
      (m.sound cd hf hp ρ.2) w q⟩

def trimCtx : {Γ Θ : Ctx S} → (i : Thin Γ Θ) → (h n : Nat) → Option (TrimCtx i h n)
  | _, _, .nil, _, _ => some ⟨.skip, 0, by
    intro cd F p hf hp ρ code pc stop w q
    cases q.skip
    exact .refl _⟩
  | _, _, .keep (x := A) i, h, n => (trimCtx i h (n + width A)).map TrimCtx.keep
  | _, _, .skip i, h, n => (trimCtx i h n).bind TrimCtx.discard

/-- Partition a live environment into the inputs to the command and those
retained by its continuation. A shared input appears in both. -/
structure Divide (w : Cover Γ Γ₁ Θ) (h : Nat) where
  code : Closed (height h Θ) (height (height h Γ₁) Γ)
  gas : Nat
  sound : ∀ cd {F : List Nat}, F.length = h → ∀ ρ : Env V Θ,
    Runs code cd (stack ρ ++ F) (stack (w.split ρ).1 ++ (stack (w.split ρ).2 ++ F)) gas

/-- Gather all inputs of the left child above a prefix of n words.
The prefix belongs to the right child and stays in order with its tail. -/
private structure Gather (w : Cover Γ Γ₁ Θ) (h n : Nat) where
  code : Closed (height h Θ + n) (ctxWidth Γ + n + height h Γ₁)
  gas : Nat
  sound : ∀ cd {F p : List Nat}, F.length = h → p.length = n → ∀ ρ : Env V Θ,
    Runs code cd (p ++ (stack ρ ++ F))
      (stack (w.split ρ).1 ++ (p ++ (stack (w.split ρ).2 ++ F))) gas

private def Gather.right {w : Cover Γ Γ₁ Θ} (m : Gather w h (n + width A)) :
    Gather (w.right (x := A)) h n :=
  let a := prefixed (height h Θ) n (width A)
  have b : ctxWidth Γ + (n + width A) + height h Γ₁ =
      ctxWidth Γ + n + height h (A :: Γ₁) := by
    change _ = _ + (height h Γ₁ + width A)
    rw [← Nat.add_assoc, Nat.add_right_comm, Nat.add_assoc]
  ⟨cast (congr (congrArg Closed a) b) m.code, m.gas, by
    intro cd F p hf hp ρ code pc stop world q
    have e : (p ++ enc A ρ.1).length = n + width A := by rw [len, hp, encLength]
    have run : Runs _ _ _ _ _ := m.sound cd hf e ρ.2
    dsimp only [Sep.split, stack]
    rw [cat p, cat p] at run
    rw [cat (enc _ _), cat (enc _ _)]
    exact Runs.reindex run a b world q⟩

private def front (A : Ty S) (w : Cover Γ Γ₁ Θ) (copy : Bool) :
    Cover (A :: Γ) (if copy then A :: Γ₁ else Γ₁) (A :: Θ) :=
  match copy with
  | false => .left w
  | true => .both w

private def Gather.pull {w : Cover Γ Γ₁ Θ} (copy : Bool) (m : Gather w h (n + width A)) :
    Option (Gather (front A w copy) h n) := do
  let x ← move (ctxWidth Γ + n) (width A) (height h Γ₁) copy
  let a := prefixed (height h Θ) n (width A)
  have b : ctxWidth Γ + (n + width A) + height h Γ₁ =
      ctxWidth Γ + n + width A + height h Γ₁ := by rw [Nat.add_assoc (ctxWidth Γ) n]
  have c : (if copy then ctxWidth Γ + n + width A + height h Γ₁
      else ctxWidth Γ + n + height h Γ₁) + width A =
      ctxWidth (A :: Γ) + n + height h (if copy then A :: Γ₁ else Γ₁) := by
    cases copy
    · change ctxWidth Γ + n + height h Γ₁ + width A =
        ctxWidth Γ + width A + n + height h Γ₁
      rw [Nat.add_right_comm _ (height h Γ₁), Nat.add_right_comm (ctxWidth Γ)]
    · change ctxWidth Γ + n + width A + height h Γ₁ + width A =
        ctxWidth Γ + width A + n + (height h Γ₁ + width A)
      rw [Nat.add_right_comm (ctxWidth Γ), Nat.add_assoc _ (height h Γ₁)]
  let l := cast (congr (congrArg Closed a) b) m.code
  let next := cast (congr (congrArg Closed rfl) c) x.code
  return ⟨l.before next, m.gas+x.gas, by
    intro cd F p hf hp ρ code pc stop world q
    let r := w.split ρ.2
    have e : (p ++ enc A ρ.1).length = n + width A := by rw [len, hp, encLength]
    have run : Runs _ _ _ _ _ := m.sound cd hf e ρ.2
    rw [cat p, cat p] at run
    dsimp only [stack]
    rw [cat (enc _ _)]
    refine Runs.then (Runs.reindex run a b) (Runs.reindex (x.sound cd _ _ ?_ ?_) rfl c) world q
    · rw [len, stack_length, len, hp, len, encLength, heightLen hf, ← Nat.add_assoc,
        ← Nat.add_assoc]
    · refine ⟨stack r.1 ++ p, enc A ρ.1, stack r.2 ++ F,
        by rw [len, stack_length, hp], encLength _ _, ?_, ?_⟩
      · rw [cat, cat]
      · cases copy
        · change (enc A ρ.1 ++ stack r.1) ++ (p ++ (stack r.2 ++ F)) =
            enc A ρ.1 ++ ((stack r.1 ++ p) ++ (stack r.2 ++ F))
          rw [cat, cat]
        · change (enc A ρ.1 ++ stack r.1) ++ (p ++ ((enc A ρ.1 ++ stack r.2) ++ F)) =
            enc A ρ.1 ++ (stack r.1 ++ (p ++ (enc A ρ.1 ++ (stack r.2 ++ F))))
          rw [cat, cat]⟩

private def gather : {Γ Γ₁ Θ : Ctx S} → (w : Cover Γ Γ₁ Θ) → (h n : Nat) →
    Option (Gather w h n)
  | _, _, _, .nil, h, n =>
    have e : h+n = ctxWidth ([] : Ctx S) + n + h := (Nat.add_comm h n).trans
      (congrArg (· + h) (Nat.zero_add n).symm)
    some ⟨cast (congr (congrArg Closed rfl) e) (.skip (h := h+n)), 0, by
      intro cd F top _ _ _ _ _ _ world p
      have id : Runs (.skip (h := h+n)) cd (top ++ F) (top ++ F) 0 := by
        intro _ _ _ _ q
        cases q.skip
        exact .refl _
      exact Runs.reindex id rfl e world p⟩
  | _, _, _, .right (x := A) w, h, n => (gather w h (n + width A)).map Gather.right
  | _, _, _, .left (x := A) w, h, n => (gather w h (n + width A)).bind (Gather.pull false)
  | _, _, _, .both (x := A) w, h, n => (gather w h (n + width A)).bind (Gather.pull true)

/-- A closed handler needs no rearrangement, even for a large environment. -/
def divide (w : Cover Γ Γ₁ Θ) (h : Nat) : Option (Divide w h) := by
  cases Γ₁ with
  | nil =>
    cases w.emptyRightInv
    refine some ⟨.skip, 0, ?_⟩
    intro cd F hf ρ _ _ _ world p
    have e := w.splitEmptyRight ρ
    change (w.split ρ).1 = ρ at e
    rw [e]
    cases p.skip
    exact .refl _
  | cons x xs =>
    refine (gather w h 0).map fun m => ?_
    have e : ctxWidth Γ + 0 + height h (x :: xs) = height (height h (x :: xs)) Γ :=
      (Nat.add_comm _ _).trans (heightWidth _ Γ).symm
    refine ⟨cast (congr (congrArg Closed rfl) e) m.code, m.gas, ?_⟩
    intro cd F hf ρ _ _ _ world p
    exact Runs.reindex (m.sound cd (p := []) hf rfl ρ) rfl e world p

end Support

abbrev Search (α : Type) := Bounce (Checked α)

/-- Extend in constant time on descent and reverse only on failure. -/
abbrev Trail := List Driver.Locus

def reject {α : Type} (path : Trail) (why : EvmReject) : Search α :=
  .done (.error ⟨path.reverse, why⟩)

def resume {α β : Type} (path : Trail) (why : EvmReject)
    (k : β → Search α) : Option β → Search α
  | none => reject path why
  | some x => .more fun _ => k x

def resumeChecked {α β : Type} (k : β → Search α) : Checked β → Search α
  | .error e => .done (.error e)
  | .ok x => .more fun _ => k x

def checked {α : Type} (path : Trail) (why : EvmReject) : Option α → Checked α
  | none => .error ⟨path.reverse, why⟩
  | some x => .ok x

variable {L : Sig.{u,p,e}} {ops : PureOp L V} {A B : Ty L.Base}
  {Γ Γ₁ Θ Ξ Γ₂ : Ctx L.Base} {h : Nat}

/-- Place the result and retain exactly the inputs of the continuation. -/
structure Feed (ops : PureOp L V) (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ) (h : Nat) where
  code : Closed (height h Θ) (height h Γ₁ + width A)
  gas : Nat
  sound : ∀ cd {F : List Nat}, F.length = h → ∀ ρ : Env V Θ,
    Runs code cd (stack ρ ++ F)
      (enc A (p.evalVal V ops (w.split ρ).1) ++ (stack (w.split ρ).2 ++ F)) gas

private def Feed.var {w : Cover [A] Γ₁ Θ} (x : Divide w h) : Feed ops .var w h :=
  ⟨x.code, x.gas, by
    intro cd F hf ρ _ _ _ world p
    have run : Runs _ _ _ _ _ := x.sound cd hf ρ
    dsimp only [stack] at run
    rw [nilR] at run
    exact run world p⟩

private def Feed.unit (ops : PureOp L V) (w : Cover [] Γ₁ Θ) (h : Nat) :
    Feed ops .unit w h := by
  cases w.emptyLeftInv
  refine ⟨.skip, 0, ?_⟩
  intro cd F hf ρ _ _ _ world p
  have e := w.splitEmptyLeft ρ
  change (w.split ρ).2 = ρ at e
  rw [e]
  cases p.skip
  exact .refl _

private def Feed.prim {w : Cover Γ Γ₁ Θ} {p : Producer L A Γ} {op : L.Pure A B}
    (x : Feed ops p w h) (f : PureCode ops op (height h Γ₁)) : Feed ops (.prim op p) w h :=
  ⟨x.code.before f.code, x.gas + f.gas, by
    intro cd F hf ρ _ _ _ world placed
    exact Runs.then (x.sound cd hf ρ)
      (f.sound cd _ _ (heightLen hf (w.split ρ).2)) world placed⟩

/-- Evaluate the right component first. Its payload becomes one additional
retained occurrence for the left component, even when both read a common input. -/
private def Feed.pair {p : Producer L A Γ} {v : Cover Γ Ξ Θ} {q : Producer L B Ξ}
    {w : Cover Θ Γ₁ Γ₂}
    (x : Feed ops p (.right (x := B) (v.flip.assoc w).2.2) h)
    (y : Feed ops q (v.flip.assoc w).2.1 h) : Feed ops (.pair p v q) w h :=
  let e := (prefixed (height h Γ₁) (width A) (width B)).symm
  ⟨cast (congr (congrArg Closed rfl) e) (y.code.before x.code), y.gas + x.gas, by
    intro cd F hf ρ _ _ _ world placed
    let u := v.flip.assoc w
    have first : Runs _ _ _ _ _ := y.sound cd hf ρ
    have next : Runs _ _ _ _ _ := x.sound cd hf
      (q.evalVal V ops (u.2.1.split ρ).1, (u.2.1.split ρ).2)
    dsimp only [stack, Sep.split] at next
    rw [cat, cat] at next
    have eq := v.flip.splitAssoc w ρ
    dsimp only at eq
    rw [v.splitFlip] at eq
    let place := fun r : Env V Ξ × Env V Γ × Env V Γ₁ =>
      enc A (p.evalVal V ops r.2.1) ++ (enc B (q.evalVal V ops r.1) ++ (stack r.2.2 ++ F))
    have path : Runs (y.code.before x.code) cd (stack ρ ++ F)
        (place ((v.split (w.split ρ).1).2, (v.split (w.split ρ).1).1, (w.split ρ).2))
        (y.gas + x.gas) := by
      rw [eq]
      intro _ _ _ t pc
      exact Runs.then first next t pc
    dsimp only [Producer.evalVal, enc]
    rw [cat (enc A _)]
    exact Runs.reindex path rfl e world placed⟩

def padding (h : Nat) : (n : Nat) → Closed h (h+n)
  | 0 => .skip
  | n+1 => .before (padding h n) .push0

theorem runPadding {cd : CallData} {s : List Nat} (hs : s.length = h) (n : Nat) :
    Runs (padding h n) cd s (zeros n ++ s) (n*2) := by
  induction n with
  | zero =>
    intro _ _ _ w p
    cases p.skip
    exact .refl _
  | succ n ih =>
    rw [Nat.succ_mul]
    intro _ _ _ w p
    exact Runs.then ih (Runs.push0 (pushed (zlen n) hs)) w p

def tagWord (h : Nat) : Bool → Closed h (h + 1)
  | false => .push0
  | true => .push ⟨0, by decide⟩ 1

theorem runTag {cd : CallData} {s : List Nat} (hs : s.length = h) (b : Bool) :
    Runs (tagWord h b) cd s (b.toNat :: s) (if b then 3 else 2) := by
  cases b
  · exact Runs.push0 hs
  · exact Runs.push ⟨0, by decide⟩ 1 hs

/-- Pad a sum precisely to the larger alternative, immediately below the tag. -/
private def Feed.injection {w : Cover Γ Γ₁ Θ} {p : Producer L A Γ}
    (x : Feed ops p w h) (q : Producer L B Γ) (tag : Bool) (n : Nat)
    (size : width A + n + 1 = width B)
    (encoded : ∀ ρ, enc B (q.evalVal V ops ρ) =
      tag.toNat :: (zeros n ++ enc A (p.evalVal V ops ρ))) :
    Feed ops q w h :=
  let e : height h Γ₁ + width A + n + 1 = height h Γ₁ + width B := by
    rw [Nat.add_assoc (height h Γ₁) (width A) n, Nat.add_assoc, size]
  let f := x.code.before (padding _ n)
  ⟨cast (congr (congrArg Closed rfl) e) (f.before (tagWord _ tag)),
    x.gas + n*2 + (if tag then 3 else 2), by
    intro cd F hf ρ _ _ _ world placed
    rw [encoded, List.cons_append, cat]
    let r := w.split ρ
    have payload := pushed (encLength A (p.evalVal V ops r.1)) (heightLen hf r.2)
    exact Runs.reindex (Runs.then (Runs.then (x.sound cd hf ρ) (runPadding payload n))
      (runTag (pushed (zlen n) payload) tag)) rfl e world placed⟩

theorem tagSize {a b : Nat} (le : a ≤ b) : a + (b-a) + 1 = b + 1 :=
  congrArg Nat.succ ((Nat.add_comm _ _).trans (diffAdd le))

set_option backward.match.sparseCases false in
/-- Descents and resumptions both yield to the trampoline. A producer compiles
once for a given continuation support and frame height. -/
def producer {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops) :
    {A : Ty L.Base} → {Γ Γ₁ Θ : Ctx L.Base} → (p : Producer L A Γ) → (w : Cover Γ Γ₁ Θ) →
    (h : Nat) → (Feed ops p w h → Search α) → Search α
  | _, _, _, _, .var, w, h, done =>
    match divide w h with
    | some x => .more fun _ => done (Feed.var x)
    | none => reject path .stackReach
  | _, _, _, _, .unit, w, h, done => .more fun _ => done (Feed.unit ops w h)
  | _, _, Γ₁, _, .prim op p, w, h, done =>
    match compiler op (height h Γ₁) with
    | none => reject path .unsupportedPureOp
    | some f => .more fun _ =>
      producer path compiler p w h fun x => .more fun _ => done (x.prim f)
  | .tensor _ B, _, _, _, .pair p v q, w, h, done =>
    let u := v.flip.assoc w
    .more fun _ => producer path compiler p (.right (x := B) u.2.2) h fun x =>
      .more fun _ => producer path compiler q u.2.1 h fun y =>
        .more fun _ => done (Feed.pair (v := v) (w := w) x y)
  | .sum _ B, _, _, _, .inl p, w, h, done =>
    .more fun _ => producer path compiler p w h fun x => .more fun _ =>
      done (x.injection (.inl p) false _ (tagSize (maxL _ (width B))) (fun _ => rfl))
  | .sum A _, _, _, _, .inr p, w, h, done =>
    .more fun _ => producer path compiler p w h fun x => .more fun _ =>
      done (x.injection (.inr p) true _ (tagSize (maxR (width A) _)) (fun _ => rfl))

end Sonatina.Typed.Lower
