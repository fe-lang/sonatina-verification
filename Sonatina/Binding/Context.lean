import Sonatina.Binding.Rewrite
import Sonatina.Core.Hole

/-!
# One-hole binding contexts

A context retains each partition, sibling, binding and orientation on the
path to the root. It operates both on syntax and on its interpretation.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u b v o

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {F G T : Frontier S} {A B Z : Interface S}
  {Body : Interface S → Type b}

inductive Context (Body : Interface S → Type b) (F : Frontier S) (A : Interface S) :
    Frontier S → Interface S → Type (max (u+1) b) where
  | here : Context Body F A F A
  | left {l r t i j k} : Partition l r t → Comp i j k →
      Context Body F A l i → Tree Body r j → Context Body F A t k
  | right {l r t i j k} : Partition l r t → Comp i j k →
      Tree Body l i → Context Body F A r j → Context Body F A t k

namespace Context

def plug : {T : Frontier S} → {Z : Interface S} → Context Body F A T Z →
    Tree Body F A → Tree Body T Z
  | _, _, .here, d => d
  | _, _, .left p w k b, d => .join p w (k.plug d) b
  | _, _, .right p w a k, d => .join p w a (k.plug d)

def eval (x : S) (Y : Type v) : {T : Frontier S} → {Z : Interface S} →
    Context Body F A T Z → Wiring F A x Y → Wiring T Z x Y
  | _, _, .here, d => d
  | _, _, .left p w k b, d => .join p w (k.eval x Y d) (b.eval x Y)
  | _, _, .right p w a k, d => .join p w (a.eval x Y) (k.eval x Y d)

/-- Evaluate a refill or interpret the context and supply the filler there. -/
def plugEval (x : S) (Y : Type v) : {T : Frontier S} → {Z : Interface S} →
    (k : Context Body F A T Z) → (d : Tree Body F A) →
    (k.plug d).eval x Y ≡ k.eval x Y (d.eval x Y)
  | _, _, .here, _ => .refl
  | _, _, .left p w k b, d =>
    Identity.cong (fun q => Wiring.join p w q (b.eval x Y)) (k.plugEval x Y d)
  | _, _, .right p w a k, d =>
    Identity.cong (Wiring.join p w (a.eval x Y)) (k.plugEval x Y d)

def compose : {T : Frontier S} → {Z : Interface S} → Context Body G B T Z →
    Context Body F A G B → Context Body F A T Z
  | _, _, .here, k => k
  | _, _, .left p w h b, k => .left p w (h.compose k) b
  | _, _, .right p w a h, k => .right p w a (h.compose k)

def plugCompose : {T : Frontier S} → {Z : Interface S} → (h : Context Body G B T Z) →
    (k : Context Body F A G B) → (d : Tree Body F A) →
    (h.compose k).plug d ≡ h.plug (k.plug d)
  | _, _, .here, _, _ => .refl
  | _, _, .left p w h b, k, d =>
    Identity.cong (fun t => Tree.join p w t b) (h.plugCompose k d)
  | _, _, .right p w a h, k, d =>
    Identity.cong (Tree.join p w a) (h.plugCompose k d)

open Sonatina.Contextual

/-- The induced observations compose from the outside in. -/
def pullCompose {O : Type o} (h : Context Body G B T Z) (k : Context Body F A G B)
    (tests : Tests (Tree Body T Z) O) (test : tests.Test) (d : Tree Body F A) :
    (tests.pull (h.compose k).plug).observe test d ≡
      ((tests.pull h.plug).pull k.plug).observe test d :=
  Identity.cong (tests.observe test) (h.plugCompose k d)

def admissible {O : Type o} (k : Context Body F A T Z) (x : S) (Y : Type v)
    (tests : Tests (Wiring T Z x Y) O) :
    Admissible ((tests.pull (k.eval x Y)).pull (fun d : Tree Body F A => d.eval x Y))
      (tests.pull (fun d : Tree Body T Z => d.eval x Y)) k.plug :=
  tests.pullSquare k.plug (fun d => d.eval x Y) (fun d => d.eval x Y)
    (k.eval x Y) (k.plugEval x Y)

variable {d : Tree Body F A}

/-- Instantiate the dependent wand with the original split at each ancestor. -/
def lift : {T : Frontier S} → {Z : Interface S} → (k : Context Body F A T Z) →
    d.Rewrite → (k.plug d).Rewrite
  | _, _, .here, p => p
  | _, _, .left s w k b, p =>
    Tree.Rewrite.under s (k.plug d) w b (k.lift p) (.keep b)
  | _, _, .right s w a k, p =>
    Tree.Rewrite.under s a w (k.plug d) (.keep a) (k.lift p)

def liftTerm : {T : Frontier S} → {Z : Interface S} → (k : Context Body F A T Z) →
    (p : d.Rewrite) → (k.lift p).term ≡ k.plug p.term
  | _, _, .here, _ => .refl
  | _, _, .left s w k b, p =>
    Identity.cong (fun r => Tree.join s w r b) (k.liftTerm p)
  | _, _, .right s w a k, p =>
    Identity.cong (Tree.join s w a) (k.liftTerm p)

end Context

namespace Tree

/-- A typed occurrence in an existing tree. The final two indices give the
frontier and open interface expected from any replacement. -/
inductive Position {Body : Interface S → Type b} :
    {T : Frontier S} → {Z : Interface S} → Tree Body T Z → Frontier S → Interface S →
      Type (max (u+1) b) where
  | here {f i} {d : Tree Body f i} : Position d f i
  | left {l r t i j k f a} {p : Partition l r t} {w : Comp i j k}
      {d : Tree Body l i} {s : Tree Body r j} :
      Position d f a → Position (.join p w d s) f a
  | right {l r t i j k f a} {p : Partition l r t} {w : Comp i j k}
      {s : Tree Body l i} {d : Tree Body r j} :
      Position d f a → Position (.join p w s d) f a

namespace Position

def focus : {T : Frontier S} → {Z : Interface S} → {d : Tree Body T Z} →
    Position d F A → (k : Context Body F A T Z) × Sonatina.Hole.Factor k.plug d
  | _, _, d, .here => ⟨.here, d, .refl⟩
  | _, _, .join p w _ s, .left i =>
    let f := i.focus
    ⟨.left p w f.1 s, f.2.original, Identity.cong (fun d => Tree.join p w d s) f.2.rebuild⟩
  | _, _, .join p w s _, .right i =>
    let f := i.focus
    ⟨.right p w s f.1, f.2.original, Identity.cong (Tree.join p w s) f.2.rebuild⟩

variable {d : Tree Body T Z}

/-- Retain the computed replacement and use reconstruction to align the
source of its certificate with the selected tree. -/
def replace (i : Position d F A) (p : i.focus.2.original.Rewrite) : Rewrite d :=
  let q := i.focus.1.lift p
  let h := i.focus.2.rebuild
  ⟨q.term, Identity.transport (fun t => Agrees t q.term) h q.same,
    Identity.transport (fun t => Homotopy t.leaves q.term.leaves) h q.bodies,
    fun x => (Identity.transport (fun t => Homotopy (t.binder x) (q.term.binder x)) h
      (q.binders x)),
    fun x => (Identity.transport (fun t => Homotopy (t.caller x) (q.term.caller x)) h
      (q.callers x))⟩

def replaceTerm (i : Position d F A) (p : i.focus.2.original.Rewrite) :
    (i.replace p).term ≡ i.focus.1.plug p.term :=
  i.focus.1.liftTerm p

end Position
end Tree

end Sonatina.Binding
