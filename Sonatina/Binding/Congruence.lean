import Sonatina.Binding.Tree

/-!
# Open wiring agreement under a join

Agreement is stable under pointwise changes of the supplied environments.
The sibling's jumps can therefore use an entry of the replacement, and
an escaping jump in the replacement can use an entry of the sibling.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u b v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {F G T : Frontier S} {L R K : Interface S}
  {x : S} {Y : Type v} {Body : Interface S → Type b}

namespace Wiring

structure Agrees (l r : Wiring F K x Y) where
  enter : {e e' : F.defs x → Y} → Homotopy e e' → Homotopy (l.enter e) (r.enter e')
  jump : {e e' : F.defs x → Y} → {z z' : Elem x K.imports → Y} →
    Homotopy e e' → Homotopy z z' → Homotopy (l.jump e z) (r.jump e' z')

variable {l l' : Wiring F L x Y} {r r' : Wiring G R x Y}

def casesSame {A B : Type u} {a a' : A → Y} {b b' : B → Y}
    (p : Homotopy a a') (q : Homotopy b b') :
    Homotopy (Sum.elim a b) (Sum.elim a' b')
  | .inl i => p i
  | .inr i => q i

def Agrees.join (s : Partition F G T) (w : Comp L R K)
    (a : Agrees l l') (b : Agrees r r') :
    Agrees (Wiring.join s w l r) (Wiring.join s w l' r') where
  enter h i :=
    casesSame (a.enter (fun j => h ((s.defs x).inv (.inl j))))
      (b.enter (fun j => h ((s.defs x).inv (.inr j)))) (w.expose i)
  jump h k i :=
    let hl := fun j => h ((s.defs x).inv (.inl j))
    let hr := fun j => h ((s.defs x).inv (.inr j))
    casesSame (a.jump hl (fun j => casesSame (b.enter hr) k (w.left j)))
      (b.jump hr (fun j => casesSame (a.enter hl) k (w.right j))) ((s.uses x).to i)

end Wiring

namespace Tree

/-- Compare wiring at the fixed leaf numbering. Destinations have the
universe of the occurrences so that the comparison can observe their
identity. It can subsequently be mapped to arbitrary address types. -/
def Agrees (l r : Tree Body F K) :=
  (x : S) → (Y : Type u) → Wiring.Agrees (l.eval x Y) (r.eval x Y)

def stable (x : S) (Y : Type v) : {F : Frontier S} → {K : Interface S} →
    (t : Tree Body F K) → Wiring.Agrees (t.eval x Y) (t.eval x Y)
  | _, _, .leaf _ => ⟨fun h => h, fun _ k => k⟩
  | _, _, .join p w l r => Wiring.Agrees.join p w (l.stable x Y) (r.stable x Y)

namespace Agrees

def refl (l : Tree Body F K) : Agrees l l := fun x Y => l.stable x Y

def join {a a' : Tree Body F L} {b b' : Tree Body G R} (s : Partition F G T) (w : Comp L R K)
    (l : Agrees a a') (r : Agrees b b') :
    Agrees (.join s w a b) (.join s w a' b') :=
  fun x Y => Wiring.Agrees.join s w (l x Y) (r x Y)

variable {a b c : Tree Body F K}

def trans (p : Agrees a b) (q : Agrees b c) : Agrees a c :=
  fun x Y => {
    enter := fun h i => ((p x Y).enter h i).trans ((q x Y).enter (.refl _) i)
    jump := fun h k i => ((p x Y).jump h k i).trans ((q x Y).jump (.refl _) (.refl _) i) }

def symm (p : Agrees a b) : Agrees b a :=
  fun x Y => {
    enter := fun h i => ((p x Y).enter h.symm i).symm
    jump := fun h k i => ((p x Y).jump h.symm k.symm i).symm }

def route (p : Agrees a b) (x : S) : Homotopy (a.route x) (b.route x) :=
  let h := p x (Target F K x)
  Wiring.casesSame (h.jump (.refl _) (.refl _)) (h.enter (.refl _))

end Agrees
end Tree

end Sonatina.Binding
