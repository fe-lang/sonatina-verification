import Sonatina.Analysis.Discover

/-!
# Discovering reuse and tail sharing on a Boolean fork

The recognizer checks the discriminant occurrence, both branch supports,
the return ports and the common typed symbol. Branch interiors may differ.
The transformations use only the sequent laws, independently of the
interpretation and cost of any symbol.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent.Fork
open Prelude Binding

universe s p e v c

variable {L : Sig.{s,p,e}} {I A T : Ty L.Base} {D : Ctx L.Base}

private abbrev Bit (S : Type s) : Ty S := .sum .one .one

private def arm (p : Producer L T [I]) : Consumer L .one (T :: D) [I] :=
  .drop (.cut p (.left .nil) (.covar .here))

private def fork (l r : Producer L T [I]) : Command L (T :: D) [I,Bit L.Base] :=
  .cut .var (.right (.left .nil)) (.caseSum (arm l) (.both .nil) (arm r))

private structure Arms (d : Command L (T :: D) [I, Bit L.Base]) where
  l : Producer L T [I]
  r : Producer L T [I]
  rebuild : d = fork l r

set_option backward.match.sparseCases false in
private def branch (k : Consumer L .one (T :: D) [I]) :
    Option {p : Producer L T [I] // k = arm p} :=
  match k with
  | .drop (.cut p (.left .nil) (.covar .here)) => some ⟨p,rfl⟩
  | _ => none

set_option backward.match.sparseCases false in
private def arms (d : Command L (T :: D) [I, Bit L.Base]) : Option (Arms d) :=
  match d with
  | .cut .var (.right (.left .nil)) (.caseSum l (.both .nil) r) => do
    let ⟨x,hl⟩ ← branch l
    let ⟨y,hr⟩ ← branch r
    return ⟨x,y,by rw [hl,hr]; rfl⟩
  | _ => none

private structure Prefix (p : Producer L T [I]) where
  mid : Ty L.Base
  head : L.Pure I mid
  rest : Producer L T [mid]
  sound : ∀ (V : L.Base → Type v) (ops : PureOp L V) (x : Val V I),
    p.evalVal V ops (x,⟨⟩) = rest.evalVal V ops (ops head x,⟨⟩)

set_option backward.match.sparseCases false in
private def initial {I : Ty L.Base} :
    {T : Ty L.Base} → {Γ : Ctx L.Base} → (p : Producer L T Γ) →
    (h : Γ = [I]) → Option (Prefix.{s,p,e,v} (h ▸ p : Producer L T [I]))
  | _, _, .prim f .var, rfl => some ⟨_,f,.var,fun _ _ _ => rfl⟩
  | _, _, .prim f p, h => by
    refine (initial p h).map fun x => ?_
    cases h
    exact ⟨x.mid,x.head,.prim f x.rest,fun V ops a => congrArg (ops f) (x.sound V ops a)⟩
  | _, _, _, _ => none

variable (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- Compare symbols syntactically after checking their argument and result types. -/
abbrev Same (L : Sig) := ∀ {A B}, DecidableEq (L.Pure A B)

open Contextual

private def merge {p q : Producer L T [I]} (x : Prefix.{s,p,e,v} p) (y : Prefix.{s,p,e,v} q)
    (h : x.mid = y.mid) (same : Same L) :
    Option (Candidate (Tests.ofModel M) (fork (D := D) p q)) := by
  rcases x with ⟨X,f,l,hl⟩
  rcases y with ⟨Y,g,r,hr⟩
  change X = Y at h
  cases h
  cases same f g with
  | isFalse _ => exact none
  | isTrue eq =>
    cases eq
    refine some ⟨.cut (.prim f .var) (.left (.right .nil)) (.muTilde (fork l r)),?_⟩
    intro ρ
    have move := Command.cutCase M (.prim f .var) (.left (.right .nil))
      (.var (L := L) (A := Bit L.Base)) (.left .nil) (arm (D := D) l) .nil (arm r) ρ
    apply M.symm
    refine M.trans move (M.ofEq ?_)
    rcases ρ with ⟨a, (b | b), _⟩
    · exact congrArg (fun z => M.ret (ExitVal.inject (D := T :: D) .here z)) (hl _ M.pureOp a).symm
    · exact congrArg (fun z => M.ret (ExitVal.inject (D := T :: D) .here z)) (hr _ M.pureOp a).symm

variable [DecidableEq L.Base]

private def hoistAt (same : Same L) (d : Command L (T :: D) [I,Bit L.Base]) :
    Option (Candidate (Tests.ofModel M) d) := by
  refine (arms d).bind fun a => ?_
  rcases a with ⟨p,q,eq⟩
  cases eq
  refine (initial p rfl).bind fun l => (initial q rfl).bind fun r => ?_
  by_cases h : l.mid = r.mid
  · exact merge M (D := D) l r h same
  · exact none

private def finish (f : L.Pure A T) : Consumer L A [T] [] :=
  .muTilde (.cut (.prim f .var) (.left .nil) (.covar .here))

private def factorCommon (f : L.Pure A T) (x y : Producer L A [I]) :
    Candidate (Tests.ofModel M) (fork (D := []) (.prim f x) (.prim f y)) :=
  ⟨.join (fork x y) (.left (.left .nil)) (finish f), by
    intro ρ
    refine M.trans ?_ (Command.factorJoin M (.var (A := Bit L.Base))
      (.right (.left .nil)) (arm x) (.both .nil) (arm y) (.left (.left .nil)) (finish f) ρ)
    rcases ρ with ⟨z, (tag | tag), _⟩
    · exact Command.tailPeel M f x (.left .nil) (.covar (.here (xs := []))) (z,⟨⟩)
    · exact Command.tailPeel M f y (.left .nil) (.covar (.here (xs := []))) (z,⟨⟩)⟩

/-- Peel and merge matching outer primitives. Both arms must return to
the singleton exit with the same argument type for the shared handler. -/
def factor (same : Same L) (d : Command L [T] [I,Bit L.Base]) :
    Option (Candidate (Tests.ofModel M) d) := by
  refine (arms d).bind fun branch => ?_
  rcases branch with ⟨x,y,e⟩
  cases e
  cases x with
  | prim f p =>
    rename_i A
    cases y with
    | prim g q =>
      rename_i B
      by_cases h : A = B
      · cases h
        cases same f g with
        | isFalse _ => exact none
        | isTrue eq => cases eq; exact some (factorCommon M f p q)
      · exact none
    | _ => exact none
  | _ => exact none

set_option backward.match.sparseCases false in
/-- Hoist a common innermost unary operation at the input fork or under
an already shared return suffix. The join handler remains unchanged. -/
def hoist (same : Same L) (d : Command L [T] [I,Bit L.Base]) :
    Option (Candidate (Tests.ofModel M) d) :=
  match d with
  | .join body (.left (.left .nil)) k =>
    let path := Context.push Context.hole (Frame.joinLeft (.left (.left .nil)) k)
    (hoistAt M same body).map (Discover.lift M path)
  | d => hoistAt M same d

end Sonatina.Sequent.Fork
