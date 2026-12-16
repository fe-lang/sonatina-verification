import Sonatina.Analysis.Sharing

/-!
# Continuation sharing with and without a common implementation
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p o a i w

namespace Sonatina.Checks.Sharing

open Prelude Prelude.Container Sonatina.Contextual Sonatina.Sharing

/-- The reverse label map would have to send one label to both original destinations. -/
theorem noSplit {C : Container.{s, p}} {O : Type o} {old : Bool → Section C} {body : Section C}
    {p : Bool → C.Shape → Type a} {obs : Bool → (x : C.Shape) → C.Pos x → O}
    (a : Arrow p obs (single Bool body) (duplicated old)) : False :=
  Bool.noConfusion ((a.commutes true).symm.trans (a.commutes false))

abbrev bit : Container where
  Shape := Bool
  Pos _ := Bool

def requireBit (i : Bool) : DepPoly bit where
  Pre _ := Unit
  Post _ _ y := PLift (y = i)

/-- Each original body exists. -/
def separate (i : Bool) : Evidence (requireBit i) (fun _ => i) := fun _ _ => ⟨rfl⟩

/-- Same entry shape, same real input, incompatible demands. -/
theorem cannotShare (body : Section bit) : Evidence (shared requireBit) body → False :=
  fun h => Bool.noConfusion ((h false ⟨true, ()⟩).down.symm.trans (h false ⟨false, ()⟩).down)

/-- If each incoming edge supplies its own bit as data, a single body suffices. -/
def admitted (i x : Bool) : Type := PLift (x = i)

theorem canShare :
    Equivalent (tests (C := bit) admitted (fun _ _ v => v))
      (fun i _ => i) (fun _ x => x) :=
  sound (C := bit) admitted (fun _ _ v => v) (fun i _ => i) (fun x => x)
    (fun _ c => ⟨c.2.down.symm⟩)

def checkedMerge :
    Arrow (C := bit) admitted (fun _ _ v => v)
      (duplicated (fun i _ => i)) (single Bool (fun x => x)) :=
  share _ _ (complete (C := bit) admitted (fun _ _ v => v) _ _ canShare)

/-! ## Every pair can share, yet the three sites cannot share together

Each site tests whether the output equals its own tag. Its original code returns
the next tag, so the required observation is false. The body sees only unit.
-/

inductive Tag where
  | a | b | c

open Tag

abbrev call : Container where
  Shape := Unit
  Pos _ := Tag

def emit (t : Tag) : Section call := fun _ => t

def nextTag : Tag → Tag
  | a => b
  | b => c
  | c => a

def sees : Tag → Tag → Bool
  | a => fun t => match t with | a => true  | b => false | c => false
  | b => fun t => match t with | a => false | b => true  | c => false
  | c => fun t => match t with | a => false | b => false | c => true

variable {I : Type i}

def original (site : I → Tag) (i : I) := emit (nextTag (site i))

def observer (site : I → Tag) (i : I) (_ : Unit) := sees (site i)

def needs (site : I → Tag) :=
  shared (obligation (C := call) (fun _ _ => Unit) (observer site) (original site))

def agrees (i t : Tag) : Type := PLift (sees i (nextTag i) = sees i t)

def checkSite (i t : Tag) : Dec (agrees i t) :=
  Dec.ofDecidable (sees i (nextTag i) = sees i t)

def checkAll (site : I → Tag) (t : Tag) (d : Dec ((i : I) → agrees (site i) t)) :
    Dec (Evidence (needs site) (emit t)) :=
  d.map (fun h _ pre => h pre.1) (fun h i => h () ⟨i, ()⟩)

def checkPair (site : Bool → Tag) (t : Tag) : Dec (Evidence (needs site) (emit t)) :=
  checkAll site t (((checkSite (site false) t).product (checkSite (site true) t)).map
    (fun h i => match i with | false => h.1 | true => h.2)
    (fun h => ⟨h false, h true⟩))

def checkTriple (t : Tag) : Dec (Evidence (needs (I := Tag) id) (emit t)) :=
  checkAll id t (((checkSite a t).product ((checkSite b t).product (checkSite c t))).map
    (fun h i => match i with | a => h.1 | b => h.2.1 | c => h.2.2)
    (fun h => ⟨h a, h b, h c⟩))

def pool := [a, b, c]

def pairSites (left right : Tag) (i : Bool) : Tag := if i then right else left

def tryPair (left right : Tag) :=
  select (run := emit) (spec := needs (pairSites left right))
    (checkPair (pairSites left right)) pool

def chosen {s : DepPoly call} (d : Dec (Selection emit s pool)) : Option Tag :=
  match d with
  | .yes w => some w.1.code
  | .no _ => none

theorem ab : chosen (tryPair a b) = some c := rfl
theorem bc : chosen (tryPair b c) = some a := rfl
theorem ca : chosen (tryPair c a) = some b := rfl

def triple := select (run := emit) (spec := needs (I := Tag) id) checkTriple pool

theorem rejected : triple.isYes = false := rfl

/-- Use the evidence returned by search to justify the change of destinations. -/
def extract {W : Type w} (d : Dec W) : d.isYes = true → W :=
  match d with
  | .yes w => fun _ => w
  | .no _ => fun h => nomatch h

def selectedAB := (extract (tryPair a b) rfl).1

def mergeAB :
    Arrow (C := call) (fun _ _ => Unit) (observer (pairSites a b))
      (duplicated (original (pairSites a b))) (single Bool (emit c)) :=
  selectedAB.mergeArrow

/-- The obstruction holds for any total provider, independently of the candidate pool. -/
theorem conflicts (t : Tag) : agrees t t → False :=
  match t with
  | a | b | c => fun h => Bool.noConfusion h.down

theorem impossible (body : Section call) : Evidence (needs (I := Tag) id) body → False :=
  fun h => conflicts (body ()) (h () ⟨body (), ()⟩)

/-! A first step can coalesce a and b, leaving c alone. The second step would
contradict the original observations, by composition with the first step. -/

def group : Tag → Bool
  | a | b => false
  | c => true

def bodies : Bool → Section call
  | false => emit selectedAB.code
  | true => emit a

abbrev source := duplicated (original (I := Tag) id)
abbrev partialMerge : Layout Tag call := ⟨Bool, group, bodies⟩
abbrev req := obligation (C := call) (fun _ _ => Unit) (observer (I := Tag) id) source.run

def siteProof (i : Tag) : Evidence (req i) (bodies (group i)) :=
  match i with
  | a => fun x pre => selectedAB.evidence x ⟨false, pre⟩
  | b => fun x pre => selectedAB.evidence x ⟨true, pre⟩
  | c => fun _ _ => ⟨rfl⟩

abbrev Change := Arrow (C := call) (I := Tag) (fun _ _ => Unit) (observer id)

def firstStep : Change source partialMerge :=
  regroup source group bodies (gatherAt group (S := req) (bodies := bodies) siteProof)

theorem noSecondStep (body : Section call) : Change partialMerge (single Tag body) → False :=
  fun step => impossible body (complete (C := call) (fun _ _ => Unit)
    (observer id) source.run body (firstStep.trans step).correct)

end Sonatina.Checks.Sharing
