import Sonatina.Driver
import Sonatina.Sequent.Rel
import Sonatina.Sequent.Context

/-!
# Bounded discovery from typed rewrite sites

The generator supplies proposals in priority order. Only a successful check
can supply a candidate. A site can decline any input, including one reached
after a different edit. The unchanged program is always an option.
-/

set_option autoImplicit false
namespace Sonatina.Discover
open Prelude Contextual Sequent

universe s o t g c l i
variable {S : Type s} {O : Type o} {tests : Tests.{s,o,t} S O} {source : S}

abbrev Site (tests : Tests S O) := (d : S) → List (Candidate tests d)

/-- Proposal data has no authority to manufacture a certificate. -/
def checked {Proposal : Type i} (propose : S → List Proposal)
    (certify : (d : S) → Proposal → Option (Candidate tests d)) : Site tests :=
  fun d => (propose d).filterMap (certify d)

/-- Optimization and placement can share a search frontier. Changing the
placement coordinate alone preserves every source observation. -/
def retune {P : Type i} (tests : Tests S O) (policies : List P) :
    Site (tests.pull (Prod.snd (α := P))) :=
  fun d => policies.map fun policy => ⟨(policy,d.2),fun _ => tests.refl _⟩

def keepPolicy {P : Type i} (move : Site tests) :
    Site (tests.pull (Prod.snd (α := P))) :=
  fun d => (move d.2).map fun x => ⟨(d.1,x.term),x.correct⟩

def extend (site : Site tests) (c : Candidate tests source) : List (Candidate tests source) :=
  (site c.term).map c.compose

/-- A breadth-first frontier in site order. The implicit source is tried
first at every site. Each path makes at most one edit per supplied site. -/
def joint (tests : Tests S O) (source : S) (sites : List (Site tests)) :
    List (Candidate tests source) :=
  sites.foldl (fun pool site => pool ++ (site source ++ pool.flatMap (extend site))) []

/-- Independent depth-first enumeration for a finite reference search. -/
def exhaustive (tests : Tests S O) (source : S) :
    List (Site tests) → List (Candidate tests source)
  | [] => []
  | site :: sites =>
    exhaustive tests source sites ++ (site source).flatMap fun c =>
      c :: (exhaustive tests c.term sites).map c.compose

variable {Code : Type c} {Metrics : Type g}
    (T : Driver.Target.{s,c,g,l} S Code Metrics) (tests : Tests.{s,o,t} S O)
    (cost : Driver.Artifact T → Nat)

/-- Lift a certified source edit through lowering and checked emission. -/
def prepare (base : Driver.Artifact T) (pool : List (Candidate tests base.source)) :
    List (Driver.Eligible tests base) :=
  pool.filterMap (T.admit tests rfl)

/-- Commit at each site, retaining the proof from the very first source.
Reuse the incumbent and charge every new lowering attempt, including
ones that fail. The already prepared baseline is outside the budget. -/
def greedy (base : Driver.Artifact T) (sites : List (Site tests)) (budget : Nat) :
    Driver.Eligible tests base :=
  let init : Nat × Driver.Eligible tests base := (budget,Candidate.original _ _)
  (sites.foldl (fun state site =>
    let (left,old) := state
    let moves := (site old.term.source).take left
    let others := prepare T tests old.term moves
    (left - moves.length, old.compose (Candidate.choose cost others).winner)) init).2

/-- Apply the same lowering budget in frontier order. The site list bounds
the search depth independently of how many candidates are emitted. -/
def select (base : Driver.Artifact T) (sites : List (Site tests)) (budget : Nat) :=
  Candidate.choose cost (prepare T tests base ((joint tests base.source sites).take budget))

end Sonatina.Discover

namespace Sonatina.Discover
open Prelude Contextual Binding Sequent

universe s p e v m r err
variable {L : Sig.{s,p,e}} {Γ Δ D E : Ctx L.Base}
    (M : LawfulElgotModel.{s,p,e,v,m} L)

def lift (k : Context L (.cmd D) Γ (.cmd E) Δ) {d : Command L D Γ}
    (x : Candidate (.ofModel M) d) : Candidate (.ofModel M) (k.plug d) :=
  ⟨k.plug x.term,k.plugCongr M x.correct⟩

/-- Finite runs at a closed source transfer to the actual chosen term.
The test family also refutes introductions of new runs. -/
theorem runSelected {V : L.Base → Type v} {R : Type r} {Err : Type err}
    (machine : Container.Machine (Eff L V) R Err) (ops : PureOp L V)
    {source : Command L D []}
    (pool : List (Candidate (.ofModel (LawfulElgotModel.rel machine ops)) source))
    (cost : Command L D [] → Nat) (s : R) (out : Relational.Out R Err (ExitVal V D)) :
    Nonempty (source.eval (ElgotModel.rel machine ops) ⟨⟩ s out) ↔
    Nonempty ((Candidate.choose cost pool).winner.term.eval (ElgotModel.rel machine ops) ⟨⟩ s out) :=
  (Candidate.choose cost pool).winner.correct ⟨⟩ s out

/-- Local checks may tighten their support. The path to the root recovers
the surviving binders before comparing both external interfaces. -/
abbrev Edit (d : Command L D Γ) :=
  {t : BiThinned (Command L) D Γ // (Judgment.cmd D).Agrees M d t}

abbrev Rule := ∀ {D Γ : Ctx L.Base}, (d : Command L D Γ) → Option (Edit M d)

def exactEdit {d e : Command L D Γ}
    (eq : ∀ ρ, M.Rel (d.eval M.toElgotModel ρ) (e.eval M.toElgotModel ρ)) : Edit M d :=
  ⟨.full e,by
    intro ρ
    dsimp only [BiThinned.full]
    rw [Thin.selectId]
    exact eq ρ⟩

private def dense : {X Y : Ctx L.Base} → Thin X Y → Bool
  | _, _, .nil => true
  | _, _, .keep t => dense t
  | _, _, .skip _ => false

private theorem same {X Y : Ctx L.Base} (t : Thin X Y) (h : dense (L := L) t = true) :
    X = Y := by
  induction t with
  | nil => rfl
  | keep t ih => exact congrArg (List.cons _) (ih h)
  | skip => cases h

private theorem denseId {X Y : Ctx L.Base} (t : Thin X Y) (h : dense (L := L) t = true) :
    t = (same (L := L) t h).symm ▸ Thin.id Y := by
  induction t with
  | nil => rfl
  | keep t ih =>
    have e := same (L := L) t h
    cases e
    exact congrArg Thin.keep (ih h)
  | skip => cases h

/-- Shrinking internal binders is fine. At a command candidate's public
boundary both thinnings must still select the entire interface. -/
private def close {d : Command L D Γ} (t : Edit M d) :
    Option (Candidate (.ofModel M) d) :=
  if hd : dense (L := L) t.val.thinD then
    if hg : dense (L := L) t.val.thinG then
      some ⟨cast (congr (congrArg (Command L) (same (L := L) t.val.thinD hd))
          (same (L := L) t.val.thinG hg)) t.val.term, by
        rcases t with ⟨⟨Y,j,X,i,e⟩,ok⟩
        change dense (L := L) j = true at hd
        change dense (L := L) i = true at hg
        have ed := same (L := L) j hd
        have eg := same (L := L) i hg
        cases ed
        cases eg
        intro ρ
        have he := ok ρ
        dsimp only at he
        rw [denseId (L := L) j hd, denseId (L := L) i hg] at he
        change M.Rel _ (e.eval M.toElgotModel ((Thin.id Γ).select ρ)) at he
        rw [Thin.selectId] at he
        exact he⟩
    else none
  else none

def plug (k : Context L (.cmd D) Γ (.cmd E) Δ) {d : Command L D Γ} (x : Edit M d) :
    Option (Candidate (.ofModel M) (k.plug d)) :=
  close M ⟨k.plugThinned x.val,k.plugThinnedCongr M x.property⟩

namespace Rule

set_option backward.match.sparseCases false in
private def redex : {D Γ : Ctx L.Base} → Command L D Γ → Bool
  | _, _, .cut _ _ (.drop _) => true
  | _, _, .cut p _ (.muTilde _) => p.isVal
  | _, _, .cut (.inl _) _ (.caseSum _ _ _ _) => true
  | _, _, .cut (.inr _) _ (.caseSum _ _ _ _) => true
  | _, _, .cut (.pair x _ y) _ (.split _ _) => x.isVal && y.isVal
  | _, _, _ => false

def reduce : Rule M := fun d =>
  if redex d then some ⟨d.reduce, d.reduceSound M⟩ else none

set_option backward.match.sparseCases false in
/-- A proposed recomputation may duplicate work. The explicit cost filter
is independent of the HSub equality certificate. -/
def inlineCut (accept : Nat → Bool) : Rule M
  | _, _, .cut p w (.muTilde body) =>
    if accept p.primCount then
      some ⟨.ofInputs (hsubC body (.ofCut p w)), fun ρ => M.symm (Command.anfPeel M p w body ρ)⟩
    else none
  | _, _, _ => none

set_option backward.match.sparseCases false in
def unroll : Rule M
  | _, _, .loop p w k => some (exactEdit M (Command.loopUnroll2 M p w k))
  | _, _, _ => none

set_option backward.match.sparseCases false in
def splitJoin : Rule M
  | _, _, .join (.cut p w (.caseSum l (.both e) c r)) o z k =>
    some (exactEdit M (Command.joinCase M p w ⟨l, e, c, r⟩ o z k))
  | _, _, _ => none

set_option backward.match.sparseCases false in
def peel : Rule M
  | _, _, .cut (.prim op p) w k => some (exactEdit M (Command.tailPeel M op p w k))
  | _, _, _ => none

set_option backward.match.sparseCases false in
def sink : Rule M
  | _, _, .cut p w (.muTilde (.cut q (.right z) (.caseSum l e (.both c) r))) =>
    some (exactEdit M (Command.cutCase M p w q z l e c r))
  | _, _, .cut p w (.muTilde (.cut q (.right z) (.caseSum l e (.left c) r))) =>
    some (exactEdit M (Command.cutCaseLeft M p w q z l e c r))
  | _, _, .cut p w (.muTilde (.cut q (.right z) (.caseSum l e (.right c) r))) =>
    some (exactEdit M (Command.cutCaseRight M p w q z l e c r))
  | _, _, _ => none

end Rule
end Sonatina.Discover

namespace Sonatina.Discover
open Prelude Contextual Binding Sequent

universe s p e o t v m
variable {L : Sig.{s,p,e}} {E Θ : Ctx L.Base} {O : Type o}
    (tests : Tests.{_,o,t} (Command L E Θ) O)

abbrev Visit := ∀ {D Γ : Ctx L.Base} (k : Context L (.cmd D) Γ (.cmd E) Θ)
    (d : Command L D Γ), List (Candidate tests (k.plug d))

private def up {I J : Judgment L} {Γ Δ : Ctx L.Base}
    (f : Frame L I Γ J Δ) (k : Context L J Δ (.cmd E) Θ) (x : I.Term Γ)
    (cs : List (Candidate tests (((Context.push .hole f).comp k).plug x))) :
    List (Candidate tests (k.plug (f.plug x))) :=
  Context.plug_comp (.push .hole f) k x ▸ cs

variable (visit : Visit tests)

mutual
private def walkC : ∀ {D Γ : Ctx L.Base} (k : Context L (.cmd D) Γ (.cmd E) Θ)
    (d : Command L D Γ), List (Candidate tests (k.plug d))
  | _, _, k, .cut p w y =>
    List.append (visit k (.cut p w y)) <|
    up tests (.cut p w) k y (walkK ((Context.push .hole (.cut p w)).comp k) y)
  | _, _, k, .perform op p w y =>
    List.append (visit k (.perform op p w y)) <|
    up tests (.perform op p w) k y (walkK ((Context.push .hole (.perform op p w)).comp k) y)
  | _, _, k, .join d e w y =>
    List.append (visit k (.join d e w y)) <|
    List.append (up tests (.joinLeft e w y) k d (walkC ((Context.push .hole (.joinLeft e w y)).comp k) d)) <|
    up tests (.joinRight d e w) k y (walkK ((Context.push .hole (.joinRight d e w)).comp k) y)
  | _, _, k, .loop p w y =>
    List.append (visit k (.loop p w y)) <|
    up tests (.loop p w) k y (walkK ((Context.push .hole (.loop p w)).comp k) y)

private def walkK : ∀ {A : Ty L.Base} {D Γ : Ctx L.Base} (k : Context L (.cns A D) Γ (.cmd E) Θ)
    (y : Consumer L A D Γ), List (Candidate tests (k.plug y))
  | _, _, _, _, .absurd => []
  | _, _, _, _, .covar => []
  | _, _, _, k, .muTilde d =>
    up tests (.muTilde) k d (walkC ((Context.push .hole (.muTilde)).comp k) d)
  | _, _, _, k, .drop d =>
    up tests (.drop) k d (walkC ((Context.push .hole (.drop)).comp k) d)
  | _, _, _, k, .split z d =>
    up tests (.split z) k d (walkC ((Context.push .hole (.split z)).comp k) d)
  | _, _, _, k, .caseSum l e w r =>
    List.append (up tests (.caseLeft e w r) k l (walkK ((Context.push .hole (.caseLeft e w r)).comp k) l)) <|
    up tests (.caseRight l e w) k r (walkK ((Context.push .hole (.caseRight l e w)).comp k) r)
end

/-- Preorder search through all ten command and consumer frames. -/
def walk : Site tests := fun d => walkC tests visit .hole d

def scan (M : LawfulElgotModel.{s,p,e,v,m} L) (rule : Rule M) :
    Site (S := Command L E Θ) (.ofModel M) :=
  walk _ fun k d => ((rule d).bind (plug M k)).toList

end Sonatina.Discover
