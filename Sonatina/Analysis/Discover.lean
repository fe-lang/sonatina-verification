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
variable {L : Sig.{s,p,e}} {Γ Γ₁ Δ Ω : Ctx L.Base}
    (M : LawfulElgotModel.{s,p,e,v,m} L)

def lift (k : Context L (.cmd Δ) Γ (.cmd Ω) Γ₁) {d : Command L Γ Δ}
    (x : Candidate (.ofExactModel M) d) : Candidate (.ofExactModel M) (k.plug d) :=
  ⟨k.plug x.term,k.plugCongr M x.correct⟩

/-- Finite runs at a closed source transfer to the actual chosen term.
The test family also refutes introductions of new runs. -/
theorem runSelectedExact {V : L.Base → Type v} {R : Type r} {Err : Type err}
    (machine : Container.Machine (Eff L.Base L.Eff V) R Err) (ops : PureOp L V)
    {source : Command L [] Δ}
    (pool : List (Candidate (.ofExactModel (LawfulElgotModel.rel machine ops)) source))
    (cost : Command L [] Δ → Nat) (s : R) (out : Relational.Out R Err (ExitVal V Δ)) :
    Nonempty (source.eval (ElgotModel.rel machine ops) ⟨⟩ s out) ↔
    Nonempty ((Candidate.choose cost pool).winner.term.eval (ElgotModel.rel machine ops) ⟨⟩ s out) :=
  (Candidate.choose cost pool).winner.correct ⟨⟩ s out

/-- Costing the thinned syntax still compares runs on the entire advertised
interface. A surviving exit is re-injected at its original occurrence. -/
theorem runSelected {V : L.Base → Type v} {R : Type r} {Err : Type err}
    (machine : Container.Machine (Eff L.Base L.Eff V) R Err) (ops : PureOp L V)
    {source : BiThinned (Command L) Γ Δ}
    (pool : List (Candidate (.ofModel (LawfulElgotModel.rel machine ops)) source))
    (cost : BiThinned (Command L) Γ Δ → Nat) (ρ : Env V Γ) :
    let d := (Candidate.choose cost pool).winner.term
    Relational.Agree
      (source.term.evalIn (ElgotModel.rel machine ops) source.thinΔ (source.thinΓ.select ρ))
      (d.term.evalIn (ElgotModel.rel machine ops) d.thinΔ (d.thinΓ.select ρ)) :=
  (Candidate.choose cost pool).winner.correct ρ

/-- Local checks may tighten their support. The path to the root recovers
the surviving binders, leaving two embeddings into the original interface. -/
abbrev Edit (d : Command L Γ Δ) :=
  {t : BiThinned (Command L) Γ Δ // (Judgment.cmd Δ).Agrees M d t}

abbrev Rule := ∀ {Γ Δ : Ctx L.Base}, (d : Command L Γ Δ) → Option (Edit M d)

def exactEdit {d e : Command L Γ Δ}
    (eq : ∀ ρ, M.Rel (d.eval M.toElgotModel ρ) (e.eval M.toElgotModel ρ)) : Edit M d :=
  ⟨.full e,by
    intro ρ
    dsimp only [BiThinned.full]
    rw [Thin.selectId]
    exact eq ρ⟩

/-- Plug a local reduction, allowing each enclosing binder to disappear
when its head is no longer present in the surviving support. -/
def plug (k : Context L (.cmd Δ) Γ (.cmd Ω) Γ₁) {d : Command L Γ Δ} (x : Edit M d) :
    Edit M (k.plug d) :=
  ⟨k.plugThinned x.val,k.plugThinnedCongr M x.property⟩

/-- Relate the new candidate on its *original* interface. The two embeddings
compose in opposite semantic directions, even after earlier edits. -/
def close (source : BiThinned (Command L) Γ Δ) (x : Edit M source.term) :
    Candidate (.ofModel M) source :=
  ⟨⟨_, x.val.thinΓ.comp source.thinΓ, _, x.val.thinΔ.comp source.thinΔ, x.val.term⟩, by
    intro ρ
    have ok := Command.agreesIn M (d := source.term) (y := x.val) x.property
      source.thinΔ (source.thinΓ.select ρ)
    rw [← Thin.selectComp] at ok
    exact ok⟩

/-- The exact-target adapter can only consume full supports. A successful
view recovers the identity embedding by pattern matching. -/
private inductive Full {S : Type s} : {X Y : List S} → Thin X Y → Type s where
  | id (X : List S) : Full (Thin.id X)

private def view {S : Type s} : {X Y : List S} → (t : Thin X Y) → Option (Full t)
  | _, _, .nil => some (.id _)
  | _, _, .skip _ => none
  | _, _, .keep t =>
    match view t with
    | some (.id _) => some (.id _)
    | none => none

private def exactCandidate {d : Command L Γ Δ} (x : Edit M d) :
    Option (Candidate (.ofExactModel M) d) := by
  rcases x with ⟨⟨_, g, _, e, d'⟩,ok⟩
  cases view g with
  | none => exact none
  | some full =>
    cases full
    cases view e with
    | none => exact none
    | some full =>
      cases full
      refine some ⟨d', ?_⟩
      intro ρ
      have h := ok ρ
      dsimp only at h
      rw [Thin.selectId] at h
      exact h

namespace Rule

set_option backward.match.sparseCases false in
private def redex : {Γ Δ : Ctx L.Base} → Command L Γ Δ → Bool
  | _, _, .cut _ _ (.drop _) => true
  | _, _, .cut p _ (.muTilde _) => p.isVal
  | _, _, .cut (.inl _) _ (.caseSum _ _ _ _) => true
  | _, _, .cut (.inr _) _ (.caseSum _ _ _ _) => true
  | _, _, .cut (.pair x _ y) _ (.splitBoth _) => x.isVal && y.isVal
  | _, _, .cut (.pair x _ _) _ (.splitFst _) => x.isVal
  | _, _, .cut (.pair _ _ y) _ (.splitSnd _) => y.isVal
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
  | _, _, .cut p w (.loop k) => some (exactEdit M (Command.loopUnroll2 M p w k))
  | _, _, _ => none

set_option backward.match.sparseCases false in
def splitJoin : Rule M
  | _, _, .join (.cut p w (.caseSum l c (.both e) r)) z o k =>
    some (exactEdit M (Command.joinCase M p w ⟨l, c, e, r⟩ z o k))
  | _, _, _ => none

set_option backward.match.sparseCases false in
def peel : Rule M
  | _, _, .cut (.prim op p) w k => some (exactEdit M (Command.tailPeel M op p w k))
  | _, _, _ => none

set_option backward.match.sparseCases false in
def sink : Rule M
  | _, _, .cut p w (.muTilde (.cut q (.right z) (.caseSum l (.both c) e r))) =>
    some (exactEdit M (Command.cutCase M p w q z l e c r))
  | _, _, .cut p w (.muTilde (.cut q (.right z) (.caseSum l (.left c) e r))) =>
    some (exactEdit M (Command.cutCaseLeft M p w q z l e c r))
  | _, _, .cut p w (.muTilde (.cut q (.right z) (.caseSum l (.right c) e r))) =>
    some (exactEdit M (Command.cutCaseRight M p w q z l e c r))
  | _, _, _ => none

end Rule
end Sonatina.Discover

namespace Sonatina.Discover
open Prelude Contextual Binding Sequent

universe s p e o t v m
variable {L : Sig.{s,p,e}} {Θ Ω : Ctx L.Base} {O : Type o}
    (Answer : Command L Θ Ω → Type o)

abbrev Visit := ∀ {Γ Δ : Ctx L.Base} (k : Context L (.cmd Δ) Γ (.cmd Ω) Θ)
    (d : Command L Γ Δ), List (Answer (k.plug d))

private def up {I J : Judgment L} {Γ Γ₁ : Ctx L.Base}
    (f : Frame L I Γ J Γ₁) (k : Context L J Γ₁ (.cmd Ω) Θ) (x : I.Term Γ)
    (cs : List (Answer (((Context.push .hole f).comp k).plug x))) :
    List (Answer (k.plug (f.plug x))) :=
  Context.plug_comp (.push .hole f) k x ▸ cs

variable (visit : Visit Answer)

mutual
private def walkC : ∀ {Γ Δ : Ctx L.Base} (k : Context L (.cmd Δ) Γ (.cmd Ω) Θ)
    (d : Command L Γ Δ), List (Answer (k.plug d))
  | _, _, k, .cut p w y =>
    List.append (visit k (.cut p w y)) <|
    up Answer (.cut p w) k y (walkK ((Context.push .hole (.cut p w)).comp k) y)
  | _, _, k, .perform op p w y =>
    List.append (visit k (.perform op p w y)) <|
    up Answer (.perform op p w) k y (walkK ((Context.push .hole (.perform op p w)).comp k) y)
  | _, _, k, .join d w e y =>
    List.append (visit k (.join d w e y)) <|
    List.append (up Answer (.joinLeft w e y) k d (walkC ((Context.push .hole (.joinLeft w e y)).comp k) d)) <|
    up Answer (.joinRight d w e) k y (walkK ((Context.push .hole (.joinRight d w e)).comp k) y)

private def walkK : ∀ {A : Ty L.Base} {Γ Δ : Ctx L.Base} (k : Context L (.cns A Δ) Γ (.cmd Ω) Θ)
    (y : Consumer L A Γ Δ), List (Answer (k.plug y))
  | _, _, _, _, .absurd => []
  | _, _, _, _, .covar => []
  | _, _, _, k, .muTilde d =>
    up Answer (.muTilde) k d (walkC ((Context.push .hole (.muTilde)).comp k) d)
  | _, _, _, k, .drop d =>
    up Answer (.drop) k d (walkC ((Context.push .hole (.drop)).comp k) d)
  | _, _, _, k, .loop body =>
    up Answer .loop k body (walkK ((Context.push .hole .loop).comp k) body)
  | _, _, _, k, .splitBoth d =>
    up Answer .splitBoth k d (walkC ((Context.push .hole .splitBoth).comp k) d)
  | _, _, _, k, .splitFst d =>
    up Answer .splitFst k d (walkC ((Context.push .hole .splitFst).comp k) d)
  | _, _, _, k, .splitSnd d =>
    up Answer .splitSnd k d (walkC ((Context.push .hole .splitSnd).comp k) d)
  | _, _, _, k, .caseSum l w e r =>
    List.append (up Answer (.caseLeft w e r) k l (walkK ((Context.push .hole (.caseLeft w e r)).comp k) l)) <|
    up Answer (.caseRight l w e) k r (walkK ((Context.push .hole (.caseRight l w e)).comp k) r)
end

/-- Custom clients can observe the plugged command before certifying an edit. -/
def walk (tests : Tests.{_,o,t} (Command L Θ Ω) O) (query : Visit (Candidate tests)) :
    Site tests := fun d => walkC _ query .hole d

variable (M : LawfulElgotModel.{s,p,e,v,m} L) (rule : Rule M)

/-- A single search through the syntax generates every successful edit
at its position, retaining both support embeddings. -/
private def edits (rule : Rule M) (d : Command L Θ Ω) : List (Edit M d) :=
  walkC (Edit M) (fun k e => ((rule e).map (plug M k)).toList) .hole d

def scan : Site (S := BiThinned (Command L) Θ Ω) (.ofModel M) :=
  fun source => (edits M rule source.term).map (close M source)

/-- Expose only exact commands to targets with a fixed input and exit ABI. -/
def scanExact : Site (S := Command L Θ Ω) (.ofExactModel M) :=
  fun source => (edits M rule source).filterMap (exactCandidate M)

end Sonatina.Discover
