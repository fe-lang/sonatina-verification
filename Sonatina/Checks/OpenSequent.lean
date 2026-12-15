import Sonatina.Sequent

/-!
# A cut with a re-exported entry and a residual jump

Ordinary entry asks an external predicate about the input word. Its first
answer path calls the local return clause, while the other escapes with
the same payload. Public entry starts at the clause without a request.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.OpenSequent

open Prelude Prelude.Container Sonatina.Binding Sonatina.Sequent
open scoped Prelude

abbrev Value (_ : Unit) := Nat
abbrev row := [()]
abbrev single := [row]
abbrev choices := [row, row]
abbrev labels : Labels Unit := ⟨single, single⟩
abbrev Msg := Message Value
abbrev Exit := Output Value single single

def word (n : Nat) : Msg single := ⟨⟨row, .here⟩, n, ⟨⟩⟩

def send (n : Nat) : Bool → Msg choices
  | true => ⟨⟨row, .here⟩, n, ⟨⟩⟩
  | false => ⟨⟨row, .there .here⟩, n, ⟨⟩⟩

def exact {X Y : Type} (f : X → Y) : Contract X Y where
  Pre _ := Unit
  Post x _ y := f x ≡ y

def localCall (n : Nat) := Nat.beq n 0

inductive Op : Option Unit → List Unit → Ports Unit → Type where
  | ask : Op (some ()) row choices
  | increment : Op none row single

def lang : Language (Option Unit) Value where
  Requests := Call Nat Bool
  assumes := exact localCall
  Op := Op
  spec
    | .ask => exact fun x => send x.1 (localCall x.1)
    | .increment => exact fun x => word (x.1 + 1)
  perform
    | .ask, x => .request x.1 fun b => .pure (send x.1 b)
    | .increment, x => .pure (word (x.1 + 1))
  correct
    | .ask => fun x _ => .request () fun _ h => .pure (Identity.cong (send x.1) h)
    | .increment => fun _ _ => .pure .refl

def binding : Comp (need choices) (offer single) labels :=
  ⟨.unbound [], ⟨.ordered (.right (.left .nil)), .ordered (.both .nil)⟩,
    .ordered (.right .nil), .ordered (.left .nil)⟩

def finish (n : Nat) : Bool → Exit
  | true => .inl (word n)
  | false => .inr (word n)

def expected : Input Value row single → Exit
  | .inl x => finish x.1 (localCall x.1)
  | .inr m => .inl m

def receiver : Consumer lang none single single (exact id) :=
  .ret fun _ _ => .refl

def resume (n : Nat) (b : Bool) :
    Output.Owes (V := Value) (Q := single) (Zs := single) (exact id)
      single (fun z => finish n b ≡ z) (Transfer.route (.straight choices) binding (send n b)) :=
  match b with
  | false => ⟨.refl⟩
  | true => ⟨(), fun _ eq => Identity.cong Sum.inl eq⟩

def link : Link (.straight choices) binding (lang.spec Op.ask)
    (exact id) (exact expected) where
  start _ _ := ()
  resume x _ _ h := by
    cases h
    exact resume x.1 (localCall x.1)
  enter
    | ⟨⟨_, .here⟩, _⟩, _ => ⟨(), fun _ eq => Identity.cong Sum.inl eq⟩
    | ⟨⟨_, .there i⟩, _⟩, _ => i.ofNil

def program : Code lang (some ()) row single labels (exact expected) :=
  .cut (PRSA.idRight (some ())) (.op Op.ask) (.straight choices) binding receiver link

def provider : Section lang.Requests := localCall

def verified (i : Input Value row single) :
    expected i ≡ (program.eval i).run provider :=
  program.verified.run (provider := provider) (fun _ _ => .refl) i ()

def ordinary (n : Nat) : Free.Agreement (program.eval (.inl ⟨n, ⟨⟩⟩))
    (.request n (fun b => .pure (finish n b))) :=
  .request (C := lang.Requests) n (fun b => by cases b <;> exact .pure .refl)

def bound : (program.eval (.inl ⟨0, ⟨⟩⟩)).run provider ≡ Sum.inl (word 0) := .refl
def escapes : (program.eval (.inl ⟨7, ⟨⟩⟩)).run provider ≡ Sum.inr (word 7) := .refl
def publicEntry (n : Nat) :
    program.eval (.inr (word n)) ≡ Free.pure (Sum.inl (word n)) := .refl

/-- Both jumps carry one word. Binding the other occurrence violates
the ordinary contract even though the re-export is unchanged. -/
def swapped : Comp (need choices) (offer single) labels :=
  { binding with bindRight := ⟨.ordered (.left (.right .nil)), .ordered (.both .nil)⟩ }

def rejectSwap (h : Link (.straight choices) swapped (lang.spec Op.ask)
    (exact id) (exact expected)) : Empty :=
  let bad : Code lang (some ()) row single labels (exact expected) :=
    .cut (PRSA.idRight (some ())) (.op Op.ask) (.straight choices) swapped receiver h
  let start : Input Value row single := .inl ⟨0, ⟨⟩⟩
  let impossible : expected start ≡ (bad.eval start).run provider :=
    bad.verified.run (provider := provider) (fun _ _ => .refl) start ()
  let escaped : (bad.eval start).run provider ≡ (Sum.inr (word 0) : Exit) := .refl
  let ordinaryOnly : Exit → Type := Sum.elim (fun _ => Unit) (fun _ => Empty)
  Identity.transport ordinaryOnly (impossible.trans escaped) ()

/-! ### Fallthrough runs the increment, a bound jump bypasses it -/

def increment : Input Value row single → Msg single
  | .inl x => word (x.1 + 1)
  | .inr m => m

def keep : Comp (need single) (offer single) (offer single) :=
  .reexport (.ordered (.both .nil))

def incrementLink : Link (.straight single) keep (lang.spec Op.increment)
    (exact id) (exact increment) where
  start _ _ := ()
  resume _ _ _ h := by cases h; exact ⟨(), fun _ eq => eq⟩
  enter
    | ⟨⟨_, .here⟩, _⟩, _ => ⟨(), fun _ eq => eq⟩
    | ⟨⟨_, .there i⟩, _⟩, _ => i.ofNil

def right : Code lang none row single (offer single) (exact increment) :=
  .cut (PRSA.idRight none) (.op Op.increment) (.straight single) keep receiver incrementLink

def flow : Forward labels (offer single) (offer choices) :=
  ⟨⟨⟨.ordered .nil, .ordered (.left .nil)⟩, .keep (.ordered (.both .nil)),
    .ordered (.left (.right .nil)), .ordered .nil⟩, fun i => i.ofNil⟩

def args : Args single row := ⟨⟨.here, ⟨⟩⟩, ⟨⟩⟩

def outcome (n : Nat) : Bool → Msg single
  | true => word (n + 1)
  | false => word n

def result : Input Value row choices → Msg single
  | .inl x => outcome x.1 (localCall x.1)
  | .inr ⟨⟨_, .here⟩, x⟩ => word (x.1 + 1)
  | .inr ⟨⟨_, .there .here⟩, x⟩ => word x.1
  | .inr ⟨⟨_, .there (.there i)⟩, _⟩ => i.ofNil

def due (n : Nat) (b : Bool) :
    flow.Due (V := Value) (Δ := row) (Z := single) (exact increment)
      (fun m => outcome n b ≡ m) (flow.handoff args (finish n b)) :=
  match b with
  | true => ⟨(), fun _ h => h⟩
  | false => ⟨(), fun _ h => h⟩

def follows : flow.Fits (V := Value) (Γ := row) (Z := single) args
    (exact expected) (exact increment) (exact result)
  | .inl x, _ => ⟨(), fun _ h => by cases h; exact due x.1 (localCall x.1)⟩
  | .inr ⟨⟨_, .here⟩, _⟩, _ => ⟨(), fun _ h => by cases h; exact ⟨(), fun _ eq => eq⟩⟩
  | .inr ⟨⟨_, .there .here⟩, _⟩, _ => ⟨(), fun _ h => h⟩
  | .inr ⟨⟨_, .there (.there i)⟩, _⟩, _ => i.ofNil

def composed : Code lang (some ()) row single (offer choices) (exact result) :=
  .seq (PRSA.idRight (some ())) program args flow right follows

def composedVerified (i : Input Value row choices) :
    result i ≡ (composed.eval i).run provider :=
  composed.verified.run (provider := provider) (fun _ _ => .refl) i ()

def fallsThrough : (composed.eval (.inl ⟨0, ⟨⟩⟩)).run provider ≡ word 1 := .refl
def jumps : (composed.eval (.inl ⟨7, ⟨⟩⟩)).run provider ≡ word 7 := .refl
def enterLeft (n : Nat) : composed.eval (.inr (send n true)) ≡ .pure (word (n + 1)) := .refl
def enterRight (n : Nat) : composed.eval (.inr (send n false)) ≡ .pure (word n) := .refl

def routeView (n : Nat) (b : Bool) :
    let a := (Wire.straight choices).deliver (send n b)
    let j := View.empty.jump choices a.1.2
    receiver.decode single a.2 (program.view.tree.route _ (.inl (.inl j))) ≡
      some (finish n b) :=
  let h := Code.routeView (PRSA.idRight (some ())) (.op (L := lang) Op.ask)
    (.straight choices) binding receiver link (send n b)
  h.trans (by cases b <;> exact .refl)

def enterView (n : Nat) :
    receiver.decode single (word n).2 (program.view.tree.route row (.inr .here)) ≡
      some (Sum.inl (word n)) :=
  Code.enterView (PRSA.idRight (some ())) (.op (L := lang) Op.ask)
    (.straight choices) binding receiver link (word n)

/-- The escaping jump and the second public entry both reach the
right-hand return clause, bypassing the increment. -/
def projectedJump :
    let j := View.empty.jump choices (x := row) (.there .here)
    composed.view.tree.route row (.inl (.inl (.inl j))) ≡
      composed.view.tree.route row (.inr (.there .here)) := .refl

end Sonatina.Checks.OpenSequent
