import Sonatina.Sequent

/-!
# Two continuations at the same type

Both entries receive two words. The first asks the provider about the first
word and the second about the second word. Routing alone can change the query.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Sequent

open Prelude Prelude.Container Sonatina.Sequent Sonatina.Binding
open scoped Prelude

inductive SortCode where
  | word
  | flag

open SortCode

abbrev Value : SortCode → Type
  | word => Nat
  | flag => Bool

abbrev Values := All Value
abbrev Msg := Message Value
abbrev pair := [word, word]
abbrev choices := [pair, pair]
abbrev output := [[word]]
abbrev Cap := Option Unit

def first : Tag choices := ⟨pair, .here⟩
def second : Tag choices := ⟨pair, .there .here⟩

def answer (n : Nat) : Msg output := ⟨⟨[word], .here⟩, n, ⟨⟩⟩

def exact {X Y : Type} (f : X → Y) : Contract X Y where
  Pre _ := Unit
  Post x _ y := f x ≡ y

/-- The claimed value is fixed by admission, before receiving the reply. -/
def report {X : Type} (f : X → Nat) : Contract X (Msg output) where
  Pre x := (n : Nat) × (f x ≡ n)
  Post _ h y := answer h.1 ≡ y

def echo : Contract Nat Nat where
  Pre x := (n : Nat) × (x ≡ n)
  Post _ h y := h.1 ≡ y

inductive Op : Cap → List SortCode → Ports SortCode → Type where
  | query {Γ} (arg : Elem word Γ) : Op (some ()) Γ output
  | branch : Op none (flag :: pair) choices

def choose (x : Values (flag :: pair)) : Msg choices :=
  if (show Bool from x.1) then ⟨second, x.2⟩ else ⟨first, x.2⟩

def spec : {r Γ P : _} → Op r Γ P → Contract (Values Γ) (Msg P)
  | _, _, _, .query arg => report fun x => x.lookup arg
  | _, _, _, .branch => exact choose

def perform : {r Γ P : _} → Op r Γ P → Values Γ → Free (Call Nat Nat) (Msg P)
  | _, _, _, .query arg, x => .request (x.lookup arg) (fun n => .pure (answer n))
  | _, _, _, .branch, x => .pure (choose x)

def correct : {r Γ P : _} → (op : Op r Γ P) → ImplDep (spec op) echo (perform op)
  | _, _, _, .query _ => fun _ a => .request a fun _ same => .pure (Identity.cong answer same)
  | _, _, _, .branch => fun _ _ => .pure .refl

def lang : Language Cap Value := ⟨_, echo, Op, spec, perform, correct⟩

def fields : All (fun Γ => Elem word Γ) choices :=
  ⟨.here, .there .here, ⟨⟩⟩

def field (i : Tag choices) := fields.lookup i.2

def select (m : Msg choices) : Nat := m.2.lookup (field m.1)

def arms (i : Tag choices) :
    Command lang (some ()) i.1 output (restrict (report select) (fun xs => ⟨i, xs⟩)) :=
  .op (Op.query (field i)) (.id _)

def receiver : Consumer lang (some ()) choices output (report select) := .cases arms

def order : Sonatina.Sequent.Sub pair pair := ⟨.here, .there .here, ⟨⟩⟩
def reverse : Sonatina.Sequent.Sub pair pair := ⟨.there .here, .here, ⟨⟩⟩

abbrev Binding := Comp (need choices) (offer choices) closed

def direct : Binding := .hide (.refl _)
def redirect : Binding := .hide (.swap pair pair [])
def prepare : Wire choices choices := .straight choices
def repair : Wire choices choices := ⟨⟨⟨first, reverse⟩, ⟨second, reverse⟩, ⟨⟩⟩⟩

def obligation (x : Values (flag :: pair)) : Nat := if (show Bool from x.1) then x.2.2.1 else x.2.1

def connect {X : Type} (emit : X → Msg choices) (p : Wire choices choices) (w : Binding)
    (want : X → Nat) (ok : (x : X) → select (Transfer.deliver p w (emit x)) ≡ want x) :
    Fits (Transfer.deliver p w) (exact emit) (report select) (exact (answer ∘ want)) where
  start _ _ := ()
  resume x _ _ h :=
    ⟨⟨want x, (Identity.cong (fun m => select (Transfer.deliver p w m)) h).symm.trans
      (ok x)⟩, fun _ e => e⟩

def validWire (p : Wire choices choices) (w : Binding) :=
  Fits (Transfer.deliver p w) (exact choose) (report select) (exact (answer ∘ obligation))

def program (p : Wire choices choices) (w : Binding) (h : validWire p w) :
    Command lang (some ()) (flag :: pair) output (exact (answer ∘ obligation)) :=
  .cut (PRSA.idLeft (some ())) (.op (L := lang) Op.branch) p w receiver (Fits.link h)

def original := program prepare direct (connect choose prepare direct obligation fun x => by
  cases x with | mk flag xs => cases flag <;> exact .refl)

def alternative := program repair redirect (connect choose repair redirect obligation fun x => by
  cases x with | mk flag xs => cases flag <;> exact .refl)

/-- Equality here includes the request, even before choosing a provider. -/
def repairAgrees (x : Values (flag :: pair)) : original.exec x ≡ alternative.exec x := by
  cases x with | mk flag xs => cases flag <;> exact .refl

def provider : Section (Call Nat Nat) := id

def echoOk : Evidence echo provider := fun _ h => h.2.symm

def observe (m : Msg output) : Nat :=
  m.2.lookup (All.lookup (P := fun Γ => Elem word Γ) (xs := output) ⟨.here, ⟨⟩⟩ m.1.2)

def sample : Values (flag :: pair) := ⟨false, 0, 1, ⟨⟩⟩

/-- Redirection is a valid command under its own specification. -/
def actual := select ∘ Transfer.deliver prepare redirect ∘ choose

def wrong : Command lang (some ()) (flag :: pair) output (exact (answer ∘ actual)) :=
  Code.cut (PRSA.idLeft (some ())) (.op (L := lang) Op.branch) prepare redirect receiver
    (Fits.link (connect choose prepare redirect actual fun _ => .refl))

def observedOriginal : observe ((original.exec sample).run provider) ≡ 0 := .refl
def observedWrong : observe ((wrong.exec sample).run provider) ≡ 1 := .refl

/-- A certificate for the requested contract would identify the two words.
Derive the contradiction through the soundness theorem on the actual command. -/
def noRedirect (claim : validWire prepare redirect) : Empty :=
  let e := (program prepare redirect claim).sound.run echoOk sample ()
  let impossible : (0 : Nat) ≡ 1 := Identity.cong observe e
  Nat.noConfusion impossible.toEq

/-- Alternative branches may each require the query capability. Two active
sides of a cut cannot both take it. -/
def noDoubleUse {k : Cap} (split : PRSA.Sep (some ()) (some ()) k) : Empty :=
  PRSA.Join.exclusive split

def known : Target pair choices := ⟨first, reverse⟩

def redex : Command lang (some ()) pair output (exact fun x => answer x.2.1) :=
  .cut (PRSA.idLeft (some ())) (.emit (A := exact known.send) known (fun _ _ => .refl))
    repair redirect receiver (Fits.link (connect known.send repair redirect (fun x => x.2.1) fun _ => .refl))

def substituted : {i Γ Z S : _} → Command lang i Γ Z S → Bool
  | _, _, _, _, .op .. => false
  | _, _, _, _, .subst .. => true
  | _, _, _, _, .cut .. => false
  | _, _, _, _, .seq .. => false

def reducedShape : substituted redex.reduce.term ≡ true := .refl

def reducedQuery (x : Values pair) :
    redex.reduce.term.exec x ≡ Free.request (C := Call Nat Nat) x.2.1
      (fun n => .pure (answer n)) := .refl

def reducedSound (x : Values pair) :
    answer x.2.1 ≡ (redex.reduce.term.exec x).run provider :=
  redex.reduce.term.sound.run echoOk x ()

abbrev wantSecond := exact fun x : Values pair => answer x.2.1

def returnWord : Consumer lang none output output (exact id) :=
  .ret fun _ _ => .refl

def outerLink : Fits id wantSecond (exact id) wantSecond :=
  ⟨fun _ _ => (), fun _ _ _ h => ⟨(), fun _ e => h.trans e⟩⟩

def nested : Command lang (some ()) pair output wantSecond :=
  .connect (PRSA.idRight (some ())) (.activate redex) returnWord outerLink

def nestedQuery (x : Values pair) : nested.exec x ≡ redex.exec x := .refl

def focus : Code.Focus nested redex :=
  .activate (PRSA.idRight (some ())) redex _ _ returnWord outerLink.direct

def refilled := focus.plug redex.reduce.term

def nestedReduction : nested.Agrees refilled :=
  focus.replace redex.reduce.openAgreement

def nestedResult (x : Values pair) :
    answer x.2.1 ≡ (refilled.eval (.inl x)).run provider :=
  refilled.verified.run echoOk (.inl x) ()

def projected : refilled.view ≡ focus.project redex.reduce.term.view :=
  focus.commutes _

/-- The inactive branch and the contracted cut disappear. Count only
entry occurrences, independently of neutral nodes in the projection. -/
def entries (v : View (Ty := SortCode) closed) : Nat :=
  (v.tree.leaves []).foldl (fun n leaf => n + leaf.1.exports.length) 0

def beforeCount : entries nested.view ≡ 3 := .refl
def afterCount : entries refilled.view ≡ 1 := .refl

end Sonatina.Checks.Sequent
