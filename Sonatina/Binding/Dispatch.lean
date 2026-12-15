import Sonatina.Binding.Contraction

/-!
# Dispatch through typed label occurrences

A wire changes the occurrence carried by an issue. Its signature determines
which occurrences are legal for this command. The payload, both resource
splits and all reply data survive the transfer. The original caller is
retained in the admission to a shared entry.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u r c b i j a d

namespace Sonatina.Binding

open Prelude Prelude.PRSA Prelude.PRSA.Poly
open scoped Prelude

/-- The signature classifies the payload of the transfer. A response can
depend on that payload and the resources supplied on return. -/
structure Protocol (R : Type r) (S : Type u) where
  payload : Poly.{r,c,b} R
  sig : {v : R} → payload.Cmd v → S

namespace Protocol

variable {R : Type r} {S : Type u} (P : Protocol.{u,r,c,b} R S)

abbrev ports (I : S → Type i) : Poly R where
  Cmd v := (z : P.payload.Cmd v) × I (P.sig z)
  Resp z := P.payload.Resp z.1

variable [PRSA R] {I : S → Type i} {J : S → Type j}
  (f g : (x : S) → I x → J x)

def wire : Lens (P.ports I) (P.ports J) where
  send s := ⟨⟨s.cmd.1, f _ s.cmd.2⟩, s.split⟩
  back _ d := ⟨d.split, d.value⟩

/-- Group the callers at the provider. The path identifies the destination
of the particular caller whose postcondition is owed. -/
abbrev group (A : Poly.Spec.{r,max c i,b,a,d} (P.ports I)) : (P.ports J).Spec := fun t =>
  { Pre := fun s =>
      (i : I (P.sig s.cmd.1)) × (f _ i ≡ s.cmd.2) ×
        (A t).Pre ⟨⟨s.cmd.1, i⟩, s.split⟩
    Post := fun s h r =>
      (A t).Post ⟨⟨s.cmd.1, h.1⟩, s.split⟩ h.2.2 ⟨r.1, r.2.split, r.2.value⟩ }

variable (A : (P.ports I).Spec) {t : R} (s : (P.ports I).Issue t)

/-- The component of a wire with the destination supplied separately. -/
def atEntry (k : J (P.sig s.cmd.1)) :
    ((P.ports J).signature t).Ext (((P.ports I).signature t).Pos s) :=
  ⟨⟨⟨s.cmd.1, k⟩, s.split⟩, fun d => ⟨d.1, d.2.split, d.2.value⟩⟩

def agrees (e : (x : S) → (i : I x) → f x i ≡ g x i) :
    (P.wire f).Agrees (P.wire g) :=
  fun _ s => Container.Ext.Agreement.ofIdentity
    (Identity.cong (P.atEntry (J := J) s) (e _ s.cmd.2))

/-- Send this caller's evidence to a body verified once at the shared entry.
The path is used only in the admission. -/
def admit (e : (x : S) → (i : I x) → f x i ≡ g x i) :
    (P.wire g).Lift A (P.group f A) where
  pre s h := ⟨s.cmd.2, e _ s.cmd.2, h⟩
  post _ _ _ v := v

def action (h : (A t).Pre s) {k : J (P.sig s.cmd.1)} (p : f _ s.cmd.2 ≡ k) :
    Lens.Action (A t) (P.group f A t) s h (P.atEntry (J := J) s k) :=
  ⟨⟨s.cmd.2, p, h⟩, fun _ v => v⟩

/-- Compare the independently constructed admissions and reply decoders
over the exact path that compares the two occurrences. -/
def above (e : (x : S) → (i : I x) → f x i ≡ g x i) :
    Lens.Lift.Above (P.agrees f g e)
      (P.admit f f A (fun _ _ => .refl)) (P.admit f g A e) :=
  fun _ s h =>
    Identity.ind (fun k path =>
      Lens.Action.Same
        (Lens.Action.move
          (Container.Ext.Agreement.ofIdentity
            (Identity.cong (P.atEntry (J := J) s) path))
          (P.action f A s h .refl))
        (P.action f A s h (k := k) path))
      (.refl _) (e _ s.cmd.2)

end Protocol

variable {S : Type u} {A B D Z X : List S} {R : Type r} [PRSA R]
  {l : Contracted A B D Z} {m : Reexported A B X Z}

/-- The two joins of a contraction act successively on every caller. -/
def Contracted.stages (t : Contracted A B D Z) (P : Protocol R S) :
    P.wire t.resolve ≡
      (P.wire (I := Site A B) (J := fun x => Elem x D) (fun _ => t.inner.shared)).trans
        (P.wire (J := fun x => Elem x Z) (fun _ => t.outer.destination)) := .refl

/-- A reaches the body via the export kept visible by the inner join. -/
def Reexported.leftStages (t : Reexported A B X Z) (P : Protocol R S) :
    (P.wire (I := fun x => Elem x A) (J := Site A B) (fun _ => Sum.inl)).trans
      (P.wire t.resolve) ≡
    (P.wire (I := fun x => Elem x A) (J := fun x => Elem x X)
      (fun _ => t.outer.destination)).trans
      (P.wire (J := fun x => Elem x Z) (fun _ => t.inner.exposed)) := .refl

/-- B reaches the same provider directly. -/
def Reexported.rightStages (t : Reexported A B X Z) (P : Protocol R S) :
    (P.wire (I := fun x => Elem x B) (J := Site A B) (fun _ => Sum.inr)).trans
      (P.wire t.resolve) ≡
    P.wire (I := fun x => Elem x B) (J := fun x => Elem x Z) (fun _ => t.inner.direct) := .refl

/-- The public sides are identities. The two internal interfaces may have
opposite polarities. -/
def SameRoute.square (w : SameRoute l m) (P : Protocol R S) :
    Lens.Square (P.wire l.resolve) (P.wire m.resolve) (.id _) (.id _) :=
  P.agrees l.resolve m.resolve w

/-- Both derivations discharge the same contract at the provider. -/
def SameRoute.above (w : SameRoute l m) (P : Protocol R S) (U : (P.ports (Site A B)).Spec) :
    Lens.Lift.Above (l := P.wire l.resolve) (m := P.wire m.resolve) (w.square P)
      (P.admit l.resolve l.resolve U (fun _ _ => .refl))
      (P.admit l.resolve m.resolve U w) :=
  P.above l.resolve m.resolve U w

end Sonatina.Binding
