import Backend.Evm.Lower.Control
import Backend.Evm.Lower.Shuffle

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ex : Exits h Δ}

theorem prefixOf {n m : Nat} {s : List Nat} (hs : s.length = n + m) :
    ∃ p : List Nat, p.length = m ∧ (s.drop m).length = n ∧ s = p ++ s.drop m := by
  induction m generalizing s with
  | zero => exact ⟨[],rfl,hs,rfl⟩
  | succ m ih =>
    cases s with
    | nil => cases hs
    | cons a s =>
      obtain ⟨p,hp,hr,h⟩ := ih (Nat.succ.inj hs)
      exact ⟨a :: p,congrArg Nat.succ hp,hr,congrArg (List.cons a) h⟩

abbrev Arrival {S : Type u} {Δ : Ctx S} {A : Ty S} (ex : Exits h Δ) (i : Elem A Δ) :=
  Chunk (h + width A) fun x =>
    ∀ (F : List Nat), F.length = h → ∀ v cd a st allowed,
      x.Valid cd allowed (enc A v ++ F) a (ex.exit F a (ExitVal.inject i v)) st st

/-- Bypasses cannot fall into the adjacent handler. Each step releases the
stack segment of one skipped label and increments the first label displacement. -/
def bypass {S : Type u} {Δ : Ctx S} {A B : Ty S} (Γ₁ : Ctx S)
    {Γ : Ctx S} (saved : Slots Γ) {ex : Exits h Δ} {i : Elem A Δ}
    (target : Arrival ex i) (closed : target.block.falls = none)
    (pop : Release h (width A) (ctxWidth Γ₁)) :
    {y : Arrival (ex.frame (A := B) Γ₁ saved) (.there i) // y.block.falls = none} := by
  rcases target with ⟨⟨l,f,body,gas⟩,sound⟩
  let tail : Block (h + width A) :=
    ⟨across l, f, cast (congrArg (fun i => Fragment _ f ⟨[],i⟩)
      (show ports l = ports (across l) by cases l <;> rfl)) body, gas⟩
  have eq := congrArg (· + width A) (heightWidth h Γ₁).symm
  let code := cast (congr (congrArg Closed eq) (Eq.refl (h + width A))) pop.code
  refine ⟨⟨tail.before code pop.gas, ?_⟩, closed⟩
  intro F hf v cd a st allowed
  obtain ⟨p,hp,ht,he⟩ := prefixOf (hf.trans (heightWidth h Γ₁))
  apply Block.Valid.before (t := enc A v ++ F.drop (ctxWidth Γ₁))
  · intro c pc stop placed hit _
    cases l <;> exact sound _ ht v cd (fun n => a (n+1)) st allowed placed hit
      (fun h => False.elim (h closed))
  · intro cd
    have run : Runs _ cd _ _ _ := Runs.reindex (pop.sound cd (encLength A v) hp ht) eq rfl
    rw [← he] at run
    exact @run

/-- Move the saved return address over the reply, then transfer control.
The caller supplies its own return destination. The suffix below the saved
address is preserved word for word, independently of its size. -/
def ReturnCode.subroutine {S : Type u} {A : Ty S} (n : Nat) :
    Option {x : Arrival (Exits.subroutine (A := A) n) .here // x.block.falls = none} := do
  let roll ← move (width A) 1 n false
  have size : width A + 1 + n = n + 1 + width A := by
    rw [Nat.add_comm (width A + 1), Nat.add_comm (width A), ← Nat.add_assoc]
  let rotate := cast (congr (congrArg Closed size) (Eq.refl (width A + n + 1))) roll.code
  let jump : Block (width A + n + 1) := ⟨[], none, .jumpDyn, some 8⟩
  return ⟨⟨jump.before rotate roll.gas, by
    intro F hf v cd a st allowed
    cases F with
    | nil => cases hf
    | cons addr xs =>
      apply Block.Valid.before (t := addr :: (enc A v ++ xs))
      · intro code pc stop p _ _
        refine ⟨8, Nat.le_refl _, ?_⟩
        intro k hit
        refine Placed.runJumpDyn p ?_ (a := addr) hit cd st
        rw [len, encLength, Nat.succ.inj hf]
        exact p.entry
      · intro cd
        refine Runs.reindex (roll.sound cd _ _ ?_ ?_) size rfl
        · exact (pushed (encLength A v) hf).trans size.symm
        · exact ⟨enc A v, [addr], xs, encLength A v, rfl, (cat _ [addr] xs).symm, rfl⟩⟩,rfl⟩

def outer {S : Type u} (w : Fin 32) {A : Ty S} :
    {h : Nat} → {Δ : Ctx S} → (ex : Exits h Δ) → (i : Elem A Δ) →
    Option {x : Arrival ex i // x.block.falls = none}
  | _, _, .last rc, .here => some ⟨⟨⟨[], none,
      cast (congrArg (fun n => Fragment n none ⟨[],[]⟩) (Nat.zero_add _).symm) rc.code,
      some rc.gas⟩, by
      intro F hf v cd a st allowed code pc stop p _ _
      cases List.length_eq_zero_iff.mp hf
      rw [nilR]
      have place : Placed rc.code code pc stop ⟨⟩ := by
        have aux : ∀ {n m : Nat} (e : n = m) (f : Fragment n none ⟨[],[]⟩),
            Placed (cast (congrArg (fun i => Fragment i none ⟨[],[]⟩) e) f) code pc stop ⟨⟩ →
            Placed f code pc stop ⟨⟩ := by intro n m e; cases e; exact fun _ p => p
        exact aux (Nat.zero_add _).symm _ p
      obtain ⟨g,le,done⟩ := rc.sound place cd st v
      exact ⟨g, le, done.mono fun _ h => h.elim⟩⟩, rfl⟩
  | _, _, .last _, .there i => i.ofNil
  | _, _, .subroutine n, .here => ReturnCode.subroutine n
  | _, _, .subroutine _, .there i => i.ofNil
  | _, _, .frame (n := j) Γ₁ _ _, .here =>
    some ⟨⟨⟨[⟨0,height j Γ₁ + width A⟩], none, .jump w, some 11⟩, by
      intro F hf v cd a st allowed code pc stop p hit _
      exact ⟨11, Nat.le_refl _, p.runJump (pushed (encLength A v) hf) hit.1 cd st⟩⟩,rfl⟩
  | _, _, .frame (n := n) Γ₁ saved tail, .there i => do
    let y ← outer w tail i
    let z ← release n (width A) (ctxWidth Γ₁)
    return bypass Γ₁ saved y.val y.property z

set_option backward.match.sparseCases false in
def transfer {S : Type u} (w : Fin 32) {A : Ty S} :
    {h : Nat} → {Δ : Ctx S} → (ex : Exits h Δ) → (i : Elem A Δ) → Bool → Option (Arrival ex i)
  | _, _, .frame (n := j) Γ₁ _ _, .here, true =>
    some ⟨⟨[], some (height j Γ₁ + width A), .skip, some 0⟩, by
      intro F hf v cd a st allowed code pc stop p _ adj
      have eq : (a 0).2 = pc := (adj (fun h => nomatch h)).trans (Placed.skip p).symm
      refine ⟨0, Nat.le_refl _, ?_⟩
      change Machine.ReachesIn _ _ allowed _ _ ⟨(a 0).2, enc A v ++ F, st⟩
      rw [eq]
      exact .refl _⟩
  | _, _, ex, i, _ => (outer w ex i).map Subtype.val

end Sonatina.Typed.Lower
