import Backend.Evm.Lower.Control
import Backend.Evm.Lower.Shuffle

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ex : Exits h D}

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

/-- Remove an arbitrary number of words immediately below a payload. -/
structure Release (n k d : Nat) where
  code : Closed (n+d+k) (n+k)
  gas : Nat
  sound : ∀ cd {s p F : List Nat}, s.length = k → p.length = d → F.length = n →
    Runs code cd (s ++ (p ++ F)) (s ++ F) gas

def release (n k d : Nat) : Option (Release n k d) := do
  let z ← clear k d n
  have i : k+d+n = n+d+k := by rw [Nat.add_comm (k+d), Nat.add_comm k, Nat.add_assoc]
  have o : k+n = n+k := Nat.add_comm _ _
  return ⟨cast (congr (congrArg Closed i) o) z.code, z.gas, by
    intro cd s p F hs hp hf
    refine Runs.reindex (z.sound cd _ _ ?_ ?_) i o
    · rw [len,len, hs,hp,hf,Nat.add_assoc]
    · exact ⟨s,p,F,hs,hp,(cat _ _ _).symm,rfl⟩⟩

abbrev Arrival {S : Type u} {D : Ctx S} {A : Ty S} (ex : Exits h D) (i : Elem A D) :=
  Chunk (h + width A) fun x =>
    ∀ (F : List Nat), F.length = h → ∀ v cd a st allowed,
      x.Valid cd allowed (enc A v ++ F) a (ex.exit F a (ExitVal.inject i v)) st st

/-- Bypasses cannot fall into the adjacent handler. Each step releases the
capture segment of one skipped label and shifts the import mask. -/
def bypass {S : Type u} {D : Ctx S} {A B : Ty S} (Δ : Ctx S)
    {ex : Exits h D} {i : Elem A D} (target : Arrival ex i) (closed : target.block.falls = none)
    (pop : Release h (width A) (ctxWidth Δ)) :
    {y : Arrival (ex.push (A := B) Δ) (.there i) // y.block.falls = none} := by
  let tail : Block (h + width A) :=
    ⟨none :: target.block.live, target.block.falls, target.block.body, target.block.gas⟩
  have eq := congrArg (· + width A) (heightWidth h Δ).symm
  let code := cast (congr (congrArg Closed eq) (Eq.refl (h + width A))) pop.code
  refine ⟨⟨tail.before code pop.gas, ?_⟩, closed⟩
  intro F hf v cd a st allowed
  obtain ⟨p,hp,ht,he⟩ := prefixOf (hf.trans (heightWidth h Δ))
  apply Block.Valid.before (t := enc A v ++ F.drop (ctxWidth Δ))
  · intro c pc stop placed hit _
    exact target.sound _ ht v cd (fun n => a (n+1)) st allowed placed hit
      (fun h => False.elim (h closed))
  · intro cd
    have run : Runs _ cd _ _ _ := Runs.reindex (pop.sound cd (encLength A v) hp ht) eq rfl
    rw [← he] at run
    exact @run

def outer {S : Type u} (w : Fin 32) {A : Ty S} :
    {h : Nat} → {D : Ctx S} → (ex : Exits h D) → (i : Elem A D) →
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
  | _, _, .push (n := j) Δ _, .here =>
    some ⟨⟨⟨[some (height j Δ + width A)], none, .jump w, some 11⟩, by
      intro F hf v cd a st allowed code pc stop p hit _
      exact ⟨11, Nat.le_refl _, p.runJump (pushed (encLength A v) hf) hit.1 cd st⟩⟩,rfl⟩
  | _, _, .push (n := n) Δ tail, .there i => do
    let y ← outer w tail i
    let z ← release n (width A) (ctxWidth Δ)
    return bypass Δ y.val y.property z

set_option backward.match.sparseCases false in
def transfer {S : Type u} (w : Fin 32) {A : Ty S} :
    {h : Nat} → {D : Ctx S} → (ex : Exits h D) → (i : Elem A D) → Bool → Option (Arrival ex i)
  | _, _, .push (n := j) Δ _, .here, true =>
    some ⟨⟨[none], some (height j Δ + width A), .skip, some 0⟩, by
      intro F hf v cd a st allowed code pc stop p _ adj
      have eq : (a 0).2 = pc := (adj (fun h => nomatch h)).trans (Placed.skip p).symm
      refine ⟨0, Nat.le_refl _, ?_⟩
      change Machine.ReachesIn _ _ allowed _ _ ⟨(a 0).2, enc A v ++ F, st⟩
      rw [eq]
      exact .refl _⟩
  | _, _, ex, i, _ => (outer w ex i).map Subtype.val

end Sonatina.Typed.Lower
