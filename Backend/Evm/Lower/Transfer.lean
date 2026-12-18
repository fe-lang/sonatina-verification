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

section
variable {S : Type u} {A : Ty S} {Δ : Ctx S} {ps : List Nat} {adj : Bool}

abbrev ArrivalAt (A : Ty S) (h : Nat) (ps : List Nat) (adj : Bool)
    (out : List Nat → Labels ps → Val V A → Result) :=
  Chunk (h + width A) ps adj fun x =>
    ∀ (F : List Nat), F.length = h → ∀ v cd a st allowed,
      x.Valid cd allowed (enc A v ++ F) a (out F a v) st st

abbrev Arrival (ex : Exits h Δ) (i : Elem A Δ) (adj : Bool) :=
  ArrivalAt A h ex.ports adj (fun F t v => ex.exit F t (ExitVal.inject i v))

/-- Release all bypassed words at once, independently of how many
handlers or pinned locals contributed them. -/
def releaseTo (le : n ≤ h) {out : List Nat → Labels ps → Val V A → Result}
    (x : ArrivalAt A n ps adj out) :
    Option (ArrivalAt A h ps adj (fun F a v => out (F.drop (h-n)) a v)) := do
  let pop ← release n (width A) (h-n)
  have size : n+(h-n) = h := (Nat.add_comm _ _).trans (diffAdd le)
  let e := congrArg (· + width A) size
  let code := cast (congr (congrArg Closed e) (Eq.refl (n + width A))) pop.code
  return ⟨x.block.before code pop.gas, by
    intro F hf v cd a st allowed
    obtain ⟨p,hp,ht,he⟩ := prefixOf (hf.trans size.symm)
    apply Block.Valid.before (x.sound _ ht v cd a st allowed)
    intro cd
    have run : Runs _ cd _ _ _ := Runs.reindex (pop.sound cd (encLength A v) hp ht) e rfl
    rw [← he] at run
    exact @run⟩

def ReturnCode.subroutine (n : Nat) : Option (ArrivalAt A (n+1) ps adj
    (fun F _ v => .resume (F.headD 0) (enc A v ++ F.tail))) := do
  let roll ← move (width A) 1 n false
  have size : width A + 1 + n = n + 1 + width A := by
    rw [Nat.add_comm (width A + 1), Nat.add_comm (width A), ← Nat.add_assoc]
  let rotate := cast (congr (congrArg Closed size) (Eq.refl (width A + n + 1))) roll.code
  let jump : Block (width A + n + 1) ps adj := .halt .jumpDyn (some 8)
  return ⟨jump.before rotate roll.gas, by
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
        · exact ⟨enc A v, [addr], xs, encLength A v, rfl, (cat _ [addr] xs).symm, rfl⟩⟩

def ReturnCode.ret (rc : ReturnCode A) : ArrivalAt A 0 ps adj (fun _ _ v => .ret (rc.encode v)) :=
  ⟨Block.halt (cast (congrArg (fun n => Fragment n none ⟨[],[]⟩) (Nat.zero_add _).symm) rc.code)
    (some rc.gas), by
    intro F hf v cd a st allowed code pc stop p _ _
    cases List.length_eq_zero_iff.mp hf
    rw [nilR]
    have place : Placed rc.code code pc stop ⟨⟩ := by
      have aux : ∀ {n m : Nat} (e : n = m) (f : Fragment n none ⟨[],[]⟩),
          Placed (cast (congrArg (fun i => Fragment i none ⟨[],[]⟩) e) f) code pc stop ⟨⟩ →
          Placed f code pc stop ⟨⟩ := by intro n m e; cases e; exact fun _ p => p
      exact aux (Nat.zero_add _).symm _ p
    obtain ⟨g,le,done⟩ := rc.sound place cd st v
    exact ⟨g, le, done.mono fun _ h => h.elim⟩⟩

def toLabel (w : Fin 32) (adj : Bool) :
    ArrivalAt A n ((n + width A) :: ps) adj (fun F a v => .jump a.1.2 (enc A v ++ F)) := by
  cases adj
  · exact ⟨⟨_,.keep (noPorts ps),false,id,.jump w,some 11⟩, by
      intro F hf v cd a st allowed code pc stop p hit _
      exact ⟨11, Nat.le_refl _, Placed.runJump p (pushed (encLength A v) hf) hit.1 cd st⟩⟩
  · exact ⟨⟨_,noPorts _,true,id,.skip,some 0⟩,by
      intro F hf v cd a st allowed code pc stop p _ next
      have eq : a.1.2 = pc := (next (fun h => nomatch h)).trans (Placed.skip p).symm
      refine ⟨0, Nat.le_refl _, ?_⟩
      change Machine.ReachesIn _ _ allowed _ _ ⟨a.1.2,enc A v ++ F,st⟩
      rw [eq]
      exact .refl _⟩

private def bypass {out : List Nat → Labels ps → Val V A → Result}
    (x : ArrivalAt A h ps false out) (adj : Bool) :
    ArrivalAt A h (n :: ps) adj (fun F a v => out F a.2 v) :=
  ⟨⟨_,.skip x.block.live,false,(fun no => nomatch no),x.block.stopAt,x.block.gas⟩, by
    intro F hf v cd a st allowed code pc stop p hit _
    exact x.sound F hf v cd a.2 st allowed (Block.unstop p) hit
      (fun no => False.elim (no x.block.closedFall))⟩

/-- Descriptor lookup only thins the ports. No intermediate stack
moves are emitted when passing over a label. -/
def transfer (w : Fin 32) :
    {Δ : Ctx S} → (ex : Exits h Δ) → (i : Elem A Δ) → (adj : Bool) → Option (Arrival ex i adj)
  | _ :: _, ⟨(.terminal rc,_),_⟩, .here, _ => releaseTo (Nat.zero_le _) rc.ret
  | _ :: _, ⟨(.subroutine n,_),ok⟩, .here, _ => do
    let t ← ReturnCode.subroutine n
    releaseTo (show n+1 ≤ h from ok.1) t
  | _ :: _, ⟨(.label n,_),ok⟩, .here, adj => releaseTo (show n ≤ h from ok.1) (toLabel w adj)
  | _ :: _, ⟨(.terminal _,ds),ok⟩, .there i, adj =>
    transfer w ⟨ds,ok.2⟩ i adj
  | _ :: _, ⟨(.subroutine _,ds),ok⟩, .there i, adj =>
    transfer w ⟨ds,ok.2⟩ i adj
  | _ :: _, ⟨(.label _,ds),ok⟩, .there i, adj =>
    (transfer w ⟨ds,ok.2⟩ i false).map (fun x => bypass x adj)
end

end Sonatina.Typed.Lower
