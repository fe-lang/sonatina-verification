import Backend.Evm.Lower.CallFeed
import Backend.Evm.Lower.Site

/-! # Shared entries in the request port context -/

set_option autoImplicit false
universe u p e r err q
namespace Sonatina.Typed.Lower.Calls
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {A B : Ty L.Base}
  {rt : Runtime L R E} {watch : E → Prop} {op : L.Eff A B}
  {n pc stop dest entry addr : Nat} {cd : CallData} {code : List Opcode}

structure Ref (rt : Runtime L R E) (op : L.Eff A B) (watch : E → Prop) (es : List Entry) where
  routine : Routine rt op watch
  index : Elem routine.entry es

abbrev Resolver (rt : Runtime L R E) (watch : E → Prop) (es : List Entry) :=
  {A B : Ty L.Base} → (op : L.Eff A B) → Option (Ref rt op watch es)

structure Library (rt : Runtime L R E) (watch : E → Prop) where
  entries : List Entry
  resolve : Resolver rt watch entries

def Library.empty : Library rt watch := ⟨[],fun _ => none⟩

variable {es : List Entry} {r : Entry}

def address : {es : List Entry} → Elem r es → Thin [r.height] (es.map Entry.height)
  | _ :: _, .here => .keep (noPorts _)
  | _ :: _, .there i => .skip (address i)

def port (i : Elem r es) : (ls : List Nat) → Thin [r.height] (ls ++ es.map Entry.height)
  | [] => address i
  | _ :: ls => .skip (port i ls)

def Provided (r : Entry) (code : List Opcode) (arg : Addresses [r.height]) :=
  ∃ entry, jumpTarget code arg.1 = some entry ∧ nth? code entry = some .jumpdest ∧
    ∃ dest, Placed r.body code (entry+1) dest ⟨⟩

theorem address_ok (i : Elem r es) (a : Labels (es.map Entry.height))
    (hit : Hits code (address i) a) (sup : Supplied code es a) :
    Provided r code (project (address i) a) := by
  induction i with
  | here => exact ⟨_,hit.1,sup.1 hit.1⟩
  | there _ ih => exact ih a.2 hit sup.2

theorem port_ok (i : Elem r es) (ls : List Nat) (a : Labels (ls ++ es.map Entry.height))
    (hit : Hits code (port i ls) a) (sup : Supplied code es (trailing ls a)) :
    Provided r code (project (port i ls) a) := by
  induction ls with
  | nil => exact address_ok i a hit sup
  | cons _ _ ih => exact ih a.2 hit sup

private theorem shift (n w : Nat) : n+1+w = 1+w+n := by
  rw [Nat.add_assoc,Nat.add_comm n]

def jump (w : Fin 32) (k n peak : Nat) :
    Fragment (n+1+k) none ⟨[],[1+k]⟩ :=
  (shift n k).symm ▸ Fragment.callJump w (1+k) n peak

private theorem atJump {w : Fin 32} {k peak : Nat}
    (p : Placed (jump w k n peak) code pc stop (addr,⟨⟩)) :
    Placed (.callJump w (1+k) n peak) code pc stop (addr,⟨⟩) := by
  have undo {m t : Nat} (e : m = t) (x : Fragment m none ⟨[],[1+k]⟩)
      (hp : Placed (e ▸ x : Fragment t none ⟨[],[1+k]⟩) code pc stop (addr,⟨⟩)) :
      Placed x code pc stop (addr,⟨⟩) := by cases e; exact hp
  exact undo (shift n k).symm _ p

/-- Bind a fresh return destination, leaving one import for the common entry.
The caller restores the reply above the saved suffix. -/
def site {op : L.Eff A B} {h : Nat} (w : Fin 32) (base : Routine rt op watch) (n : Nat)
    (arg : Closed (h+1) (n+1+width A)) :
    Fragment h (some (n+width B)) ⟨[],[1+width A]⟩ :=
  .block (.seq (.pushLabel w (n+width B)) (.parallel .nil (.left (.right .nil)))
      (.before arg (jump w (width A) n base.body.maxStack)))
    (.link (.right (.left .nil)) (.left .nil)) .skip

variable {i : Nat} {frame : FrameRule} {arg : RequestState A}

/-- Both placements establish the same link-frame contract. The input
can include the caller's locals. Only the retained suffix survives. -/
structure Argument (rt : Runtime L R E) (frame : FrameRule) (arg : RequestState A)
    (n : Nat) (p : Closed (i+1) (n+1+width A)) : Prop where
  len : arg.input.length = i
  saved : arg.suffix.length = n
  run : ∀ cd {sent st}, rt.Refines sent cd st → frame.holds st → ∀ ret {code pc stop},
    Placed p code pc stop ⟨⟩ → ∃ t, rt.Refines sent cd t ∧ rt.Change sent sent st t ∧
      ∃ g, Machine.ReachesIn cd code (rt.Allowed sent) ⟨pc,ret :: arg.input,st⟩ g
        ⟨stop,enc A arg.value ++ ret :: arg.suffix,t⟩

structure Entered (r : Routine rt op watch) (cd : CallData) (code : List Opcode) (sent : R)
    (start : Machine) (stop : Nat) (arg : RequestState A) (n : Nat) : Prop where
  reach : ∃ entry dest ret k,
    Placed (r.body.shift n) code entry dest ⟨⟩ ∧
    jumpTarget code ret = some k ∧ nth? code k = some .jumpdest ∧
    stop = k+1 ∧ n+width B ≤ 1024 ∧
    ∃ t, rt.Refines sent cd t ∧ rt.Change sent sent start.world t ∧
      ∃ g, Machine.ReachesIn cd code (rt.Allowed sent) start g
        ⟨entry,enc A arg.value ++ ret :: arg.suffix,t⟩

def Located (r : Routine rt op watch) (w : Fin 32) (p : Closed (i+1) (n+1+width A))
    (code : List Opcode) (pc stop : Nat) : Prop :=
  ∃ a, Placed (site w r n p) code pc stop a ∧ Provided r.entry code a

theorem enter {r : Routine rt op watch} {w : Fin 32} {p : Closed (i+1) (n+1+width A)}
    (atSite : Located (n := n) r w p code pc stop) (prep : Argument rt frame arg n p)
    {sent st} (valid : rt.Refines sent cd st) (held : frame.holds st) :
    Entered r cd code sent ⟨pc,arg.input,st⟩ stop arg n := by
  obtain ⟨⟨addr,⟨⟩⟩,placed,entry,hit,mark,dest,callee⟩ := atSite
  obtain ⟨k,ret,target,here,before,after⟩ := placed.link
  cases after.skip
  obtain ⟨_,push,rest⟩ := before.parallel
  obtain ⟨_,feed,jmp⟩ := rest.before
  have j := atJump (addr := addr) jmp
  have here' := callee.shift j.callPeak
  have lenA := pushed (encLength A arg.value)
    (show (ret :: arg.suffix).length = n+1 from congrArg Nat.succ prep.saved)
  obtain ⟨t,ref,ch,_,run⟩ := prep.run cd valid held ret feed
  have into := (push.runPushLabel (a := ret) (allowed := rt.Allowed sent) prep.len cd st).trans
    (run.trans ((j.runCallJump (lenA.trans (shift _ _)) hit cd t).trans
      (runDest mark (Nat.le_trans (Nat.le_of_eq (lenA.trans (shift _ _))) here'.entry) cd t)))
  exact ⟨_,_,_,_,here',target,here,rfl,after.entry,t,ref,ch,_,into⟩

variable {Γ Γ₁ Θ Δ X : Ctx L.Base} {ι : Thin X Δ} {h : Nat}
  {ex : Exits h Δ} {adj : Bool}

def prepend (ref : Ref rt op watch ex.library) (w : Fin 32) (p : Closed (i+1) (n+1+width A))
    (tail : Block (n+width B) ex.ports adj) : Block i ex.ports adj :=
  let u := (port ref.index (ExitDesc.ports ex.descs)).coprod tail.live
  ⟨_,u.2.1,tail.fall,tail.adjacent,
    .seq (Y := ⟨[],tail.support⟩) (site w ref.routine n p) (.parallel .nil u.2.2) tail.body, none⟩

def action (ref : Ref (frame.protect rt) op watch ex.library) (w : Fin 32) (p : Closed (i+1) (n+1+width A))
    (tail : Block (n+width B) ex.ports adj) :
    Argument (frame.protect rt) frame arg n p →
    Action rt op watch frame ex arg tail (prepend (ex := ex) ref w p tail) none := by
  intro prep
  refine ⟨Located (n := n) ref.routine w p,rfl,?_,?_,?_,?_⟩
  · intro code pc stop a path hits supply adj
    let i := port ref.index (ExitDesc.ports ex.descs)
    obtain ⟨hl,hr⟩ := splitHits (i := i) (j := tail.live) hits
    obtain ⟨mid,first,last⟩ := Placed.parallel path
    have e := Thin.selectCoprod (F := fun _ => Nat) i tail.live (addresses a)
    dsimp only [project,prepend] at first last
    unfold i at e
    erw [e] at first last
    exact ⟨mid,⟨_,first,port_ok _ _ a hl supply⟩,last,hr,adj⟩
  · intro cd sent y mid st pre step hr held code pc stop loc
    obtain ⟨_,_,ret,k,atEntry,target,mark,rfl,cap,_,ref',first,_,into⟩ :=
      (enter (cd := cd) (sent := sent) loc prep hr held).reach
    obtain ⟨dst,⟨valid,ch⟩,_,_,run⟩ := ref.routine.sound atEntry ret arg.suffix prep.saved
      arg.value (data := []) pre step ref' True.intro
    exact ⟨dst,valid,(frame.protect rt).trans first ch,_,True.intro,into.trans ((run k target).trans
      (runDest mark (Nat.le_trans (Nat.le_of_eq (pushed (encLength _ _) prep.saved)) cap) cd dst))⟩
  · intro cd sent err data st pre step clean hr held code pc stop loc
    obtain ⟨_,_,ret,_,atEntry,_,_,_,_,_,ref',_,_,into⟩ := (enter (cd := cd) (sent := sent) loc prep hr held).reach
    obtain ⟨_,_,_,_,run⟩ := ref.routine.sound atEntry ret arg.suffix prep.saved
      arg.value (data := data) pre step ref' clean
    exact ⟨_,True.intro,into.ends run⟩
  · intro cd sent err st pre step mark hr held code pc stop loc
    obtain ⟨_,_,ret,_,atEntry,_,_,_,_,_,ref',_,_,into⟩ := (enter (cd := cd) (sent := sent) loc prep hr held).reach
    exact AtForbidden.before into (ref.routine.trap atEntry ret arg.suffix prep.saved arg.value pre step ref' mark)

def Ref.compact (r : Ref rt op watch es) :
    Ref (FrameRule.compact.protect rt) op watch es := by
  refine ⟨⟨r.routine.body,?_,r.routine.trap⟩,r.index⟩
  intro code pc stop n placed ret s hs x cd sent w data out pre step hr ok
  obtain ⟨dst,ch,run⟩ := r.routine.sound placed ret s hs x pre step hr ok
  refine ⟨dst,?_,run⟩
  cases out with
  | inl => trivial
  | inr => exact ⟨ch.1,ch.2,True.intro⟩

def Ref.pinned (r : Ref (rt.protect 64) op watch es) (F : List Nat) (n slots : Nat)
    (pl : Placement Γ) (ρ : Env V Γ) :
    Ref ((Spill.frame F n slots pl ρ).protect rt) op watch es := by
  refine ⟨⟨r.routine.body,?_,r.routine.trap⟩,r.index⟩
  intro code pc stop n placed ret s hs x cd sent w data out pre step hr ok
  obtain ⟨dst,ch,run⟩ := r.routine.sound placed ret s hs x pre step hr ok
  refine ⟨dst,?_,run⟩
  cases out with
  | inl => trivial
  | inr => exact ⟨ch.1,ch.2.1,Keeps.scratch ch.2.2⟩

variable {ops : PureOp L V} {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ} {k : Consumer L B Γ₁ X}

def compact (r : Ref rt op watch ex.library) (w : Fin 32)
    (arg : CallFeed ops p c h) (x : TakenIn rt ops ex ι k watch adj) :
    LoweredIn rt ops ex ι (.perform op p c k) watch adj :=
  ⟨prepend (ex := ex) r w arg.code x.block,by
    intro F hf ρ sent Q tot v
    cases v with
    | perform pre _ next =>
      let args : RequestState A :=
        ⟨stack ρ ++ F,stack (c.split ρ).2 ++ F,p.evalVal V ops (c.split ρ).1⟩
      refine Implements.dispatch (k := k) (ops := ops) (ι := ι) (ρ := (c.split ρ).2)
        (arg := args) pre (action r.compact w arg.code x.block
          ⟨heightLen hf ρ,heightLen hf (c.split ρ).2,?_⟩)
        (fun y mid h => x.sound hf _ y (next y mid h))
      intro cd sent st ref _ ret code pc stop placed
      exact ⟨st,ref,⟨rt.refl,True.intro⟩,_,(arg.sound cd hf ρ ret st placed).mono fun _ h => h.elim⟩⟩

def pinned {pl : Placement Θ} (r : Ref (rt.protect 64) op watch ex.library)
    (w : Fin 32) (safe : SpillSafe rt 64)
    (arg : MixedRead ops p (c.split pl).1 (h+1))
    (x : Spill.Take rt ops ex ι n (c.split pl).2 k watch adj) :
    Spill.Cmd rt ops ex ι n pl (.perform op p c k) watch adj :=
  ⟨x.slots,prepend (ex := ex) r w arg.code x.block,by
    intro F hf ρ sent Q tot v
    cases v with
    | perform pre _ next =>
      let args : RequestState A := ⟨F,F,p.evalVal V ops (c.split ρ).1⟩
      refine Implements.dispatch (k := k) (ops := ops) (ι := ι) (ρ := (c.split ρ).2)
        (arg := args) pre (action (r.pinned F n x.slots pl ρ) w arg.code x.block ⟨hf,hf,?_⟩)
        (fun y mid h => (x.sound hf _ y (next y mid h)).alias fun hold => (hold.split c).2)
      intro cd sent st ref held ret code pc stop placed
      obtain ⟨g,t,run,mem,stable⟩ :=
        Spill.argument (c := c) arg hf ret held cd (rt.Allowed sent) placed
      obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
      exact ⟨t,valid,⟨ch,Keeps.scratch fun j _ => congrFun mem j⟩,g,run⟩⟩

end Sonatina.Typed.Lower.Calls
