import Backend.Evm.Lower.Compile
import Backend.Evm.Lower.Site
import Backend.Evm.Lower.Suffix
import Backend.Evm.Bound
import Sonatina.Dialects.Calls

/-! # Compiling a depth-polymorphic routine

The body starts with one return address under its argument. A local exit
collects all normal paths at a common rotation and dynamic jump. The
caller supplies the destination and an arbitrary suffix. The simulation
transports the body trace to that suffix, including reverts and traps. -/

set_option autoImplicit false
universe u p e i r err q b p'

namespace Sonatina.Typed.Lower.Calls
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {Id : Type i}
  {sig : Id → Ty L.Base × Ty L.Base} {ops : PureOp L V}
  {n pc stop : Nat} {code : List Opcode}

def types {B : Type u} (Id : Type i) (a : B) (_ : Id) := (Ty.base a, Ty.base a)

def pureOps {B : Type u} (sig : Id → Ty B × Ty B) : PureOp (CallOp.sig sig) V :=
  fun op => nomatch op

def runtimeWith (P : Ty L.Base → Ty L.Base → Type p') (rt : Runtime L R E)
    (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (run : T.Provider rt.machine) :
    Runtime ⟨L.Base,P,CallOp sig⟩ R E :=
  Backend.Runtime.ofCallsWith P rt T run

abbrev runtime (rt : Runtime L R E)
    (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (run : T.Provider rt.machine) :
    Runtime (CallOp.sig sig) R E :=
  Backend.Runtime.ofCalls rt T run

def framing (rt : Runtime L R E)
    (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (run : T.Provider rt.machine)
    [PRSA R] {Bad : E → Type b} (law : Framing rt Bad)
    (classify : ∀ e, Bad e ⊕ PLift (Bad e → False)) :
    Framing (runtime rt T run) Bad :=
  Backend.Framing.ofCalls rt T run law classify

def twice {B : Type u} (a : B) (f : Id) :
    Command (CallOp.sig (types Id a)) [.base a] [.base a] :=
  .perform (.call f) .var (.left .nil)
    (.muTilde (.perform (.call f) .var (.left .nil) .covar))

variable {rt : Runtime L R E} {watch : E → Prop}

/-- The caller's pure vocabulary does not enter the callee. -/
def retag {P : Ty L.Base → Ty L.Base → Type p'} {f : Id}
    {T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec} {run : T.Provider rt.machine}
    (x : Routine (runtime rt T run) (.call f) watch) :
    Routine (runtimeWith P rt T run) (.call f) watch :=
  ⟨x.body,x.sound,x.trap⟩

section
variable {S : Type u} {B : Ty S} {h : Nat}

/-- A relative body has one local exit for resuming the caller. All
return paths, including jumps from nested branches, share one rotation. -/
private structure Prefix (B : Ty S) (x : Block n [1+width B] true) where
  code : Closed n (width B + 1)
  sound : ∀ {image pc stop}, Placed code image pc stop ⟨⟩ →
    ∃ a : Labels [1+width B], Placed x.body image pc (firstPC a) (project x.live a) ∧
      Hits image x.live a ∧ ∀ (ret : Nat) (v : Val V B) cd st allowed,
        ∃ g, Machine.ReachesIn cd image allowed ⟨firstPC a,enc B v ++ [ret],st⟩ g
          ⟨stop,ret :: enc B v,st⟩

private def rotateExit (x : Block n [1+width B] true)
    (rot : Closed (1+width B) (width B + 1)) {g : Nat}
    (run : ∀ ret (v : Val V B) cd, Runs rot cd (enc B v ++ [ret]) (ret :: enc B v) g) :
    Prefix B x := by
  rcases x with ⟨_,i,fall,ok,body,gas⟩
  cases i with
  | keep i =>
    cases i
    refine ⟨link (fall := fall) body rot .nil,?_⟩
    intro image pc stop placed
    obtain ⟨mid,a,hit,mark,left,right⟩ := linkPaths (fall := fall) placed
    refine ⟨((a,mid),⟨⟩),left,⟨hit,True.intro⟩,?_⟩
    intro ret v cd st allowed
    have size := pushed (encLength B v) (show [ret].length = 1 from rfl)
    exact ⟨_,(runDest mark (size.symm ▸ right.entry) cd st).trans
      ((run ret v cd st right).mono fun _ no => no.elim)⟩
  | skip i =>
    cases i
    cases fall
    · refine ⟨link (fall := false) (reserve _ body) rot .nil,?_⟩
      intro image pc stop placed
      obtain ⟨mid,a,_,mark,left,right⟩ := linkPaths (fall := false) placed
      refine ⟨((a,mid),⟨⟩),unreserve left,True.intro,?_⟩
      intro ret v cd st allowed
      have size := pushed (encLength B v) (show [ret].length = 1 from rfl)
      exact ⟨_,(runDest mark (size.symm ▸ right.entry) cd st).trans
        ((run ret v cd st right).mono fun _ no => no.elim)⟩
    · refine ⟨body.before rot,?_⟩
      intro image pc stop placed
      obtain ⟨mid,left,right⟩ := placed.before
      exact ⟨((0,mid),⟨⟩),left,True.intro,fun ret v cd st _ =>
        ⟨_,(run ret v cd st right).mono fun _ no => no.elim⟩⟩

private def buildPrefix (B : Ty S) (x : Block n [1+width B] true) : Checked (Prefix B x) := do
  let roll ← checked [] .stackReach (move (width B) 1 0 false)
  have size := Nat.add_comm (width B) 1
  let rot := cast (congr (congrArg Closed size) (Eq.refl (width B + 1))) roll.code
  return rotateExit x rot (g := roll.gas) (by
    intro ret v cd
    refine Runs.reindex (roll.sound cd _ _ ?_ ?_) size rfl
    · exact (pushed (encLength B v) (show [ret].length = 1 from rfl)).trans size.symm
    · exact ⟨enc B v,[ret],[],encLength B v,rfl,(cat _ [ret] []).symm,by rw [nilR]; rfl⟩)

/-- Run the direct prefix at relative height in an image ending at its
return instruction. The checked peak bounds every stack reached there,
which supplies the headroom for transporting the trace above the caller. -/
private theorem isolate {pre : Nat} {x : Closed pre (h+1)}
    (placed : Placed ((x.before .jumpDyn).shift n) code pc stop ⟨⟩)
    (safe : (x.before .stop).directSafe = true) {s suffix : List Nat}
    (hs : s.length = pre) (len : suffix.length = n) (cd : CallData) (w : World) :
    ∃ image mid, Placed x image pc mid ⟨⟩ ∧
      Placed (.jumpDyn (h := h)) code mid stop ⟨⟩ ∧
      Suffix cd image code ⟨pc,s,w⟩ suffix := by
  have room := placed.peak
  rw [Fragment.shift_maxStack,← len,← Fragment.stop_peak] at room
  obtain ⟨image,mid,closed,front,jump,fetch,target⟩ :=
    (Placed.unshift (x := x.before .jumpDyn) (i := ⟨⟩) placed).stopInstead
  refine ⟨image,mid,front,jump,?_,?_,target⟩
  · intro t g path
    exact Nat.le_trans (Nat.add_le_add_right (closed.envelope safe hs path).1 _) room
  · intro t g op path read ne
    have env := closed.envelope safe hs path
    exact ⟨fetch read ne,fun bad => env.2.2.2.2 (bad ▸ read),fun bad => env.2.2.2.1 (bad ▸ read)⟩

private theorem restore {image : List Opcode} {pc mid stop ret g : Nat} {suffix s t : List Nat}
    {cd : CallData} {w dst : World} {allowed : Access → Prop}
    (sfx : Suffix cd image code ⟨pc,s ++ [ret],w⟩ suffix)
    (jump : Placed (.jumpDyn (h := h)) code mid stop ⟨⟩)
    (path : Machine.ReachesIn cd image allowed ⟨pc,s ++ [ret],w⟩ g ⟨mid,ret :: t,dst⟩) :
    Finishes cd code allowed ⟨pc,s ++ ret :: suffix,w⟩ none (.resume ret (t ++ suffix)) dst := by
  have room : (t ++ suffix).length + 1 ≤ 1024 := by
    rw [len,Nat.add_one,← Nat.succ_add]
    exact sfx.room path.toReaches
  obtain ⟨g',run⟩ := sfx.reaches path
  change Machine.ReachesIn _ _ _ ⟨pc,(s ++ [ret]) ++ suffix,w⟩ _ _ at run
  rw [cat] at run
  exact ⟨g'+8,True.intro,fun k hit => run.trans (Placed.runJumpDyn jump room hit cd dst)⟩
end

private abbrev returns {S : Type u} (B : Ty S) : Exits 1 [B] :=
  Exits.push [] (Exits.empty.lift 1)

private def finishRoutine (rt : Runtime L R E)
    (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (run : T.Provider rt.machine) (f : Id)
    (l : TakenIn.{u,p,e,r,err,q} rt ops (returns (sig f).2) (T.body f).thinΔ
      (CallTable.bindArg (T.body f).thinΓ (T.body f).term) watch true) :
    Checked (Routine (runtime rt T run) (.call f) watch) := do
  let p ← buildPrefix (sig f).2 l.block
  if safe : (p.code.before .stop).directSafe then
    return ⟨p.code.before .jumpDyn, by
      intro code pc stop n placed ret suffix len x cd sent w data out pre eq ref clean
      obtain ⟨image,mid,front,jump,sfx⟩ := isolate placed safe
        (pushed (encLength (sig f).1 x) (show [ret].length = 1 from rfl)) len cd w
      obtain ⟨a,placed',hits,after⟩ := p.sound front
      have path := CallTable.enterPath (L := L) (m := rt.machine) (ops := @ops) (x := x)
        (T.body f).thinΓ (run.path f x sent)
      change run.machine (⟨.call f,x⟩,sent) = out at eq
      rw [eq] at path
      have sim := @l.sound [ret] rfl ⟨⟩ x sent _ true
        (CallTable.enter (L := L) (ops := @ops) (r := rt.spec) (x := x)
          (T.body f).thinΓ (T.verify f x sent pre))
      obtain ⟨dst,change,_,_,_,res⟩ := sim.run (data := data) path ref
        (by cases out <;> exact clean) True.intro True.intro (a := a) placed' hits True.intro (fun _ => rfl)
      refine ⟨dst,by cases out <;> exact change,?_⟩
      rcases out with e | ⟨y,t⟩
      · obtain ⟨g,done⟩ := sfx.abort (data := data) res
        change Machine.EndsIn _ _ _ ⟨pc,(enc (sig f).1 x ++ [ret]) ++ suffix,w⟩ _ _ at done
        rw [cat] at done
        exact ⟨g,True.intro,done⟩
      · obtain ⟨g,roll⟩ := after ret y cd dst (rt.Allowed sent)
        exact restore sfx jump (Machine.ReachesIn.trans res roll), by
      intro code pc stop n placed ret suffix len x cd sent w err pre eq ref mark
      obtain ⟨image,mid,front,_,sfx⟩ := isolate placed safe
        (pushed (encLength (sig f).1 x) (show [ret].length = 1 from rfl)) len cd w
      obtain ⟨a,placed',hits,_⟩ := p.sound front
      have path := CallTable.enterPath (L := L) (m := rt.machine) (ops := @ops) (x := x)
        (T.body f).thinΓ (run.path f x sent)
      change run.machine (⟨.call f,x⟩,sent) = .inl err at eq
      rw [eq] at path
      have sim := @l.sound [ret] rfl ⟨⟩ x sent _ true
        (CallTable.enter (L := L) (ops := @ops) (r := rt.spec) (x := x)
          (T.body f).thinΓ (T.verify f x sent pre))
      have trapped := sfx.trap (sim.trap path mark ref True.intro True.intro
        (a := a) placed' hits True.intro (fun _ => rfl))
      change AtForbidden _ _ _ ⟨pc,(enc (sig f).1 x ++ [ret]) ++ suffix,w⟩ at trapped
      rw [cat] at trapped
      exact trapped⟩
  else throw ⟨[],.unsupportedLayout⟩

/-- Compile once, including monitoring of exceptional exits inside the routine.
The direct prefix must not inspect its enclosing code or rely on another
dynamic invocation. Its sole dynamic jump is the compiler's epilogue. -/
def compileWatching (rt : Runtime L R E)
    (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (run : T.Provider rt.machine) (compiler : PureCompiler (L := L) ops)
    (effects : Observers rt watch) (w : Fin 32) (f : Id) :
    Checked (Routine (runtime rt T run) (.call f) watch) :=
  (consumerWatching [] compiler effects w (returns (sig f).2)
    (T.body f).thinΔ (CallTable.bindArg (T.body f).thinΓ (T.body f).term) true
    (fun x => .done (finishRoutine rt T run f x))).run

def compile (rt : Runtime L R E)
    (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (run : T.Provider rt.machine) (compiler : PureCompiler (L := L) ops)
    (effects : EffectCompiler rt) (w : Fin 32) (f : Id) :
    Checked (Routine (runtime rt T run) (.call f)) :=
  compileWatching rt T run compiler (EffectCompiler.unwatched effects) w f

end Sonatina.Typed.Lower.Calls
