import Backend.Evm.Lower.Compile
import Sonatina.Dialects.Calls

/-! # Linking verified sequent bodies

An entry has one shared label. Every invocation imports that label and binds a
fresh local return label. A callee sees the caller's return PC below the
argument and an opaque suffix below the PC. -/

set_option autoImplicit false
universe u p e i r err q b p'

namespace Sonatina.Typed.Lower.Calls
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {Id : Type i}
  {sig : Id → Ty L.Base × Ty L.Base} {ops : PureOp L V} {a : L.Base}
  {n pc stop dest entry addr : Nat} {cd : CallData} {code : List Opcode}

def types {B : Type u} (Id : Type i) (a : B) (_ : Id) := (Ty.base a, Ty.base a)

def pureOps {B : Type u} (sig : Id → Ty B × Ty B) : PureOp (CallOp.sig sig) V :=
  fun op => nomatch op

def runtimeWith (P : Ty L.Base → Ty L.Base → Type p') (rt : Runtime L R E) (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine) :
    Runtime ⟨L.Base,P,CallOp sig⟩ R E :=
  Backend.Runtime.ofCallsWith P rt T run

abbrev runtime (rt : Runtime L R E) (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine) :
    Runtime (CallOp.sig sig) R E :=
  Backend.Runtime.ofCalls rt T run

def framing (rt : Runtime L R E) (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine)
    [PRSA R] {Bad : E → Type b} (law : Framing rt Bad)
    (classify : ∀ e, Bad e ⊕ PLift (Bad e → False)) :
    Framing (runtime rt T run) Bad :=
  Backend.Framing.ofCalls rt T run law classify

def twice {B : Type u} (a : B) (f : Id) :
    Command (CallOp.sig (types Id a)) [.base a] [.base a] :=
  .perform (.call f) .var (.left .nil)
    (.muTilde (.perform (.call f) .var (.left .nil) .covar))

variable {A B : Ty L.Base} {rt : Runtime L R E}

def resumeAt {S : Type u} {B : Ty S} (ret : Nat) (suffix : List Nat) (data : Bytes) :
    Relational.Out R E (Val V B) → Result
  | .inl _ => .abort data
  | .inr (x,_) => .resume ret (enc B x ++ suffix)

/-- A closed body at a given caller depth. Its proof has no access to the
contents of the suffix, and must account for both stops and normal replies. -/
structure Routine (rt : Runtime L R E) (op : L.Eff A B) (n : Nat) where
  body : Fragment (n+1+width A) none ⟨[],[]⟩
  sound : ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
    ∀ (ret : Nat) (suffix : List Nat), suffix.length = n →
    ∀ (x : Val V A) {cd sent w data out}, rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = out → rt.Refines sent cd w → good rt data out →
    ∃ dst, changes rt cd sent w dst out ∧
      Finishes cd code (rt.Allowed sent) ⟨pc,enc A x ++ ret :: suffix,w⟩ none
        (resumeAt (B := B) ret suffix data out) dst

/-- The caller's pure vocabulary does not enter the callee. -/
def retag {P : Ty L.Base → Ty L.Base → Type p'} {f : Id}
    {T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec} {run : T.Provider rt.machine}
    (x : Routine (runtime rt T run) (.call f) n) :
    Routine (runtimeWith P rt T run) (.call f) n :=
  ⟨x.body, by
    intro code pc stop p ret suffix h a cd sent w data out pre eq ref ok
    exact x.sound p ret suffix h a pre eq ref ok⟩

def finishRoutine (rt : Runtime L R E) (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine) (f : Id) (n : Nat)
    (l : TakenIn.{u,p,e,r,err,q} rt ops (.subroutine n) (T.body f).thinΔ
      (CallTable.bindArg (T.body f).thinΓ (T.body f).term)) :
    Routine (runtime rt T run) (.call f) n := by
  refine ⟨l.block.close rfl,?_⟩
  intro code pc stop placed ret suffix len x cd sent w data out pre eq ref clean
  obtain ⟨a,p,hits,adj⟩ := Block.closed placed
  have path := CallTable.enterPath (L := L) (m := rt.machine) (ops := @ops) (x := x)
    (T.body f).thinΓ (run.path f x sent)
  change run.machine (⟨.call f,x⟩,sent) = out at eq
  rw [eq] at path
  have sim := @l.sound (ret :: suffix) (congrArg Nat.succ len) ⟨⟩ x sent _ true
    (CallTable.enter (L := L) (ops := @ops) (r := rt.spec) (x := x) (T.body f).thinΓ (T.verify f x sent pre))
  obtain ⟨dst,change,_,res⟩ := sim.run (data := data) path ref (by cases out <;> exact clean)
    True.intro True.intro (a := a) p hits adj
  refine ⟨dst,by cases out <;> exact change,?_⟩
  rcases out with e | ⟨y,t⟩
  · exact res.weaken (fun _ => True.intro)
  · dsimp only [result,Exits.exit,Exits.subroutine,ExitDesc.exit,Sum.elim] at res
    rw [Nat.sub_self,List.drop_zero] at res
    exact res.weaken (fun _ => True.intro)

/-- Compile with the return address and the caller's suffix pinned. -/
def compile (rt : Runtime L R E) (T : CallTable.{u,p,e,0,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec) (run : T.Provider rt.machine)
    (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (f : Id) (n : Nat) :
    Checked (Routine (runtime rt T run) (.call f) n) :=
  (consumerWatching [] compiler (EffectCompiler.unwatched effects) w (.subroutine n)
    (T.body f).thinΔ (CallTable.bindArg (T.body f).thinΓ (T.body f).term) false
    (fun x => .done (.ok (finishRoutine rt T run f n x)))).run

/-- A caller may reuse a body at another ambient height only if the two
emissions coincide at every byte offset and the relative peak covers it. -/
structure Fits {op : L.Eff A B} (base : Routine rt op 0) (atDepth : Routine rt op n) : Prop where
  same : ∀ off tail, atDepth.body.emitAt off tail = base.body.emitAt off tail
  peak : atDepth.body.maxStack ≤ base.body.maxStack + n

theorem Fits.zero {op : L.Eff A B} (x : Routine rt op 0) : Fits x x :=
  ⟨fun _ _ => rfl, Nat.le_refl _⟩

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
The argument producer starts above the freshly pushed PC. -/
def site {op : L.Eff A B} {h : Nat} (w : Fin 32) (base : Routine rt op 0) (n : Nat)
    (arg : Closed (h+1) (n+1+width A)) :
    Fragment h (some (n+width B)) ⟨[],[1+width A]⟩ :=
  .block (.seq (.pushLabel w (n+width B)) (.parallel .nil (.left (.right .nil)))
      (.before arg (jump w (width A) n base.body.maxStack)))
    (.link (.right (.left .nil)) (.left .nil)) .skip

def arrival {S : Type u} {B : Ty S} (dest : Nat) (suffix : List Nat) (data : Bytes) :
    Relational.Out R E (Val V B) → Result
  | .inl _ => .abort data
  | .inr (x,_) => .jump dest (enc B x ++ suffix)

theorem runSite {op : L.Eff A B} {h : Nat} {w : Fin 32} {base : Routine rt op 0} {body : Routine rt op n}
    (fits : Fits base body) {arg : Closed (h+1) (n+1+width A)}
    (placed : Placed (site w base n arg) code pc stop (addr,⟨⟩))
    (hit : jumpTarget code addr = some entry) (mark : nth? code entry = some .jumpdest)
    (callee : Placed base.body code (entry+1) dest ⟨⟩)
    {s suffix : List Nat} (hs : s.length = h) (hn : suffix.length = n)
    {x : Val V A} {cost : Nat}
    (eval : ∀ ret, Runs arg cd (ret :: s) (enc A x ++ ret :: suffix) cost)
    {sent st data out} (pre : rt.spec.Pre (⟨op,x⟩,sent)) (eq : rt.machine (⟨op,x⟩,sent) = out)
    (ref : rt.Refines sent cd st) (clean : good rt data out) :
    ∃ dst, changes rt cd sent st dst out ∧
      Finishes cd code (rt.Allowed sent) ⟨pc,s,st⟩ none (arrival (B := B) stop suffix data out) dst := by
  obtain ⟨k,ret,target,here,before,after⟩ := placed.link
  cases after.skip
  obtain ⟨_,push,rest⟩ := before.parallel
  obtain ⟨_,feed,jmp⟩ := rest.before
  have j := atJump (addr := addr) jmp
  have here' := callee.changeHeight fits.same (Nat.le_trans fits.peak j.callPeak)
  obtain ⟨dst,change,done⟩ := body.sound here' ret suffix hn x pre eq ref clean
  have lenA := pushed (encLength A x) (show (ret :: suffix).length = n+1 from congrArg Nat.succ hn)
  have into := (push.runPushLabel (a := ret) (allowed := rt.Allowed sent) hs cd st).trans
    (((eval ret st feed).mono (fun _ z => z.elim)).trans
      ((j.runCallJump (lenA.trans (shift _ _)) hit cd st).trans
        (runDest mark (Nat.le_trans (Nat.le_of_eq lenA) here'.entry) cd st)))
  refine ⟨dst,change,Finishes.prepend (b := none) into ?_⟩
  rcases out with e | ⟨y,t⟩
  · exact done
  · obtain ⟨g,_,run⟩ := done
    exact ⟨g+1,True.intro,(run k target).trans
      (runDest here (Nat.le_trans (Nat.le_of_eq (pushed (encLength _ _) hn)) after.entry) cd dst)⟩

variable {Γ Γ₁ Θ : Ctx L.Base} {I J : List Nat} {Δ : Ctx L.Base} {rc : All ReturnCode Δ}

/-- Open code carries the semantic obligations for its label environment.
Two same-height labels can require different implementations. -/
structure Object (n : Nat) (I : List Nat)
    (spec : List Opcode → Nat → Prop) where
  body : Fragment n none ⟨[],I⟩
  needs : List Opcode → Addresses I → Prop
  sound : ∀ {code pc stop i}, Placed body code pc stop i → needs code i → spec code pc

def termination {S : Type u} {Δ : Ctx S} (rc : All ReturnCode Δ) (data : Bytes) :
    Relational.Out R E (ExitVal V Δ) → Result
  | .inl _ => .abort data
  | .inr (z,_) => .ret (encodeReturns rc z)

structure Executes (rt : Runtime L R E) (rc : All ReturnCode Δ) (code : List Opcode) (pc : Nat)
    (s : List Nat) (sent : R) (f : Relational.Comp R E (ExitVal V Δ))
    (fuel : Fuel.Run R E (ExitVal V Δ)) (depth : Nat) : Prop where
  run : ∀ {cd out st data}, f sent out → rt.Refines sent cd st → good rt data out →
    ∃ dst, changes rt cd sent st dst out ∧
      Finishes cd code (rt.Allowed sent) ⟨pc,s,st⟩ none
        (termination rc data out) dst

  progress : ∀ {cd st k}, fuel sent (k + depth) = none → rt.Refines sent cd st →
    Spends cd code (rt.Allowed sent) ⟨pc,s,st⟩ k

abbrev Main (rt : Runtime L R E) (ops : PureOp L V) (rc : All ReturnCode Δ)
    (d : Command L Γ Δ) (I : List Nat) :=
  Object (ctxWidth Γ) I fun code pc =>
    ∀ (ρ : Env V Γ) {sent} {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Command.Verify ops rt.spec tot Q d ρ sent →
      Executes rt rc code pc (stack ρ) sent (d.eval (ElgotModel.rel rt.machine ops) ρ)
        (d.eval (ElgotModel.fuel rt.machine ops) ρ) (loopDepth d)

abbrev Tail (rt : Runtime L R E) (ops : PureOp L V) (rc : All ReturnCode Δ)
    (k : Consumer L B Γ₁ Δ) (I : List Nat) :=
  Object (ctxWidth Γ₁ + width B) I fun code pc =>
    ∀ (ρ : Env V Γ₁) (x : Val V B) {sent} {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.Verify ops rt.spec tot Q k ρ x sent →
      Executes rt rc code pc (enc B x ++ stack ρ) sent (k.eval (ElgotModel.rel rt.machine ops) ρ x)
        (k.eval (ElgotModel.fuel rt.machine ops) ρ x) (bodyDepth k)



def bind {src : Command L (B :: Γ₁) Δ} (main : Main rt ops rc src I) : Tail rt ops rc (.muTilde (Γ := Γ₁) (A := B) src) I where
  body := main.body
  needs := main.needs
  sound := by
    intro code pc stop i p need ρ x sent Q tot verify
    cases verify with
    | muTilde v => exact main.sound p need (x,ρ) v

variable {d : Command L Γ Δ} {k : Consumer L B Γ₁ Δ} {op : L.Eff A B}

/-- A continuation without call imports comes directly from the ordinary
lowerer, including all its local control transfers and effects. -/
def tail (rc : All ReturnCode Δ) (l : Taken rt ops (.terminal rc) k) :
    {x : Tail rt ops rc k [] // ∀ code, x.needs code ⟨⟩} := by
  refine ⟨⟨l.block.close (Exits.terminal_ports rc),fun _ _ => True,?_⟩,fun _ => True.intro⟩
  intro code pc stop i placed _ ρ x sent Q tot v
  obtain ⟨a,p,hits,adj⟩ := Block.closed placed
  have sim := @l.sound [] rfl ρ x sent Q tot v
  rw [nilR] at sim
  refine ⟨?_,fun timeout ref => sim.progress timeout ref True.intro True.intro (a := a) p hits adj⟩
  intro cd out st data path ref clean
  obtain ⟨dst,ch,_,run⟩ := sim.run path ref clean True.intro True.intro (a := a) p hits adj
  refine ⟨dst,ch,?_⟩
  rcases out with e | ⟨z,t⟩
  · exact run.weaken (fun _ => True.intro)
  · rw [result,Exits.terminal_exit] at run
    exact run.weaken (fun _ => True.intro)

def Offers (base : Routine rt op 0) (code : List Opcode) (addr : Nat) :=
  ∃ entry stop, jumpTarget code addr = some entry ∧ nth? code entry = some .jumpdest ∧
    Placed base.body code (entry+1) stop ⟨⟩

/-- The additional one-word occurrence passed to the producer is the
return address. It belongs entirely to the right support of the cut. -/
def invoke {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ}
    {base : Routine rt op 0} {body : Routine rt op (ctxWidth Γ₁)}
    (w : Fin 32) (fits : Fits base body)
    (arg : Feed ops p (.right (x := .base a) c) 0)
    (next : Tail rt ops rc k I) (wiring : Cover [1+width A] I J) :
    Main rt ops rc (.perform op p c k) J where
  body := (site w base (ctxWidth Γ₁) arg.code).seq (.parallel .nil wiring) next.body
  needs code i := Offers base code (wiring.split i).1.1 ∧ next.needs code (wiring.split i).2
  sound := by
    rintro code pc stop i placed ⟨⟨entry,dest,hit,mark,callee⟩,req⟩ ρ sent Q tot v
    obtain ⟨m,first,last⟩ := placed.parallel
    cases v with
    | perform pre _ further =>
      let x := p.evalVal V ops (c.split ρ).1
      let suffix := stack (c.split ρ).2
      have ev {cd : CallData} (ret : Nat) : Runs arg.code cd (ret :: stack ρ) (enc A x ++ ret :: suffix) arg.gas := by
        have h := @arg.sound cd [] rfl (ret,ρ)
        rw [nilR,nilR] at h
        exact @h
      refine ⟨?_,?_⟩
      · intro cd out st data run ref ok
        have call := runSite fits first hit mark callee (stack_length ρ)
          (stack_length (c.split ρ).2) (x := x) (ev (cd := cd)) (sent := sent) (data := data) pre rfl ref
        change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (c.split ρ).2)
          (rt.machine (⟨op,x⟩,sent)) out at run
        have post := rt.ev (⟨op,x⟩,sent) pre
        cases eq : rt.machine (⟨op,x⟩,sent) with
        | inl e =>
          rw [eq] at run call
          cases run.down.down
          exact call ok
        | inr pair =>
          rcases pair with ⟨y,t⟩
          rw [eq] at run call post
          obtain ⟨w',⟨valid,change⟩,_,_,go⟩ := call True.intro
          obtain ⟨dst,changed,done⟩ :=
            (next.sound last req _ y (further y t post)).run run valid ok
          exact ⟨dst,changes.trans change changed,Finishes.prepend (b := none) go
            (done.mono (rt.allowedMono change))⟩
      · intro cd st k' timeout ref
        change Fuel.resume (k.eval (ElgotModel.fuel rt.machine ops) (c.split ρ).2)
          (rt.machine (⟨op,x⟩,sent)) _ = none at timeout
        have post := rt.ev (⟨op,x⟩,sent) pre
        cases eq : rt.machine (⟨op,x⟩,sent) with
        | inl e => rw [eq] at timeout; contradiction
        | inr pair =>
          rcases pair with ⟨y,t⟩
          rw [eq] at timeout post
          obtain ⟨_,⟨valid,change⟩,_,_,go⟩ := runSite fits first hit mark callee (stack_length ρ)
            (stack_length (c.split ρ).2) (x := x) (ev (cd := cd)) (data := []) pre eq ref True.intro
          exact Spends.before go (((next.sound last req _ y (further y t post)).progress timeout valid).mono
            (rt.allowedMono change))

/-- Append one shared body, discharging one import. The remaining
requirements can be discharged by further applications of this rule. -/
def attach (base : Routine rt op 0) (caller : Main rt ops rc d ((1+width A) :: I)) :
    Main rt ops rc d I where
  body := caller.body.block (.link (.right (Split.allRight I).flip) (Cover.allRight I).flip) base.body
  needs code i := ∀ a, Offers base code a → caller.needs code (a,i)
  sound := by
    intro code pc stop i placed supply
    obtain ⟨entry,a,hit,here,main,callee⟩ := placed.link
    rw [Sep.splitFlip,passSplit] at main
    change Placed caller.body code pc entry (a,(Split.allRight I).flip.merge i ⟨⟩) at main
    rw [passMerge] at main
    exact caller.sound main (supply a ⟨entry,stop,hit,here,callee⟩)

/-- A closed table and a loader yield the ordinary verified program. -/
def link (main : Main.{u,p,e,r,err,q} rt ops rc d [])
    (closed : ∀ code, main.needs code ⟨⟩) (input : Input Γ) :
    StateProgram.{u,p,e,r,err,q} rt ops input d (encodeReturns rc) where
  fragment := input.code.before main.body
  gas := none
  spillSlots := 0
  sound := by
    intro code asm cd sent z sent' w _ _ v path ref
    obtain ⟨_,loader,sites⟩ := (assemble_placed asm).before
    obtain ⟨dst,ch,_,_,go⟩ := (main.sound sites (closed code) _ v).run (data := []) path ref True.intro
    exact ⟨_,dst,True.intro,((input.sound cd w loader).mono (fun _ no => no.elim)).ends go,ch⟩
  abort := by
    intro code asm cd sent e data w _ _ v path clean ref
    obtain ⟨_,loader,sites⟩ := (assemble_placed asm).before
    obtain ⟨_,_,_,_,halt⟩ := (main.sound sites (closed code) _ v).run (data := data) path ref clean
    exact ⟨_,True.intro,((input.sound cd w loader).mono (fun _ no => no.elim)).ends halt⟩

  progress := by
    intro code asm cd sent w _ _ v ref k timeout
    obtain ⟨_,loader,sites⟩ := (assemble_placed asm).before
    exact Spends.before ((input.sound cd w loader).mono (fun _ no => no.elim))
      ((main.sound sites (closed code) _ v).progress timeout ref)

/-- Compile an actual call operand with the same producer traversal used
by ordinary requests. The import cover chooses a new or shared entry. -/
def perform {base : Routine rt op 0} {body : Routine rt op (ctxWidth Γ₁)}
    (compiler : PureCompiler (L := L) ops) (w : Fin 32) (pcSort : L.Base)
    (fits : Fits base body) (p : Producer L A Γ) (c : Cover Γ Γ₁ Θ)
    (next : Tail rt ops rc k I) (wiring : Cover [1+width A] I J) (path : Trail := []) :
    Checked {x : Main rt ops rc (.perform op p c k) J //
      ∀ code i, Offers base code (wiring.split i).1.1 →
        next.needs code (wiring.split i).2 → x.needs code i} :=
  (producer path compiler p (.compact (.right (x := .base pcSort) c) 0)
    (fun arg => .done (.ok ⟨invoke w fits arg next wiring,fun _ _ h t => ⟨h,t⟩⟩))).run

/-- The two sites contract their imports. Only the first compilation of
the table entry produces code. -/
def program (rt : Runtime L R E) (T : CallTable (L := L) (types Id a) (@ops) rt.spec) (run : T.Provider rt.machine)
    (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (f : Id) :
    Checked (StateProgram.{u,0,i,r,err,0} (runtime rt T run) (pureOps (types Id a))
      (Input.words a 1) (twice a f)) := do
  let base ← compile rt T run compiler effects w f 0
  let ops : PureOp (CallOp.sig (types Id a)) V := pureOps _
  let plain : PureCompiler (L := CallOp.sig (types Id a)) (@ops) := fun op => nomatch op
  let rc : All ReturnCode [Ty.base a] := (.word,⟨⟩)
  let final ← (consumer [.perform,.muTilde,.perform] plain
    (rt := runtime rt T run) (fun _ _ => none) w (.terminal (Δ := [Ty.base a]) rc) .covar false
    (fun x => .done (.ok (tail (rt := runtime rt T run) rc x)))).run
  let second ← perform plain w a (.zero base) .var (.left .nil) final.val (.left .nil) [.muTilde,.perform]
  let first ← perform plain w a (.zero base) .var (.left .nil) (bind second.val) (.both .nil)
  return link (attach base first.val) (by
    intro code addr offer
    exact first.property _ _ offer (second.property _ (addr,⟨⟩) offer (final.property code))) (Input.words a 1)

end Sonatina.Typed.Lower.Calls

namespace Sonatina.Typed.Lower.Calls
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {rt : Runtime L R E}
  {a : L.Base} {op : L.Eff (.base a) (.base a)} {n : Nat}

/-- A common invocation after a control-flow merge. Pin the caller's PC
under the word, enter the one emitted body and resume at the local label.
The callee is compiled at this exact ambient height. -/
def Routine.closed (body : Routine rt op n) (w : Fin 32) : Closed (n+1) (n+1) :=
  .block (.seq (.pushLabel w (n+1)) (.parallel .nil (.left .nil))
    (.before (.swap ⟨0,by decide⟩ (Nat.succ_lt_succ (Nat.succ_pos _)))
      (.block (.jump w) .forward body.body))) .forward .skip

theorem Routine.runClosed (body : Routine rt op n) {w : Fin 32}
    {code pc stop} (placed : Placed (body.closed w) code pc stop ⟨⟩)
    {suffix : List Nat} (hn : suffix.length = n)
    {x : Nat} {sent st cd data out} (pre : rt.spec.Pre (⟨op,x⟩,sent)) (eq : rt.machine (⟨op,x⟩,sent) = out)
    (ref : rt.Refines sent cd st) (clean : good rt data out) :
    ∃ dst, changes rt cd sent st dst out ∧
      Finishes cd code (rt.Allowed sent) ⟨pc,x :: suffix,st⟩ none
        (arrival (B := .base a) stop suffix data out) dst := by
  obtain ⟨k,ret,target,here,before,after⟩ := placed.forward
  cases after.skip
  obtain ⟨_,push,rest⟩ := before.parallel
  obtain ⟨_,swap,jmp⟩ := rest.before
  obtain ⟨entry,addr,hit,mark,jump,callee⟩ := jmp.forward
  obtain ⟨dst,change,done⟩ := body.sound callee ret suffix hn x pre eq ref clean
  have into := (push.runPushLabel (a := ret) (allowed := rt.Allowed sent)
    (s := x :: suffix) (congrArg Nat.succ hn) cd st).trans
    (((Runs.swap (x := ret) (y := x) (cd := cd) hn st swap).mono (fun _ z => z.elim)).trans
      ((jump.runJump (s := x :: ret :: suffix) (congrArg (· + 2) hn) hit cd st).trans
        (runDest mark (Nat.le_trans (Nat.le_of_eq (congrArg (· + 2) hn)) callee.entry) cd st)))
  refine ⟨dst,change,Finishes.prepend (b := none) into ?_⟩
  rcases out with _ | ⟨y,t⟩
  · exact done
  · obtain ⟨g,_,run⟩ := done
    exact ⟨g+1,True.intro,(run k target).trans
      (runDest (s := y :: suffix) here (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ hn)) after.entry) cd dst)⟩

end Sonatina.Typed.Lower.Calls
