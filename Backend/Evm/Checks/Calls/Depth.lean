import Backend.Evm.Lower.Calls
import Backend.Evm.Lower.Pure
import Backend.Evm.Dialects.WordArith

/-! # Shared return code at unequal caller depths

Compute f(f(x) + y). The first call must preserve y below its return
address. The second consumes both operands and has an empty caller suffix. -/

set_option autoImplicit false
namespace Sonatina.Checks.Calls.Depth
open Prelude Sequent Typed Typed.Lower Typed.Lower.Calls

private abbrev W : Ty Unit := .base ()
private abbrev K := WordArith.sig ()
private abbrev sig := types Unit ()
private abbrev L : Sig := ⟨Unit, WordArith (), CallOp sig⟩
private abbrev ops : PureOp L V := WordArith.nat (w := ()) (V := V) rfl

def inc (x : Nat) := wrap256 (1 + x)

private def table : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := K) sig ops (silent K).spec where
  body _ := .full <| .cut (.prim .add (.pair (.prim .one .unit) (.right .nil) .var))
    (.left .nil) .covar
  pre _ _ _ := PUnit
  post _ x s _ out := PLift (out = .inr (inc x,s))
  verify _ _ _ _ := .cut (.covar ⟨rfl⟩)

private def run := table.acyclic (silent K).machine (fun _ => trivial)

private def rt : Runtime L Unit Unit :=
  runtimeWith (L := K) L.Pure (silent K) table run

private def compiler : PureCompiler (L := L) ops :=
  fun op h => (compileWord () op h).map fun p => ⟨p.code,p.gas,p.sound⟩

private def byte : Fin 32 := ⟨0,by decide⟩

private def shared : Routine rt (.call ()) :=
  let routine := (Calls.compile (silent K) table run (compileWord ()) (fun _ _ => none) byte ()).toOption
  retag (L := K) (P := L.Pure) (rt := silent K) (T := table) (run := run) (f := ())
    (routine.get (by decide +kernel))

private def library : Calls.Library rt (fun _ => False) where
  entries := [shared.entry]
  resolve := by
    intro A B op
    cases op with
    | call f => cases f; exact some ⟨shared,.here⟩

private def lower {Γ : Ctx Unit} (input : Input Γ) (d : Command L Γ [W]) :
    Checked (StateProgram.{0,0,0,0,0,0} rt ops input d) :=
  compileToExcept (rt := rt) (ops := ops) compiler (fun _ _ => none) byte input d (.word,⟨⟩) library

private def sum : Producer L W [W,W] :=
  .prim .add (.pair .var (.left (.right .nil)) .var)

def caller : Command L [W,W] [W] :=
  .perform (.call ()) .var (.left (.right .nil)) (.muTilde
    (.perform (.call ()) sum (.left (.left .nil)) .covar))

private def compiled := (lower (Input.words () 2) caller).toOption.get (by decide +kernel)

def code := (assemble compiled.fragment).get (by decide +kernel)

def answer (cd : CallData) :=
  inc (wrap256 (inc (wrap256 (cd.word 0)) + wrap256 (cd.word 32)))

private def verify (cd : CallData) :
    Command.Verify ops rt.spec true (Δ := [W])
      (fun out => PLift (out = .inr (.inl (answer cd),())))
      caller ((Input.words () 2).read cd) () := by
  refine .perform ⟨⟩ ?_ ?_
  · intro e stop; cases stop.down
  intro y s first
  cases first.down
  refine .muTilde (.perform ⟨⟩ ?_ ?_)
  · intro e stop; cases stop.down
  intro z t second
  cases second.down
  exact .covar ⟨rfl⟩

private abbrev Pair : Ty Unit := .tensor W W

/-- The first call runs on the back edge with the counter and the join
capture underneath. The second call runs in the handler at depth zero. -/
private def body : Consumer L Pair [] [Pair,W] :=
  .splitBoth (.cut (.prim .iszero .var) (.both (.right .nil))
    (.caseSum
      (.drop (.perform (.call ()) .var (.right (.left .nil)) (.muTilde
        (.cut (.pair (.prim .pred .var) (.right (.left .nil)) .var)
          (.left (.left .nil)) .covar))))
      (.left (.both .nil)) (.left (.right .nil))
      (.drop (.cut .var (.left .nil) .covar))))

def control : Command L [W,W,W] [W] :=
  .join (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) (.loop body))
    (.left (.left (.right .nil))) (.right .nil)
    (.muTilde (.perform (.call ()) sum (.left (.left .nil)) .covar))

private def rounds : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => rounds n (inc x)

private theorem nonzero {n : Nat} (bound : n+1 < wordMod) :
    ops .iszero (n+1) = .inl () :=
  if_neg (fun eq : wrap256 (n+1) = 0 => nomatch (wrap256_of_lt bound).symm.trans eq)

def controlAnswer (cd : CallData) :=
  inc (wrap256 (rounds (wrap256 (cd.word 0)) (wrap256 (cd.word 32)) + wrap256 (cd.word 64)))

private def controlVerify (cd : CallData) :
    Command.Verify ops rt.spec true (Δ := [W])
      (fun out => PLift (out = .inr (.inl (controlAnswer cd),())))
      control ((Input.words () 3).read cd) () := by
  let result := rounds (wrap256 (cd.word 0)) (wrap256 (cd.word 32))
  let inv := fun (n : Nat) (a : Val V Pair) (_ : Unit) =>
    PLift (a.1 = n ∧ n < wordMod ∧ rounds n a.2 = result)
  refine .join (fun a _ => PLift (a = result))
    (.cut (.loopCount inv (wrap256 (cd.word 0)) ⟨rfl,Nat.mod_lt _ (by decide),rfl⟩ ?_)) ?_
  · rintro n ⟨i,x⟩ s ⟨eq,bound,h⟩
    change i = n at eq
    subst n
    cases s
    refine .splitBoth (.cut ?_)
    cases i with
    | zero => exact .inr (.drop (.cut (.covar ⟨h⟩)))
    | succ n =>
      change Consumer.VerifyIn ops _ true _ _ _ _ (ops .iszero (n+1)) _
      rw [nonzero bound]
      refine .inl (.drop (.perform ⟨⟩ ?_ ?_))
      · intro e stop; cases stop.down
      intro y t first
      cases first.down
      refine .muTilde (.cut (.covar ⟨n,⟨Nat.lt_succ_self _⟩,⟨?_,Nat.lt_of_succ_lt bound,h⟩⟩))
      change WordArith.prev (n+1) = n
      unfold WordArith.prev
      rw [wrap256_of_lt bound]
  · rintro a s ⟨eq⟩
    subst a
    cases s
    refine .muTilde (.perform ⟨⟩ ?_ ?_)
    · intro e stop; cases stop.down
    intro z t second
    cases second.down
    exact .covar ⟨rfl⟩

private theorem sound {Γ : Ctx Unit} {src : Command L Γ [W]} {input : Input Γ}
    (p : StateProgram.{0,0,0,0,0,0} rt ops input src) {stream : List Opcode}
    (asm : assemble p.fragment = some stream) (cd : CallData) (st : Storage) {x : Nat}
    (proof : Command.Verify ops rt.spec true (Δ := [W])
      (fun out => PLift (out = .inr (.inl x,()))) src (input.read cd) ()) :
    ∃ g, Machine.EndsIn cd stream (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 x) st []) := by
  obtain ⟨out,path,post⟩ := proof.total rt.ev
  cases post.down
  obtain ⟨g,dst,_,ends,_,same⟩ :=
    p.sound asm cd (w := World.entry st) proof path True.intro
  rw [same.1, same.2,ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  exact ⟨g,ends⟩

theorem executes (cd : CallData) (st : Storage) :
    ∃ g, Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st []) :=
  sound compiled (Option.some_get _).symm cd st (verify cd)

private def loopProgram := (lower (Input.words () 3) control).toOption.get (by decide +kernel)

def loopCode := (assemble loopProgram.fragment).get (by decide +kernel)

/-- The loop invokes the shared entry once per iteration. Its handler
invokes that same entry one more time after consuming the capture. -/
theorem executesControl (cd : CallData) (st : Storage) :
    ∃ g, Machine.EndsIn cd loopCode (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (controlAnswer cd)) st []) :=
  sound loopProgram (Option.some_get _).symm cd st (controlVerify cd)

set_option backward.match.sparseCases false in
/-- Record each call's physical suffix length and a marker for each
dynamic return. There must be two unequal depths and just one return. -/
private def callShape {h t K} : Fragment h t K → List (Option Nat)
  | .callJump _ _ n _ => [some n]
  | .jumpDyn => [none]
  | .shift n f => (callShape f).map (Option.map (· + n))
  | .seq a _ b | .block a _ b => callShape a ++ callShape b
  | _ => []

set_option backward.match.sparseCases false in
private def measured (stream : List Opcode) (args : List Nat) := do
  let some (g,.returned bytes _ [] _ _) := Machine.run (CallData.ofWords 0 0 args)
    stream 160 ⟨0,[],World.entry (fun _ => 0)⟩ | none
  let bodies := (stream.zip stream.tail).countP fun (pair : Opcode × Opcode) => match pair with
    | (.push _ 1, .plain .add) => true
    | _ => false
  return (codeSize stream, bodies, g, bytes)

/-- Each assembled stream contains one PUSH1 1, ADD increment body.
The control-flow sample takes the back edge twice. -/
theorem metrics :
    callShape compiled.fragment = [some 1,some 0,none] ∧
    compiled.fragment.maxStack = 4 ∧ measured code [7,12] = some (40,1,115,beBytes 32 21) ∧
    callShape loopProgram.fragment = [some 2,some 0,none] ∧
    loopProgram.fragment.maxStack = 5 ∧ measured loopCode [2,7,12] = some (69,1,296,beBytes 32 22) :=
  by decide +kernel

end Sonatina.Checks.Calls.Depth
