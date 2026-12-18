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

private def lower (n : Nat) : Option (Routine rt (.call ()) n) :=
  (Calls.compile (silent K) table run (compileWord ()) (fun _ _ => none) byte () n).toOption.map
    (retag (L := K) (P := L.Pure) (rt := silent K) (T := table) (run := run) (f := ()) (n := n))

private def shared := (lower 0).get (by decide +kernel)
private def deeper := (lower 1).get (by decide +kernel)

private theorem compatible : Fits shared deeper :=
  ⟨fun _ _ => rfl, by decide +kernel⟩

private def sum : Producer L W [W,W] :=
  .prim .add (.pair .var (.left (.right .nil)) .var)

def caller : Command L [W,W] [W] :=
  .perform (.call ()) .var (.left (.right .nil)) (.muTilde
    (.perform (.call ()) sum (.left (.left .nil)) .covar))

private def lowerCaller :
    Checked (StateProgram.{0,0,0,0,0,0} rt ops (Input.words () 2) caller) := do
  let rc : All ReturnCode [Ty.base ()] := (.word,⟨⟩)
  let final ← (consumer [.perform,.muTilde,.perform] compiler
    (rt := rt) (fun _ _ => none) byte (.terminal (Δ := [Ty.base ()]) rc) .covar false
    (fun x => .done (.ok (tail (rt := rt) rc x)))).run
  let second ← perform compiler byte () (.zero shared) sum (.left (.left .nil)) final.val
    (.left .nil) [.muTilde,.perform]
  let first ← perform compiler byte () compatible .var (.left (.right .nil)) (bind second.val)
    (.both .nil)
  return link (attach shared first.val) (by
    intro code addr offer
    exact first.property _ _ offer (second.property _ (addr,⟨⟩) offer (final.property code)))
    (Input.words () 2)

private def compiled := lowerCaller.toOption.get (by decide +kernel)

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

theorem executes (cd : CallData) (st : Storage) :
    ∃ g, Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st []) := by
  obtain ⟨out,path,post⟩ := (verify cd).total rt.ev
  cases post.down
  have asm : assemble compiled.fragment = some code := (Option.some_get _).symm
  obtain ⟨g,dst,_,ends,_,same⟩ :=
    compiled.sound asm cd (w := World.entry st) (verify cd) path True.intro
  rw [same.1, same.2,ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  exact ⟨g,ends⟩

set_option backward.match.sparseCases false in
private def measured :=
  match Machine.run (CallData.ofWords 0 0 [7,12]) code 80 ⟨0,[],World.entry (fun _ => 0)⟩ with
  | some (g,.returned bytes _ [] _ _) => some (g, bytes)
  | _ => none

/-- The two PUSH1/JUMP pairs name the same entry at byte 32. The two
return labels are 14 and 25, before and after the addition respectively. -/
theorem metrics :
    encode code =
      [97,0,32,53,97,0,0,53,96,14,144,96,32,86,91,96,25,144,145,144,145,1,
       96,32,86,91,95,82,96,32,95,243,91,96,1,1,144,86] ∧
    compiled.fragment.maxStack = 4 ∧ measured = some (109,beBytes 32 21) :=
  by decide +kernel

end Sonatina.Checks.Calls.Depth
