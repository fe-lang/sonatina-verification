import Backend.Reg.Dialects
import Backend.Reg.Simulation
import Sonatina.Backend.Program

/-! # Two calls to one store routine

The first result supplies the second key. The caller also returns its
original argument, which must survive both invocations. -/

set_option autoImplicit false
namespace Sonatina.Reg.Checks.Writer
open Prelude Sequent Cells

private abbrev machine : Container.Machine (Eff (KV Scalar).Base (KV Scalar).Eff Value) Mem Unit :=
  KVStorage.machine id id

abbrev rt := runtime (L := KV Scalar)
  (KVStorage.framed (V := Value) (k := .nat) (v := .nat) id id) (fun _ _ => False)

def effects {lib : Library} : EffectCompiler tags rt lib :=
  compileKV (P := Scalar) rt.ev (fun _ _ => False) id
    (fun x => by change machine x = Sum.map id id (machine x); cases machine x <;> rfl)
    (fun _ h => h)

abbrev sig (_ : Unit) : Ty Kind × Ty Kind := (N,N)

/-- The caller supplies a separated cell for the first write. Its retained
frame provides the footprint for the second invocation. -/
def table : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := KV Scalar) sig Scalar.ops rt.spec where
  body _ := .full <| .perform .store (.pair .var (.both .nil) (.prim .succ .var)) (.both .nil)
    (.drop (.cut (.prim .succ .var) (.left .nil) .covar))
  pre _ x := KVStorage.Owned (X := Nat) x
  post _ x s _ := KVStorage.Returns (Nat.succ x) (s.set x (Nat.succ x))
  verify _ _ _ own := .perform own (fun _ stop => stop.down.elim)
    (fun _ _ reply => .drop (.cut (.covar ⟨rfl,own.update reply.2.1 reply.2.2⟩)))

def provider := table.acyclic rt.machine (fun _ => trivial)

abbrev service := rt.ofCalls table provider
abbrev L := CallOp.sig sig
abbrev Pair := N.tensor N
def ops : PureOp L Value := fun op => nomatch op

private def frame : Backend.Framing service (fun _ => Unit) :=
  Backend.Framing.ofCalls rt table provider
    (framing (KVStorage.localMachine (V := Value)
      (k := .nat) (v := .nat) id id) (fun _ _ h => h.elim)) (fun _ => .inl ())

def caller : Command L [N] [Pair] :=
  .perform (.call ()) .var (.both .nil) (.muTilde
    (.perform (.call ()) .var (.left (.right .nil)) (.muTilde
      (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) .covar))))

def input : Input tags [N] := .one tags fun r => (r 0).num

def update (x : Nat) (s : Mem) := (s.set x (x+1)).set (x+1) (x+2)

private def verify (x : Nat) (s : Mem) (first : s x ≠ none) (second : s (x+1) ≠ none) :
    Command.Verify ops service.spec true (Δ := [Pair])
      (KVStorage.Returns (.inl (x+2,x)) (update x s))
      caller (x,⟨⟩) s := by
  refine .perform (KVStorage.ownsOfNe first) (fun _ h => h.elim) ?_
  intro y t reply
  have firstOut : y = x+1 ∧ ∀ j, t j = s.set x (x+1) j := reply.down
  rcases firstOut with ⟨rfl,same⟩
  have own : t (x+1) ≠ none := by
    rw [same, PMap.set_other s (Nat.succ_ne_self x)]
    exact second
  refine .muTilde (.perform (KVStorage.ownsOfNe own) (fun _ h => h.elim) ?_)
  intro z u reply
  have secondOut : z = x+2 ∧ ∀ j, u j = t.set (x+1) (x+2) j := reply.down
  exact .muTilde (.cut (.covar ⟨congrArg (fun n => Sum.inl (n,x)) secondOut.1,
    fun j => (secondOut.2 j).trans (KVStorage.setCongr same _ _ _)⟩))

abbrev Compiled := Backend.Program.{0,0,0,0,0,0,0} regMachine service ops
  input.read (encodeExit tags [Pair]) caller

theorem framed (p : Compiled) (x : Nat) {sent held whole : Mem}
    (σ : PRSA.Sep sent held whole) (w : World) (ref : Refines whole w)
    (first : sent x ≠ none) (second : sent (x+1) ≠ none) :
    ∃ g t u, EndsIn (argument (.nat x)) p.code (Allows sent) w g
      (.ret 0 (.pair (.nat (x+2)) (.nat x)) t) ∧
      t x = x+1 ∧ t (x+1) = x+2 ∧
      Refines u t ∧ Nonempty (PRSA.Sep (update x sent) held u) ∧
      ∀ i, sent i = none → t i = w i := by
  have h := verify x sent first second
  obtain ⟨out,path,receipt⟩ := h.total service.ev
  rcases out with stop | ⟨y,after⟩
  · exact PEmpty.elim receipt
  have ok : y = Sum.inl (x+2,x) ∧ ∀ j, after j = update x sent j := receipt.down
  rcases ok with ⟨rfl,same⟩
  obtain ⟨g,t,u,_,run,fresh,whole',kept,_,join⟩ :=
    p.framed frame (argument (.nat x)) σ w ref h path
  refine ⟨g,t,u,run,fresh x _ ?_,fresh (x+1) _ ?_,whole',by obtain ⟨sp⟩ := join; exact ⟨KVStorage.rejoin same sp⟩,
    fun i free => kept i (fun allowed => allowed free)⟩
  · rw [same,update,PMap.set_other _ (Nat.ne_of_lt (Nat.lt_succ_self _)),PMap.set_same]
  · rw [same,update,PMap.set_same]

end Sonatina.Reg.Checks.Writer
