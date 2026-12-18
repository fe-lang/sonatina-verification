import Backend.Reg.Lower
import Backend.Reg.Pure
import Backend.Reg.Exec
import Backend.Evm.Driver
import Backend.Evm.Lower.Pure
import Backend.Evm.Dialects.WordArith
import Sonatina.Analysis.Discover
import Sonatina.Frontend

/-! # One certified source frontier, two cost models

A full-width literal occurs twice in an addition. Sharing it costs a
binding. Inlining it places the same immediate in the program twice. -/

set_option autoImplicit false
namespace Sonatina.Checks.CrossTarget
open Sequent

abbrev W : Ty Unit := .base ()
abbrev L := WordArith.sig ()
abbrev Term := Command L [W] [W]
abbrev values (_ : Unit) := Nat
abbrev ops : PureOp L values := WordArith.nat (w := ()) (V := values) rfl
def constant : Nat := 2^248 + 7

/-- The binding occurs twice and the input once. Both targets receive the
same inferred supports, with no placement decisions in the source. -/
def scopedSource : Frontend.TCmd L [W] [W] :=
  Frontend.letBind (Frontend.const (.literal constant))
    (Frontend.returnVal (Frontend.prim .add (Frontend.pair
      (Frontend.prim .add (Frontend.pair (Frontend.var .here) (Frontend.var .here)))
      (Frontend.var (.there .here)))))

def source : Term := scopedSource.term

def answer (x : Nat) := wrap256 (wrap256 (wrap256 constant + wrap256 constant) + x)
abbrev reply (x : Nat) : Relational.Out Unit Unit (ExitVal values [W]) :=
  .inr (.inl (answer x),())
abbrev post (x : Nat) (y : Relational.Out Unit Unit (ExitVal values [W])) := PLift (y = reply x)

abbrev provider : Prelude.Container.Machine (Eff L.Base L.Eff values) Unit Unit := fun _ => .inl ()
abbrev model := LawfulElgotModel.rel provider ops
abbrev tests := Contextual.Tests.ofExactModel (Δ := [W]) (Γ := [W]) model
def sites : List (Discover.Site tests) :=
  [Discover.scanExact model (Discover.Rule.inlineCut model (fun n => n == 1))]

def moves := Discover.joint tests source sites

theorem discovered : moves.length = 1 := by decide +kernel

def verify (ρ : Env values [W]) :
    Command.Verify ops (Prelude.Container.DepPoly.trivial.{_,_,0,0} ((Eff L.Base L.Eff values).runtime Unit Unit))
      true (post ρ.1) source ρ () :=
  .cut (.muTilde (.cut (.covar ⟨rfl⟩)))

theorem clean (x : Nat) (e : Unit) (h : post x (.inl e)) : False := nomatch h.down

namespace Stack
open Typed.Lower

def input := Input.words () 1

def backend := Typed.Driver.compiler.{0,0,0,0,0,0} (L := L) (A := W) (silent L) ops input (beBytes 32)
  (fun d => compileRelExcept (compileWord ()) (fun _ _ => none) ⟨0,by decide⟩ input d)

def base := (backend.target.prepare source).toOption.get (by decide +kernel)
def pool := Discover.prepare backend.target tests base.val (base.property.symm ▸ moves)
def size (a : Driver.Artifact backend.target) := a.metrics.bytes

/-- Every eligible pool shares the source result, even if the cost changes. -/
theorem executes (xs : List (backend.Eligible base.val)) (cost : Driver.Artifact backend.target → Nat)
    (cd : CallData) (st : Storage) :
    let a := (Candidate.choose cost xs).winner.term
    ∃ g, Backend.Within a.metrics.gas g ∧
      Machine.EndsIn cd a.code (fun _ => False) ⟨0,[],World.entry st⟩ g
        (.returned (beBytes 32 (answer (input.read cd).1)) st []) := by
  have h : Command.Verify ops (silent L).spec true (post (input.read cd).1)
      base.val.source (input.read cd) () := base.property.symm ▸ verify (input.read cd)
  let a := (Candidate.choose cost xs).winner.term
  have ok : Command.Verify ops (silent L).spec false (fun _ => PUnit.{1})
      a.source (input.read cd) () :=
    Command.Verify.trivial (E := Unit) ops a.source (input.read cd) ()
  let result := backend.runSelected xs cost cd (w := World.entry st) True.intro h
    (fun e h => False.elim (clean _ e h)) ok
  have ends := result.execution
  rw [result.receipt.down] at ends
  obtain ⟨g,dst,le,path,_,storage,logs⟩ := ends
  change Machine.EndsIn _ _ _ _ _ (.returned _ dst.storage dst.logs dst.transient dst.snapshot) at path
  rw [storage,logs,path.noTransient (fun _ h => h) (fun _ h => h), path.noSnapshot (fun _ h => h)] at path
  exact ⟨g,le,path⟩

def prices := (base.val :: pool.map Candidate.term).map fun a =>
  (a.metrics.bytes, a.metrics.peak, a.metrics.gas)

def charges := (base.val :: pool.map Candidate.term).map fun a =>
  (Machine.run (CallData.ofWords 0 0 [1]) a.code 64 ⟨0,[],World.entry (fun _ => 0)⟩).map Prod.fst

theorem metrics :
    charges = [some 40, some 31] ∧
    prices = [(49,3,some 40), (78,3,some 31)] ∧
    (Candidate.choose size pool).winner.term.metrics.bytes = 49 := by decide +kernel

end Stack

namespace File

abbrev rt := Reg.silent L values
def input : Reg.Input Reg.numbers [W] := .one Reg.numbers (fun s => (s 0).num)

def backend := Reg.compiler.{0,0,0,0,0,0,0} (rt := rt) (lib := Reg.empty) (ops := ops) (A := W)
  Reg.numbers (Reg.compileWord ()) (fun _ => none) input

def base := (backend.target.prepare source).toOption.get (by decide +kernel)
def pool := Discover.prepare backend.target tests base.val (base.property.symm ▸ moves)
def size (a : Driver.Artifact backend.target) := a.metrics.size

theorem executes (xs : List (backend.Eligible base.val)) (cost : Driver.Artifact backend.target → Nat)
    (cd : Reg.Regs) (st : Reg.World) :
    let a := (Candidate.choose cost xs).winner.term
    ∃ g, Reg.EndsIn cd a.code (fun _ => False) st g
      (.returned (.nat (answer (input.read cd).1)) st) := by
  have h : Command.Verify ops rt.spec true (post (input.read cd).1)
      base.val.source (input.read cd) () := base.property.symm ▸ verify (input.read cd)
  let a := (Candidate.choose cost xs).winner.term
  have ok : Command.Verify ops rt.spec false (fun _ => PUnit.{1})
      a.source (input.read cd) () := Command.Verify.trivial (E := Unit) ops a.source (input.read cd) ()
  let result := backend.runSelected xs cost cd (w := st) True.intro h
    (fun e h => False.elim (clean _ e h)) ok
  have ends := result.execution
  rw [result.receipt.down] at ends
  obtain ⟨g,dst,_,path,_,eq⟩ := ends
  change dst = st at eq
  cases eq
  exact ⟨g,path⟩

def prices := (base.val :: pool.map Candidate.term).map fun a =>
  (a.metrics.size, a.metrics.regs,
    (Reg.exec (Reg.argument (.nat 1)) a.code (fun _ => False) (fun _ => 0) 20).map Sigma.fst)

theorem metrics :
    prices = [(12,3,some 3), (11,2,some 2)] ∧
    (Candidate.choose size pool).winner.term.metrics.size = 11 := by decide +kernel

end File

/-- Both cost models select from the same rewrite. The register input is
the numeric value of the calldata word, and each target keeps its store. -/
theorem sameAnswer (cd : CallData) (st : Storage) :
    let x := (Stack.input.read cd).1
    let e := (Candidate.choose Stack.size Stack.pool).winner.term
    let r := (Candidate.choose File.size File.pool).winner.term
    (∃ g, Backend.Within e.metrics.gas g ∧
      Machine.EndsIn cd e.code (fun _ => False) ⟨0,[],World.entry st⟩ g
        (.returned (beBytes 32 (answer x)) st [])) ∧
    (∃ g, Reg.EndsIn (Reg.argument (.nat x)) r.code (fun _ => False) st g
      (.returned (.nat (answer x)) st)) :=
  ⟨Stack.executes Stack.pool Stack.size cd st,
    File.executes File.pool File.size (Reg.argument (.nat (Stack.input.read cd).1)) st⟩

end Sonatina.Checks.CrossTarget
