import EvmBridge.Target
import Backend.Evm.Lower.Calls
import Backend.Evm.Lower.Pure
import Backend.Evm.Dialects.WordArith

/-! # Shared internal calls in a Cancun frame

A fresh machine enters the emitted caller at its first instruction. The same
callee receives two dynamically distinct return addresses. Neither address is
an assumption of the oracle theorem. -/

namespace EvmBridge.Checks.Calls
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower Sonatina.Typed.Lower.Calls
open Ethereum Ethereum.EVM

private abbrev L := WordArith.sig ()
private abbrev ops : PureOp L V := WordArith.nat (w := ()) (V := V) rfl
private abbrev sig := types Unit ()
private structure Table where
  calls : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := L) sig ops (silent L).spec
  run : calls.Provider (silent L).machine

private abbrev Linked (T : Table) :=
  StateProgram.{0,0,0,0,0,0} (runtime (silent L) T.calls T.run) (pureOps sig) (Input.words () 1) (twice () ())

private abbrev Verified (T : Table) (cd : CallData) (answer : Nat) :=
  Command.Verify (pureOps sig) (runtime (silent L) T.calls T.run).spec true (Δ := [.base ()])
    (fun out => PLift (out = .inr (.inl answer,()))) (twice () ()) ((Input.words () 1).read cd) ()

variable {cd : CallData} {st : Sonatina.Storage} {code : List Opcode}
  (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)

/-- A total caller derivation and a successful link suffice. The return jumps
are ordinary EVM instructions, even in a frame without write permission. -/
theorem linkedCalls {T : Table} {answer : Nat} (p : Linked T)
    (asm : assemble p.fragment = some code) (proof : Verified T cd answer)
    (load : OracleEntry.Loaded ⟨σ,σ₀,gas,A,I⟩ cd code) (present : cd.present = true) (store : StorageRel I.codeOwner st σ) :
    ∃ g, Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 answer) st []) ∧
      ((gas.toNat < g ∧ Ξ σ σ₀ gas A I = .error .OutOfGass) ∨
       FullMatches I.codeOwner σ A.logSeries gas g (.returned (beBytes 32 answer) st [])
         (Ξ σ σ₀ gas A I)) := by
  obtain ⟨size,bytes,env⟩ := load
  dsimp only at *
  obtain ⟨out,path,post⟩ := proof.total (runtime (silent L) T.calls T.run).ev
  cases post.down
  let program := p.toProgram asm
  obtain ⟨g,dst,_,ends,_,same⟩ := program.sound cd (w := World.entry st) proof path True.intro
  change Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
    (.returned (beBytes 32 answer) dst.storage dst.logs dst.transient dst.snapshot) at ends
  have temp : dst.transient = fun _ => 0 := funext fun k => ends.transientFrame (fun _ h => h) k (fun h => h)
  rw [same.1, same.2, temp, ends.noSnapshot (fun _ h => h)] at ends
  have perm : LegacyPerm (fun _ => False) I := ⟨fun _ h => h.elim, fun h => h.elim, fun _ h => h, fun _ h => h, fun h => h⟩
  exact ⟨g,ends,program.toOracle cancunBridge (cd := cd) (P := fun _ => False)
    (w := World.entry st) (i := I) (state := ⟨σ,σ₀,gas,A⟩)
    ⟨rfl,size,bytes,env,present,store,perm⟩ ends⟩

private def inc (x : Nat) := wrap256 (1 + x)

private def increment : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := L) sig ops (silent L).spec where
  body _ := .full <| .cut (.prim .add (.pair (.prim .one .unit) (.right .nil) .var))
    (.left .nil) .covar
  pre _ _ _ := PUnit
  post _ x s _ out := PLift (out = .inr (inc x,s))
  verify _ _ _ _ := .cut (.covar ⟨rfl⟩)

private def table : Table := ⟨increment,increment.acyclic _ (fun _ => trivial)⟩

def result (cd : CallData) := inc (inc (wrap256 (cd.word 0)))

private def verified (cd : CallData) : Verified table cd (result cd) := by
  refine .perform ⟨⟩ ?_ ?_
  · intro _ stop; cases stop.down
  intro _ _ first
  cases first.down
  refine .muTilde (.perform ⟨⟩ ?_ ?_)
  · intro _ stop; cases stop.down
  intro _ _ second
  cases second.down
  exact .covar ⟨rfl⟩

private abbrev one : Fin 32 := ⟨0,by decide⟩

/-- Both call sites jump to byte 24. Their return labels are bytes 10 and 17. -/
def callerCode : List Opcode :=
  [.push ⟨1,by decide⟩ 0, .calldataload,
   .push one 10, .swap ⟨0,by decide⟩, .push one 24, .jump, .jumpdest,
   .push one 17, .swap ⟨0,by decide⟩, .push one 24, .jump, .jumpdest,
   .push0, .mstore, .push one 32, .push0, .ret,
   .jumpdest, .push one 1, .add, .swap ⟨0,by decide⟩, .jump]

private def emitted : Option (Linked table) :=
  (program (silent L) table.calls table.run (compileWord ()) (fun _ _ => none) one ()).toOption

private theorem built : ∃ p : Linked table, assemble p.fragment = some callerCode := by
  have compile : emitted.bind (fun p => assemble p.fragment) = some callerCode := by decide +kernel
  cases h : emitted with
  | none => rw [h] at compile; contradiction
  | some p => rw [h] at compile; exact ⟨p,compile⟩

private theorem hop {m n : Machine} (h : m.step cd callerCode = some (.next n)) :
    Machine.Reaches cd callerCode m (m.gasBound callerCode) n :=
  .step (g := 0) h (.refl _)

/-- Price the call and return edges by opcode index. The addresses on the
stack are byte offsets. The callee's control path is independent of its input. -/
private theorem invocation (x : Nat) (w : World) (start ret dest : Nat)
    (site : (start = 2 ∧ ret = 10 ∧ dest = 6) ∨ (start = 7 ∧ ret = 17 ∧ dest = 11)) :
    Machine.Reaches cd callerCode ⟨start,[x],w⟩ 36 ⟨dest+1,[inc x],w⟩ := by
  have call : Machine.Reaches cd callerCode ⟨start,[x],w⟩ 17 ⟨17,[x,ret],w⟩ := by
    rcases site with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (((hop (cd := cd) (m := ⟨2,[x],w⟩) rfl).trans (hop rfl)).trans (hop rfl)).trans (hop rfl)
    · exact (((hop (cd := cd) (m := ⟨7,[x],w⟩) rfl).trans (hop rfl)).trans (hop rfl)).trans (hop rfl)
  have body : Machine.Reaches cd callerCode ⟨17,[x,ret],w⟩ 10 ⟨21,[ret,inc x],w⟩ :=
    (((hop (m := ⟨17,[x,ret],w⟩) rfl).trans (hop rfl)).trans (hop rfl)).trans (hop rfl)
  have jump : Machine.Reaches cd callerCode ⟨21,[ret,inc x],w⟩ 9 ⟨dest+1,[inc x],w⟩ := by
    rcases site with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (hop (cd := cd) (m := ⟨21,[10,inc x],w⟩) rfl).trans (hop rfl)
    · exact (hop (cd := cd) (m := ⟨21,[17,inc x],w⟩) rfl).trans (hop rfl)
  exact (call.trans body).trans jump

private theorem price (cd : CallData) (st : Sonatina.Storage) :
    ∃ out, Machine.Ends cd callerCode ⟨0, [], World.entry st⟩ 91 out := by
  let w := World.entry st
  let x := wrap256 (cd.word 0)
  have start : Machine.Reaches cd callerCode ⟨0, [], w⟩ 6 ⟨2,[x],w⟩ :=
    (hop (cd := cd) (m := ⟨0,[],w⟩) rfl).trans (hop rfl)
  have a := invocation (cd := cd) x w 2 10 6 (.inl ⟨rfl,rfl,rfl⟩)
  have b := invocation (cd := cd) (inc x) w 7 17 11 (.inr ⟨rfl,rfl,rfl⟩)
  have tail : (Machine.run cd callerCode 5 ⟨12,[result cd],w⟩).map Prod.fst = some 13 := by
    with_unfolding_all rfl
  obtain ⟨⟨_, o⟩, run, eq⟩ := Option.map_eq_some_iff.mp tail
  change _ = (13 : Nat) at eq
  cases eq
  exact ⟨o,((start.trans a).trans b).ends (Machine.run_sound _ _ _ _ run)⟩

private theorem small : (encode callerCode).length < wordMod := by decide +kernel

/-- For every calldata and storage satisfying the Cancun entry relations,
the shared increment routine returns the first word plus two modulo 2^256. -/
theorem compiledInc (bytes : I.code = codeBytes callerCode) (env : EnvRel cd I) (present : cd.present = true)
    (store : StorageRel I.codeOwner st σ) (enough : 91 ≤ gas.toNat) :
    FullMatches I.codeOwner σ A.logSeries gas 91
      (.returned (beBytes 32 (result cd)) st []) (Ξ σ σ₀ gas A I) := by
  obtain ⟨p, asm⟩ := built
  obtain ⟨g, path, sim⟩ :=
    linkedCalls σ σ₀ gas A I p asm (verified cd) ⟨small,bytes,env⟩ present store
  obtain ⟨_, run⟩ := price cd st
  have cost : g = 91 := (path.toEnds.det run).1
  subst g
  exact sim.resolve_left (fun h => Nat.not_lt_of_ge enough h.1)

end EvmBridge.Checks.Calls
