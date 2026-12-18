import Backend.Evm.Lower
import Backend.Evm.Dialects

/-! Account update and static lookup through the sequent compiler.
The update indexes a balance by the hash of the caller word. On a zero-value
call it credits the first calldata word, logs the amount and returns it.
The static entry point only reads the slot named by the caller. -/

namespace EvmBridge.Checks.Account
open Sonatina Sonatina.Typed Sonatina.Typed.Lower Sonatina.Sequent

private abbrev W : Ty Bool := .base true
private inductive Scratch : Ty Bool → Ty Bool → Type where
  | hash : Scratch W W
  | emit : Scratch (.tensor W W) W

private abbrev StateOps (A B : Ty Bool) :=
  Abort A B ⊕ KVStorage true true A B ⊕ Scratch A B

private abbrev L := Sig.sum (CallEnv.sig true).Pure (CallEnv true) (WordArith true) StateOps

private def ops : PureOp L V :=
  PureOp.sum (fun e => nomatch e) (WordArith.nat (V := V) (w := true) rfl)

private def compiler : PureCompiler (L := L) ops :=
  PureCompiler.sum (E₁ := (CallEnv.sig true).Eff) (E₂ := (WordArith.sig true).Eff)
    (fun e => nomatch e) (compileWord true)

private abbrev R := CallData × Storage × List Log
private def hash (cd : CallData) (x : Nat) := wrap256 (cd.hash (beBytes 32 x))
private def record (v k : Nat) : Log := ⟨[k],beBytes 32 v⟩

private def act : {A B : Ty Bool} → StateOps A B → Val V A → R → Unit ⊕ (Val V B × R)
  | _, _, .inl .revert, _, _ => .inl ()
  | _, _, .inr (.inl .load), k, s => .inr (wrap256 (s.2.1 (wrap256 k)),s)
  | _, _, .inr (.inl .store), (k,v), s => .inr (⟨⟩,s.1,Machine.store s.2.1 k v,s.2.2)
  | _, _, .inr (.inr .hash), x, s => .inr (hash s.1 x,s)
  | _, _, .inr (.inr .emit), (v,k), s => .inr (wrap256 v,s.1,s.2.1,s.2.2 ++ [record v k])

def access (write : Bool) : Access → Prop
  | .sload _ => True
  | .tload _ | .tstore _ | .selfbalance | .external _ | .query => False
  | .sstore _ | .log => write = true

private def rt (write : Bool) : Runtime L R Unit where
  machine := Sig.sumMachine (CallEnv.machine (w := true) (V := V) (fun s => callFields s.1))
    (fun q => act q.1.op q.1.arg q.2)
  spec := Prelude.Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines s cd w := s = (cd,w.storage,w.logs) ∧ w.present cd = true
  Change _ _ _ _ := True
  Reverts _ data := data = []
  Allowed _ := access write
  allowedMono _ _ h := h
  refl := trivial
  trans _ _ := trivial

private def byte : Fin 32 := ⟨0,by decide⟩
private def topic : Fin 5 := ⟨1,by decide⟩

private def put (w : World) (x : Nat) : World :=
  {w.expand 0 32 with memory := memWriteWord w.memory 0 x}

private def hashCode (h : Nat) : Closed (h+1) (h+1) :=
  .before .push0 (.before .mstore (.before (.push byte 32) (.before .push0 .keccak256)))

private theorem hashRun {cd : CallData} {P : Access → Prop} {h : Nat}
    (w : World) (x : Nat) (s : List Nat) (hs : s.length = h) :
    RunsWith (hashCode h) cd P (x :: s) w (hash cd x :: s) ((put w x).expand 0 32) (some 52) := by
  let u := put w x
  have bytes : memReadBytes u.memory 0 32 = beBytes 32 x := memReadBytes_writeWord w.memory 0 x
  unfold hash
  rw [← bytes]
  intro _ _ _ p
  exact RunsWith.then (Runs.withWorld (Runs.push0 (s := x::s) (congrArg Nat.succ hs)) w)
    (RunsWith.then (RunsWith.mstore hs w)
      (RunsWith.then (Runs.withWorld (Runs.push byte 32 hs) u)
        (RunsWith.then (Runs.withWorld (Runs.push0 (s := 32::s) (congrArg Nat.succ hs)) u)
          (RunsWith.keccak256 hs u)))) p

private def emitCode (h : Nat) : Closed (h+2) (h+1) :=
  .before .push0 (.before .mstore (.before (.push byte 32) (.before .push0
    (.before (.log topic) (.before .push0 .mload)))))

private def logged (w : World) (v k : Nat) : World :=
  { ((put w v).expand 0 32).expand 0 32 with logs := w.logs ++ [record v k] }

private theorem emitRun {cd : CallData} {h : Nat}
    (w : World) (v k : Nat) (s : List Nat) (hs : s.length = h) :
    RunsWith (emitCode h) cd (access true) (v :: k :: s) w (wrap256 v :: s)
      (logged w v k) (some 1030) := by
  let u := put w v
  let b := {u.expand 0 32 with logs := u.logs ++ [Log.mk [k] (memReadBytes u.memory 0 32)]}
  have bytes : memReadBytes u.memory 0 32 = beBytes 32 v := memReadBytes_writeWord w.memory 0 v
  have val : memReadWord b.memory 0 = wrap256 v := memReadWord_writeWord w.memory 0 v
  have log : logged w v k = b.expand 0 32 := by
    unfold b
    rw [bytes]
    rfl
  have ht : (k :: s).length = h+1 := congrArg Nat.succ hs
  rw [← val, log]
  intro _ _ _ p
  exact RunsWith.then (Runs.withWorld (Runs.push0 (s := v::k::s) (congrArg Nat.succ ht)) w)
    (RunsWith.then (RunsWith.mstore ht w)
      (RunsWith.then (Runs.withWorld (Runs.push byte 32 ht) u)
        (RunsWith.then (Runs.withWorld (Runs.push0 (s := 32::k::s) (congrArg Nat.succ ht)) u)
          (RunsWith.then (RunsWith.log (allowed := access true) topic (topics := [k]) rfl hs u rfl)
            (RunsWith.then (Runs.withWorld (Runs.push0 hs) b) (RunsWith.mload hs b)))))) p

private abbrev stateRuntime (write : Bool) :=
  (rt write).restrict (P₁ := WordArith true) (E₁ := StateOps) Sum.inr

private def stateCompiler (write : Bool) : EffectCompiler (stateRuntime write)
  | _, _, .inl .revert, _ => some ⟨.emptyRevert (fun _ _ h => h)⟩
  | _, _, .inr (.inl .load), _ => some ⟨.returning .sload (some 2100) (by
      intro cd k s y t w _ step ref
      obtain ⟨ref,present⟩ := ref
      cases ref
      change Sum.inr (wrap256 (w.storage (wrap256 k)),(cd,w.storage,w.logs)) =
        (Sum.inr (y,t) : Unit ⊕ Nat × R) at step
      cases step
      exact ⟨w,⟨rfl,present⟩,trivial,fun _ hs => RunsWith.sload hs w trivial⟩)
      (fun _ _ _ _ step => nomatch step)⟩
  | _, _, .inr (.inl .store), _ => match write with
    | false => none
    | true => some ⟨.returning .sstore (some 22100) (by
        rintro cd ⟨k,v⟩ s y t w _ step ref
        obtain ⟨ref,present⟩ := ref
        cases ref
        change Sum.inr (⟨⟩,(cd,Machine.store w.storage k v,w.logs)) =
          (Sum.inr (y,t) : Unit ⊕ PUnit × R) at step
        cases step
        exact ⟨{w with storage := Machine.store w.storage k v},⟨rfl,present⟩,trivial,
          fun _ hs => RunsWith.sstorePresent (allowed := access true) hs w present rfl⟩)
        (fun _ _ _ _ step => nomatch step)⟩
  | _, _, .inr (.inr .hash), h => some ⟨.returning (hashCode h) (some 52) (by
      intro cd x s y t w _ step ref
      obtain ⟨ref,present⟩ := ref
      cases ref
      change Sum.inr (hash cd x,(cd,w.storage,w.logs)) =
        (Sum.inr (y,t) : Unit ⊕ Nat × R) at step
      cases step
      exact ⟨(put w x).expand 0 32,⟨rfl,present⟩,trivial,hashRun w x⟩)
      (fun _ _ _ _ step => nomatch step)⟩
  | _, _, .inr (.inr .emit), h => match write with
    | false => none
    | true => some ⟨.returning (emitCode h) (some 1030) (by
        rintro cd ⟨v,k⟩ s y t w _ step ref
        obtain ⟨ref,present⟩ := ref
        cases ref
        change Sum.inr (wrap256 v,(cd,w.storage,w.logs ++ [record v k])) =
          (Sum.inr (y,t) : Unit ⊕ Nat × R) at step
        cases step
        exact ⟨logged w v k,⟨rfl,present⟩,trivial,emitRun w v k⟩)
        (fun _ _ _ _ step => nomatch step)⟩

private def effects (write : Bool) : EffectCompiler (rt write) :=
  EffectCompiler.sum _ (compileCallEnv _ (by
    intro req s cd w ref
    obtain ⟨ref,present⟩ := ref
    cases ref
    rfl) (by rintro ⟨_,_⟩ _ _ _ step; cases step)) (stateCompiler write)

private def lookup : Command L [W] [] :=
  .perform (.inl .caller) .unit .nil (.muTilde
    (.perform (.inr (.inr (.inl .load))) .var (.left .nil) (.covar .here)))

private def credit : Command L [W] [W,W,W] :=
  .cut (.prim (.inr .add) (.pair .var (.left (.right .nil)) .var))
    (.left (.left (.right .nil))) (.muTilde
      (.perform (.inr (.inr (.inl .store))) (.pair .var (.right (.left .nil)) .var)
        (.both (.both .nil)) (.drop
          (.perform (.inr (.inr (.inr .emit))) (.pair .var (.left (.right .nil)) .var)
            (.left (.left .nil)) (.covar .here)))))

private def deposit : Command L [W] [] :=
  .perform (.inl .caller) .unit .nil (.muTilde
    (.perform (.inr (.inr (.inr .hash))) .var (.left .nil) (.muTilde
      (.perform (.inr (.inr (.inl .load))) .var (.both .nil) (.muTilde
        (.perform (.inl .calldataload) (.const (.inr .zero)) (.right (.right .nil))
          (.muTilde credit)))))))

private def guarded : Consumer L (.sum .one .one) [W] [] :=
  .caseSum (.drop (.perform (.inr (.inl .revert)) .unit .nil .absurd)) .nil (.drop deposit)

private def update : Command L [W] [] :=
  .perform (.inl .callvalue) .unit .nil (.muTilde
    (.cut (.prim (.inr .iszero) .var) (.left .nil) guarded))

private def lower (write : Bool) (d : Command L [W] []) :=
  compileRel.{0,0,0,0,0,0} (rt := rt write) (ops := ops) compiler (effects write) byte .empty d

private def emitted (write : Bool) (d : Command L [W] []) :=
  (lower write d).map fun p => (p.gas, assemble p.fragment)

def updateCode : List Opcode :=
  [.callvalue, .iszero, .push byte 8, .jumpi, .push0, .push0, .revert,
   .jumpdest, .plain .caller, .push0, .mstore, .push byte 32, .push0, .keccak256,
   .dup ⟨0,by decide⟩, .sload, .push0, .calldataload, .swap ⟨0,by decide⟩, .swap ⟨0,by decide⟩, .add,
   .dup ⟨0,by decide⟩, .dup ⟨2,by decide⟩, .sstore, .swap ⟨0,by decide⟩, .swap ⟨0,by decide⟩,
   .push0, .mstore, .push byte 32, .push0, .log topic, .push0, .mload,
   .push0, .mstore, .push byte 32, .push0, .ret]

def readCode : List Opcode :=
  [.plain .caller, .sload, .push0, .mstore, .push byte 32, .push0, .ret]

private theorem compileUpdate : emitted true update = some (some 25345, some updateCode) :=
  by decide +kernel

private theorem compileRead : emitted false lookup = some (some 2115, some readCode) :=
  by decide +kernel

theorem update_size : (encode updateCode).length < wordMod := by decide +kernel
theorem read_size : (encode readCode).length < wordMod := by decide +kernel

def key (cd : CallData) : Nat := hash cd (wrap256 cd.caller)

def amount (cd : CallData) (st : Storage) : Nat :=
  wrap256 (wrap256 (cd.word 0) + wrap256 (st (wrap256 (key cd))))

def event (cd : CallData) (st : Storage) : Log :=
  record (amount cd st) (key cd)

def entry (st : Storage) : Machine := ⟨0, [], World.entry st⟩

private theorem checked {write : Bool} {d : Command L [W] []} {gas : Nat} {code : List Opcode}
    (built : emitted write d = some (some gas, some code)) :
    ∃ p : StateProgram.{0,0,0,0,0,0} (rt write) ops .empty d,
      p.gas = some gas ∧ assemble p.fragment = some code := by
  unfold emitted at built
  cases build : lower write d with
  | none => rw [build] at built; contradiction
  | some p =>
    rw [build, Option.map_some, Option.some.injEq, Prod.mk.injEq] at built
    exact ⟨p,built⟩

private theorem source (cd : CallData) (st : Storage) :
    (rt true).machine.run
      (update.evalFree V ops (by repeat' constructor) ⟨⟩) (cd,st,[]) =
    if wrap256 cd.callvalue = 0 then
      .inr (.inl (wrap256 (amount cd st)),cd,Machine.store st (key cd) (amount cd st),[event cd st])
    else .inl () := by
  change (rt true).machine.run (guarded.evalFree V ops (by repeat' constructor) ⟨⟩
    (if wrap256 (wrap256 cd.callvalue) = 0 then .inr ⟨⟩ else .inl ⟨⟩)) (cd,st,[]) = _
  rw [wrap256_idempotent]
  split <;> rfl

theorem update_endsIn (cd : CallData) (st : Storage) (present : cd.present = true) (ok : wrap256 cd.callvalue = 0) :
    ∃ g, g ≤ 25345 ∧ Machine.EndsIn cd updateCode (access true) (entry st) g
      (.returned (beBytes 32 (amount cd st)) (Machine.store st (key cd) (amount cd st))
        [event cd st]) := by
  obtain ⟨p, cap, asm⟩ := checked compileUpdate
  have run := source cd st
  rw [if_pos ok] at run
  have v : Command.Verify ops (rt true).spec false (fun _ => PUnit.{1}) update ⟨⟩ (cd,st,[]) :=
    Command.Verify.trivial ops update _ _
  obtain ⟨g,w,le,ends,⟨ref,_⟩,_⟩ :=
    p.soundFree asm cd (w := World.entry st) v (by repeat' constructor) run ⟨rfl,present⟩
  rw [cap] at le
  change (cd,Machine.store st (key cd) (amount cd st),[event cd st]) =
    (cd,w.storage,w.logs) at ref
  have same := congrArg Prod.snd ref
  obtain ⟨store,logs⟩ := Prod.mk.inj same
  change Machine.EndsIn _ _ _ _ _ (.returned (beBytes 32 (wrap256 (amount cd st))) _ _ w.transient w.snapshot) at ends
  have temp : w.transient = fun _ => 0 :=
    funext fun k => ends.transientFrame (fun _ h => h) k (fun h => h)
  rw [temp, ends.noSnapshot (fun _ h => h), ← store, ← logs, show wrap256 (amount cd st) = amount cd st from wrap256_idempotent _] at ends
  exact ⟨g,le,ends⟩

theorem revert_endsIn (cd : CallData) (st : Storage) (present : cd.present = true) (bad : wrap256 cd.callvalue ≠ 0) :
    ∃ g, g ≤ 25345 ∧ Machine.EndsIn cd updateCode (access true) (entry st) g (.reverted []) := by
  obtain ⟨p, cap, asm⟩ := checked compileUpdate
  have run := source cd st
  rw [if_neg bad] at run
  have v : Command.Verify ops (rt true).spec false (fun _ => PUnit.{1}) update ⟨⟩ (cd,st,[]) :=
    Command.Verify.trivial ops update _ _
  obtain ⟨path⟩ := (update.evalFree_rel (rt true).machine ops (by repeat' constructor)
    ⟨⟩ (cd,st,[]) (.inl ())).mpr run
  obtain ⟨g,le,ends⟩ := p.abort asm cd (w := World.entry st) v path (data := []) rfl ⟨rfl,present⟩
  rw [cap] at le
  exact ⟨g,le,ends⟩

theorem read_endsIn (cd : CallData) (st : Storage) (present : cd.present = true) :
    ∃ g, g ≤ 2115 ∧ Machine.EndsIn cd readCode (access false) (entry st) g
      (.returned (beBytes 32 (wrap256 (st (wrap256 cd.caller)))) st []) := by
  obtain ⟨p, cap, asm⟩ := checked compileRead
  have v : Command.Verify ops (rt false).spec false (fun _ => PUnit.{1}) lookup ⟨⟩ (cd,st,[]) :=
    Command.Verify.trivial ops lookup _ _
  obtain ⟨g,w,le,ends,⟨ref,_⟩,_⟩ := p.soundFree asm cd (w := World.entry st) v
    (z := .inl (wrap256 (st (wrap256 (wrap256 cd.caller))))) (sent' := (cd,st,[]))
    (by repeat' constructor) rfl ⟨rfl,present⟩
  rw [cap] at le
  change (cd,st,([] : List Log)) = (cd,w.storage,w.logs) at ref
  have same := congrArg Prod.snd ref
  obtain ⟨store,logs⟩ := Prod.mk.inj same
  have temp : w.transient = fun _ => 0 :=
    funext fun k => ends.transientFrame (fun _ h => h) k (fun h => h)
  rw [temp, ends.noSnapshot (fun _ h => h), ← store, ← logs, wrap256_idempotent] at ends
  exact ⟨g,le,ends⟩

end EvmBridge.Checks.Account
