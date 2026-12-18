import EvmBridge.Transcript
import EvmBridge.MessageHost
import EvmBridge.Preserve
import EvmBridge.Step
import EvmBridge.Passive
import EvmBridge.Call
import EvmBridge.CodeCopy
import EvmBridge.Transient
import EvmBridge.HashLog

/-! Forward simulation at the current program counter, including operations
that read or update the execution environment, account storage and logs. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

/-- The event cursor tracks the part of the actual oracle run consumed by
the compiled prefix. The host is fixed at entry, including the original
transaction state used to determine storage pricing. -/
def Connected (x : OracleEntry) (w : World) (s : State) : Prop :=
  (∃ h, w.session = some h ∧ h.host = (script x).host s.σ₀ s.executionEnv ∧ Cursor x h.index s) ∧
  s.machineState.returnData.data.toList = w.returnData

def FullStateRel (cd : CallData) (code : List Opcode) (allowed : Access → Prop)
    (σ : AccountMap) (init : LogSeries) (m : Machine) (s : State)
    (view : Observation := .account) (origin : Option OracleEntry := none) : Prop :=
  StateRel code m s cd.codeTail ∧ EnvRel cd s.executionEnv cd.codeTail ∧ PermRel allowed s.executionEnv ∧
  origin.elim (AccountRel view cd allowed σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap ∧
    LogsRel s.executionEnv.codeOwner init m.world.logs s.substate ∧ m.world.Idle) fun x =>
    AccountRel .account (current cd m.world) allowed (decodeToken (m.world.view cd).token)
      s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap ∧
    Connected x m.world s

variable {m : Machine} {s : State} {t : Sonatina.Step} {o : Opcode}

theorem local_sim (ctx : FrameContext AccountMap (Option LogSeries))
    (len : (encode ctx.code).length < wordMod)
    (env : EnvRel ctx.cd s.executionEnv ctx.cd.codeTail)
    (perm : PermRel ctx.allowed s.executionEnv)
    (store : AccountRel ctx.view (current ctx.cd m.world) ctx.allowed ctx.initial
      s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    (logs : Journal s.executionEnv.codeOwner ctx.logs m.world.logs s.substate)
    (a : AtStep ctx.cd ctx.code m s o t ctx.cd.codeTail)
    (nh : ∀ op, o ≠ .host op)
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) :
    WorldSim ctx.view (current ctx.cd m.world) ctx.allowed ctx.initial ctx.logs ctx.code s
      (m.gasBound ctx.code) t := by
  obtain ⟨view, cd, code, allowed, σ, init⟩ := ctx
  delta Machine.gasBound Machine.access at *
  rw [a.atPC] at ok ⊢
  by_cases b : B1 o
  · exact (core_sim len b a).toWorld a nh (by rintro rfl; exact b)
      (by rintro rfl; exact b) (by rintro n rfl; exact b) store logs
  have pass : ∀ {g : Nat} (q : Sim code s g t cd.codeTail) (ns : o ≠ .sstore)
      (nt : o ≠ .tstore) (nl : ∀ n, o ≠ .log n),
      WorldSim view (current cd m.world) allowed σ init code s g t :=
    fun q ns nt nl => q.toWorld a nh ns nt nl store logs
  cases o with
  | host op => exact (nh op rfl).elim
  | plain =>
    exact pass (ambient_sim a env b) (by nofun) (by nofun) (by nofun)
  | pushSymbol => exact pass (symbol_sim a env.2.2.2.2.imm) (by nofun) (by nofun) (by nofun)
  | codesize => exact pass (codesize_sim a env) (by nofun) (by nofun) (by nofun)
  | codecopy => exact pass (codecopy_sim a env) (by nofun) (by nofun) (by nofun)
  | selfbalance =>
    exact pass (selfbalance_sim a (store.balance (ok .selfbalance rfl))) (by nofun) (by nofun) (by nofun)
  | tload =>
    apply pass (tload_sim a (store.readTransient ?_)) (by nofun) (by nofun) (by nofun)
    cases hs : m.stack with
    | nil =>
      have he := a.exec
      rw [Machine.exec, hs] at he
      contradiction
    | cons k xs =>
      rw [hs] at ok
      exact ⟨_, ok (.tload (wrap256 k)) rfl⟩
  | tstore =>
    have auth : ∀ k xs, m.stack = k :: xs → allowed (.tstore (wrap256 k)) := by
      intro k xs h
      rw [h] at ok
      exact ok _ rfl
    refine tstore_sim a store auth ?_ logs
    cases hs : m.stack with
    | nil =>
      have he := a.exec
      rw [Machine.exec, hs] at he
      contradiction
    | cons k xs => exact perm.2.2 _ (auth _ _ hs)
  | keccak256 => exact pass (keccak_sim a env.2.2.2.1) (by nofun) (by nofun) (by nofun)
  | log => exact log_sim a (perm.2.1 (ok .log rfl)) store logs
  | sload => exact sload_sim a store logs
  | sstore =>
    refine sstore_sim a store ?_ logs
    cases hs : m.stack with
    | nil =>
      have he := a.exec
      rw [Machine.exec, hs] at he
      contradiction
    | cons k xs =>
      rw [hs] at ok
      exact perm.1 _ (ok (.sstore (wrap256 k)) rfl)
  | _ => exact False.elim (b True.intro)

theorem step_sim_full (ctx : FrameCtx)
    (len : (encode ctx.code).length < wordMod)
    (rel : FullStateRel ctx.cd ctx.code ctx.allowed ctx.initial ctx.logs m s ctx.view)
    (step : m.step ctx.cd ctx.code = some t)
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) :
    WorldSim ctx.view ctx.cd ctx.allowed ctx.initial (some ctx.logs) ctx.code s (m.gasBound ctx.code) t := by
  obtain ⟨base, env, perm, store, logs,idle⟩ := rel
  obtain ⟨o,a⟩ := atStep len base step
  have nh : ∀ op, o ≠ .host op := by
    rintro op rfl
    have e := a.exec
    rw [Machine.no_interaction idle.1] at e
    contradiction
  have st : AccountRel ctx.view (current ctx.cd m.world) ctx.allowed ctx.initial
      s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap := by
    rw [current_idle idle]; exact store
  have sim := local_sim ⟨ctx.view,ctx.cd,ctx.code,ctx.allowed,ctx.initial,some ctx.logs⟩
    len env perm st (by rintro _ eq; cases eq; exact logs) a nh ok
  rw [current_idle idle] at sim
  exact sim

structure InvocationData (Entry : Type) where
  x : Entry
  cd : CallData
  code : List Opcode
  allowed : Access → Prop

noncomputable abbrev Invocation := InvocationData OracleEntry

abbrev Invocation.Sync (ctx : Invocation) (m : Machine) (s : State) :=
  FullStateRel ctx.cd ctx.code ctx.allowed ctx.x.σ ctx.x.A.logSeries m s .account (some ctx.x) ∧
  (∀ v, ctx.allowed (.external v) → v ≠ 0 → s.executionEnv.perm = true)

namespace Invocation

variable {ctx : Invocation} {n : Machine} {s' : State} {op : HostOp} {h : Session}

/-- A positive debit bounds the number of remaining recursive X steps even
when the debit is determined by a nested Θ evaluation. -/
def Advance (ctx : Invocation) (m n : Machine) (s : State) : Prop :=
  Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
  ∃ u δ, Xstep (D_J s.executionEnv.code 0) s = .ok (u,none) ∧
    0 < δ ∧ δ ≤ m.gasBound ctx.code ∧ m.gasBound ctx.code ≤ wordMod * δ ∧
    u.machineState.gasAvailable.toNat + δ = s.machineState.gasAvailable.toNat ∧
    u.executionEnv = s.executionEnv ∧ ctx.Sync n u

private theorem accountReply (cd : CallData) (w : World) (h : Session) (P : Access → Prop)
    {owner : AccountAddress} {σ : AccountMap} {r : CallReply} {data : ByteArray}
    (agree : r = reply owner σ r.success data) :
    let y := { w with storage := r.storage, transient := r.transient,
                      session := some {h with token := r.token}, ownerPresent := some r.present,
                      selfbalance := some (wrap256 r.balance) }
    AccountRel .account (current cd y) P (decodeToken (y.view cd).token) owner
      r.storage r.transient σ := by
  generalize r.success = ok at agree
  subst r
  dsimp only [AccountRel,current,World.view,World.balance,World.present,reply,
    Option.elim,Option.getD]
  rw [decode_encodeToken]
  refine ⟨ExactAccount.entry _ _,?_⟩
  unfold BalanceRel
  cases σ.get? owner with
  | none => rfl
  | some a =>
    change a.balance = UInt256.ofNat (wrap256 a.balance.toNat)
    rw [wrap256_of_lt (show a.balance.toNat < wordMod from a.balance.val.isLt)]
    exact congrArg UInt256.mk (Fin.ext (wrap256_of_lt a.balance.val.isLt).symm)

private theorem permitted (b : MessageFrame) (a : AtStep ctx.cd ctx.code m s (.host b.op) t ctx.cd.codeTail)
    (stk : m.stack = b.args) (perm : ∀ v, ctx.allowed (.external v) → v ≠ 0 → s.executionEnv.perm = true)
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) : b.Permitted s := by
  rintro ⟨deny,nonzero⟩
  apply deny
  refine perm (wrap256 b.value) (ok _ ?_) (fun eq => nonzero (congrArg UInt256.mk (Fin.ext eq)))
  rw [Machine.access,a.atPC,stk]
  obtain ⟨op,g,dst,v,i,n,x,l,xs,hk⟩ := b
  rcases hk with rfl | ⟨rfl | rfl,rfl⟩ <;> rfl

private theorem invoke (a : AtStep ctx.cd ctx.code m s (.host op) (.next n) ctx.cd.codeTail)
    (rel : ctx.Sync m s) (kind : op = .call ∨ op = .staticcall ∨ op = .delegatecall)
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) : ctx.Advance m n s := by
  obtain ⟨b,h,rfl,stk,session⟩ := MessageFrame.unpack a kind
  obtain ⟨⟨_,env,perm,store,⟨⟨h',hs,host,cursor⟩,_⟩⟩,auth⟩ := rel
  obtain rfl := Option.some.inj (hs.symm.trans session)
  have tick : event s = some b.op := by
    rw [event,a.decoded]; rcases kind with e|e|e <;> rw [e] <;> rfl
  obtain ⟨fwd,warm⟩ := cursor.message tick (b.ofState_eq a.rel stk)
  have oracle := fun flag v run =>
    Script.message_reply b a stk host store.1 fwd warm (flag := flag) (v := v) run
  rcases b.message_sim a stk session (permitted b a stk auth ok)
      (fun flag v run => (oracle flag v run).1) with
    oog | ⟨_,flag,v,δ,eq,run,step,pos,cap,charge,related⟩
  · exact .inl oog
  cases eq
  have bound : m.gasBound ctx.code = wordMod := by
    rw [Machine.gasBound,a.atPC]
    rcases kind with e|e|e <;> rw [e] <;> rfl
  have ret := b.delivered run
  have restored : (b.resume flag v).executionEnv = s.executionEnv := ret.env
  obtain ⟨⟨_,data⟩,response⟩ := oracle flag v run
  refine .inr ⟨_,δ,step,pos,bound ▸ cap,?_,charge,restored,?_⟩
  · rw [bound]; exact Nat.le_mul_of_pos_right _ pos
  have next := cursor.advance step
  rw [tick] at next
  cases b.localStep a stk session
  refine ⟨⟨related,restored ▸ env,restored ▸ perm,?_,?_,data⟩,restored ▸ auth⟩
  · rw [restored]
    exact accountReply ctx.cd m.world h' ctx.allowed response
  · refine ⟨_,rfl,?_,next⟩
    rw [restored,show (b.resume flag v).σ₀ = s.σ₀ from ret.initial]
    exact host

private def Quiet (o : Opcode) :=
  o ≠ .call ∧ o ≠ .staticcall ∧ o ≠ .delegatecall

private theorem answers (a : AtStep ctx.cd ctx.code m s (.host op) (.next n) ctx.cd.codeTail)
    (rel : ctx.Sync m s) (q : IsQuery op) : Answers ctx.cd m s op := by
  obtain ⟨⟨_,_,_,store,⟨⟨h,session,host,cursor⟩,_⟩⟩,_⟩ := rel
  intro h' hs x
  cases Option.some.inj (hs.symm.trans session)
  have acc := recoverMap (v := m.world.view ctx.cd) store.1
  rw [host]
  simp only [Script.host,acc]
  refine Eq.trans ?_ (wrap256_of_lt (show (queryAnswer s op x).toNat < wordMod from
    (queryAnswer s op x).val.isLt))
  rcases q with rfl|rfl|rfl|rfl|rfl
  · have gas := cursor.gas (by rw [event,a.decoded]; rfl)
    rw [gas]; rfl
  · rfl
  · rfl
  · simp only [show (HostOp.extcodehash == HostOp.gas) = false from rfl,
      Bool.false_eq_true,↓reduceIte,queryAnswer,State.extCodeHash,fresh]
    split <;> rfl
  · rfl

private theorem reading (a : AtStep ctx.cd ctx.code m s (.host op) (.next n) ctx.cd.codeTail)
    (rel : ctx.Sync m s) (quiet : Quiet (.host op)) :
    ReadSim ctx.code m s (op.gasBound m.world.activeWords m.stack) (.next n) ctx.cd.codeTail := by
  have data := rel.1.2.2.2.2.2
  rcases quiet with ⟨c,t,d⟩
  cases op with
  | call | staticcall | delegatecall => contradiction
  | returndatasize => exact returndatasize_sim a data
  | returndatacopy => exact returndatacopy_sim a data
  | _ =>
    exact query_sim a (by unfold IsQuery; simp) (answers a rel (by unfold IsQuery; simp))

private def Moved (s : State) (w : World) (h : Session) (w' : World) :=
  w'.session = some {h with index := h.index + if (event s).isSome then 1 else 0} ∧
  w'.selfbalance = w.selfbalance ∧ w'.ownerPresent = w.ownerPresent ∧ w'.returnData = w.returnData

private theorem move (a : AtStep ctx.cd ctx.code m s o (.next n) ctx.cd.codeTail)
    (quiet : Quiet o) (session : m.world.session = some h) : Moved s m.world h n.world := by
  by_cases localOp : ∀ p, o ≠ .host p
  · obtain ⟨sess,balance,present,data⟩ := Machine.step_local localOp a.atPC a.step
    have idle : event s = none := by
      rw [event,a.decoded]
      cases o with
      | plain p => cases p <;> rfl
      | host p => exact (localOp p rfl).elim
      | log n =>
        obtain ⟨i,hi⟩ := n
        match i with
        | 0 | 1 | 2 | 3 | 4 => rfl
        | i + 5 => omega
      | _ => rfl
    exact ⟨by rw [idle]; exact sess.trans session,balance,present,data⟩
  obtain ⟨op,ne⟩ := not_forall.mp localOp
  obtain rfl := not_not.mp ne
  have e := a.exec
  rw [Machine.exec] at e
  unfold Machine.interact at e
  rw [session] at e
  unfold Moved
  rw [event,a.decoded]
  obtain ⟨c,t,d⟩ := quiet
  cases op with
  | call | staticcall | delegatecall => contradiction
  | gas => cases e; exact ⟨rfl,rfl,rfl,rfl⟩
  | returndatasize => cases e; exact ⟨session,rfl,rfl,rfl⟩
  | returndatacopy =>
    split at e <;> try contradiction
    split at e <;> cases e
    exact ⟨session,rfl,rfl,rfl⟩
  | _ =>
    cases st : m.stack <;> rw [st] at e <;> cases e
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem ordinary (a : AtStep ctx.cd ctx.code m s o (.next n) ctx.cd.codeTail)
    (rel : ctx.Sync m s) (quiet : Quiet o) (len : (encode ctx.code).length < wordMod)
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) : ctx.Advance m n s := by
  obtain ⟨⟨_,env,perm,store,⟨⟨h,session,host,cursor⟩,data⟩⟩,auth⟩ := id rel
  have sim : WorldSim .account (current ctx.cd m.world) ctx.allowed
      (decodeToken (m.world.view ctx.cd).token) none ctx.code s (m.gasBound ctx.code) (.next n) := by
    by_cases localOp : ∀ p, o ≠ .host p
    · exact local_sim ⟨.account,ctx.cd,ctx.code,ctx.allowed,_,none⟩ len env perm store
        (by nofun) a localOp ok
    obtain ⟨op,ne⟩ := not_forall.mp localOp
    obtain rfl := not_not.mp ne
    rw [Machine.gasBound,a.atPC]
    exact (reading a rel quiet).toWorld store (by nofun)
  rcases sim with ⟨_,oog⟩|⟨u,halt,δ,step,le,charge,env',rfl,pos,cap,related,newStore,_⟩
  · exact .inl oog
  have big : m.gasBound ctx.code ≤ wordMod * δ :=
    Nat.le_trans cap (Nat.mul_le_mul_right _ (by decide : 22100 ≤ wordMod))
  obtain ⟨initial,returned⟩ := passiveFields a quiet step
  obtain ⟨sess,balance,present,buf⟩ := move a quiet session
  refine .inr ⟨u,δ,step,pos,le,big,charge,env',⟨related,env' ▸ env,env' ▸ perm,?_,?_,?_⟩,env' ▸ auth⟩
  · rw [env']
    simp only [World.view,sess,session,Option.elim,current,World.balance,World.present,balance,present]
      at newStore ⊢
    exact newStore
  · exact ⟨_,sess,by rw [initial,env']; exact host,cursor.advance step⟩
  · rw [returned,buf,data]

theorem advance (ctx : Invocation) (len : (encode ctx.code).length < wordMod)
    (rel : ctx.Sync m s) (step : m.step ctx.cd ctx.code = some (.next n))
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) : ctx.Advance m n s := by
  obtain ⟨o,a⟩ := atStep len rel.1.1 step
  by_cases c : o = .call
  · subst o; exact invoke a rel (.inl rfl) ok
  by_cases t : o = .staticcall
  · subst o; exact invoke a rel (.inr (.inl rfl)) ok
  by_cases d : o = .delegatecall
  · subst o; exact invoke a rel (.inr (.inr rfl)) ok
  exact ordinary a rel ⟨c,t,d⟩ len ok

end Invocation

end EvmBridge
