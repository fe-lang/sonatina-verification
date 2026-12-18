import SteleBridge.HostReply
import SteleBridge.Basic
import SteleBridge.ElabBinary

/-! # Scalar argument staging and the message boundary -/
set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (prod cmd)

variable {u : Site} {pre : Assume} {l : Data} {e : EVM.State} {t : State}
    {Γ D : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ}
    {d : C D Γ} {fuel : Nat} {out : Obs u D}
    {args : List Stele.Expr} {ys : List Expr} {ts : List RTy}

def Arguments (u : Site) (pre : Assume) :=
  List.Forall₂ (fun x y => Reads u (expr u.slots y false) x pre)

private theorem args_run (es : Arguments u pre args ys) (align : Aligned u l e t)
    (valid : pre l e) (sync : Sync s ρ l) (k : MsgCont Γ D ts.length)
    (el : messageArgs u.slots ts ys s k = .ok d)
    (run : cmd (machineFor u.p) d ρ t fuel = some out) :
    (Stele.evalExprs? u.cfg (u.fr l) e args = .revert ∧ out = .inl (revert u.p)) ∨
    ∃ (Δ : Internal.Ctx) (i : Thin Γ Δ) (p : Sonatina.Frontend.TProd L (Args ts.length) Δ) (d' : C D Δ) (ρ' : Env V Δ) (vs : List Stele.Value),
      k i p = .ok d' ∧ i.select ρ' = ρ ∧ Stele.evalExprs? u.cfg (u.fr l) e args = .ok vs ∧
      Encoded ts vs (Args.words ts.length (prod p ρ')) ∧
      cmd (machineFor u.p) d' ρ' t fuel = some out := by
  induction es generalizing ts Γ with
  | nil =>
    cases ts
    · exact .inr ⟨_,.id _,Sonatina.Frontend.unit,_,ρ,[],el,Thin.selectId _,by rw [Stele.evalExprs?]; rfl,.nil,run⟩
    · contradiction
  | @cons x y xs ys read _ ih =>
    cases ts
    · contradiction
    rename_i a ts
    rcases word_ok read align valid sync (D := D) (fun j b p => do
      Internal.check a b
      messageArgs u.slots ts ys (Internal.shift j s) fun m rest =>
        k (j.comp m) (Sonatina.Frontend.pair (Sonatina.Frontend.rename m p) rest)) el run with
      ⟨rev,rfl⟩ | ⟨Δ,j,b,p,d',ρ',x',ok,sel,ev,rep,path⟩
    · exact .inl ⟨by rw [Stele.evalExprs?, rev]; rfl,rfl⟩
    cases ch : Internal.check a b <;> rw [ch] at ok
    · cases ok
    cases goodCheck ch
    rcases ih (ts := ts) (sync.shift j sel) (fun m rest =>
        k (j.comp m) (Sonatina.Frontend.pair (Sonatina.Frontend.rename m p) rest)) ok path with
      ⟨rev,rfl⟩|⟨Θ,m,p',d'',ρ'',vs,hit,sel',ex,enc,done⟩
    · exact .inl ⟨by simp only [Stele.evalExprs?,ev,rev,Stele.EvalResult.bind,bind],rfl⟩
    refine .inr ⟨_,j.comp m,_,_,_,x'::vs,hit,by rw [Thin.selectComp,sel',sel],
      by simp only [Stele.evalExprs?,ev,ex,Stele.EvalResult.bind,bind,pure],?_,done⟩
    have pair := Builder.prod_pair (Sonatina.Frontend.rename m p) p' ρ''
    rw [Builder.prod_rename,sel'] at pair
    refine (congrArg (fun v => Encoded (a :: ts) (x' :: vs) (Args.words (ts.length+1) v)) pair).mpr ?_
    exact .cons rep.1 rep.2 enc

abbrev Handle (D : Internal.Ctx) :=
  ∀ {Δ : Internal.Ctx}, Locals (ReplyScope Δ) → Checked (C D (ReplyScope Δ))

def replyEnv (v : Nat × Nat × Nat) (ρ : Env V Γ) : Env V (ReplyScope Γ) :=
  (v.2.1,v.2.2,v.1,v.2,ρ)

variable {n : Nat} {info : CallInfo n} {p : Sonatina.Frontend.TProd L (.tensor Pair (Args n)) Γ}
  {body : C D (ReplyScope Γ)}

private theorem issue_run (allowed : u.p = true ∨ info.kind ≠ .call ∨ wrap256 (prod p ρ).1.2 = 0)
    (run : cmd (machineFor u.p) (issue info p body) ρ t fuel = some out) :
    cmd (machineFor u.p) body (replyEnv (t.message info (prod p ρ)).1 ρ)
      (t.message info (prod p ρ)).2 fuel = some out := by
  unfold issue at run
  rw [Builder.cmd_perform] at run
  revert out
  unfold Obs
  cases mode : u.p <;> intro _ run
  · have ok : (false || info.kind != .call || wrap256 (prod p ρ).1.2 == 0) = true := by
      rw [mode] at allowed
      simpa [bne_iff_ne] using allowed
    change (Fuel.request (E := Bool) (R := State) (X := Val V (.tensor W Pair))
      (fun s => if false || info.kind != .call || wrap256 (prod p ρ).1.2 == 0 then
        Sum.inr (s.message info (prod p ρ)) else .inl true) _) t fuel = _ at run
    simp only [ok,↓reduceIte,Fuel.request,Fuel.resume,Builder.cons_splitPair,Builder.cmd_cut,Builder.prod_var] at run
    exact run
  · change (Fuel.request (E := Unit) (R := State) (X := Val V (.tensor W Pair))
      (fun s => Sum.inr (s.message info (prod p ρ))) _) t fuel = _ at run
    simp only [Fuel.request,Fuel.resume,Builder.cons_splitPair,Builder.cmd_cut,Builder.prod_var] at run
    exact run

private theorem issue_forbidden (static : u.p = false) (kind : info.kind = .call)
    (nz : wrap256 (prod p ρ).1.2 ≠ 0)
    (run : cmd (machineFor u.p) (issue info p body) ρ t fuel = some out) :
    out = .inl (violation u.p) := by
  unfold issue at run
  rw [Builder.cmd_perform] at run
  revert out
  unfold Obs
  rw [static]
  intro out run
  change (Fuel.request (E := Bool) (R := State) (X := Val V (.tensor W Pair))
      (fun s => if false || info.kind != .call || wrap256 (prod p ρ).1.2 == 0 then
        Sum.inr (s.message info (prod p ρ)) else .inl true) _) t fuel = _ at run
  simp only [kind, bne_self_eq_false, beq_eq_false_iff_ne.mpr nz, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte,Fuel.request] at run
  exact (Option.some.inj run).symm

/-- The independently checked ABI of the outgoing buffer. -/
structure Format where
  kind : CallKind
  selector : Option Nat
  params : List RTy

def Format.Small (f : Format) : Prop :=
  (if f.selector.isSome then 4 else 0) + f.params.length * 32 < wordMod

def Called (kind : CallKind) (e : EVM.State) (target : Ethereum.AccountAddress)
    (n : Nat) (input : ByteArray) (ok : Bool) (dst : EVM.State) (bs : ByteArray) :=
  match kind with
  | .delegatecall => Stele.delegateCallViaEVM e (EVM.address target) input (ok,dst,bs)
  | .call => Stele.callViaEVM e (EVM.address target) n input (ok,dst,bs) true
  | .staticcall => Stele.callViaEVM e (EVM.address target) n input (ok,dst,bs) false

inductive Sent (u : Site) (l : Data) (e : EVM.State) (f : Format)
    (recv pay : Stele.Expr) (xs : List Stele.Expr) (k : Handle D) (fuel : Nat) :
    Obs u D → Prop
  | receiver : Stele.evalExpr? u.cfg (u.fr l) e recv = .revert →
      Sent u l e f recv pay xs k fuel (.inl (revert u.p))
  | payment {addr} : Stele.evalExpr? u.cfg (u.fr l) e recv = .ok (.address addr) →
      Stele.evalExpr? u.cfg (u.fr l) e pay = .revert →
      Sent u l e f recv pay xs k fuel (.inl (revert u.p))
  | arguments {addr n} : Stele.evalExpr? u.cfg (u.fr l) e recv = .ok (.address addr) →
      Stele.evalExpr? u.cfg (u.fr l) e pay = .ok (.int n) →
      Stele.evalExprs? u.cfg (u.fr l) e xs = .revert →
      Sent u l e f recv pay xs k fuel (.inl (revert u.p))
  | forbidden {addr n vs} : Stele.evalExpr? u.cfg (u.fr l) e recv = .ok (.address addr) →
      Stele.evalExpr? u.cfg (u.fr l) e pay = .ok (.int n) →
      Stele.evalExprs? u.cfg (u.fr l) e xs = .ok vs →
      EVM.wordOfInt n ≠ ⟨0⟩ → e.executionEnv.perm = false → u.p = false →
      Sent u l e f recv pay xs k fuel (.inl (violation u.p))
  | completed {addr vs ns ok dst bs t' out} {n : Nat} {Δ : Internal.Ctx} {s : Locals Δ} {ρ : Env V Δ} {d} :
      Stele.evalExpr? u.cfg (u.fr l) e recv = .ok (.address addr) →
      Stele.evalExpr? u.cfg (u.fr l) e pay = .ok (.int n) →
      Stele.evalExprs? u.cfg (u.fr l) e xs = .ok vs →
      (EVM.wordOfInt n = ⟨0⟩ ∨ e.executionEnv.perm = true) →
      Encoded f.params vs ns →
      Called f.kind e addr n ⟨(payload f.selector ns).toArray⟩ ok dst bs →
      bs.size < wordMod → Aligned u l dst t' → FrameSync s ρ l →
      k (replyScope s) = .ok d →
      cmd (machineFor u.p) d (replyEnv (resultWords ok bs) ρ) t' fuel = some out →
      Sent u l e f recv pay xs k fuel out

private theorem length_words {types vs ns} (e : Encoded types vs ns) :
    (ns.flatMap (beBytes 32)).length = types.length * 32 := by
  induction e with
  | nil => rfl
  | cons _ _ _ ih =>
    rw [List.flatMap_cons,List.length_append,length_beBytes,ih,List.length_cons,Nat.add_mul]
    omega

private theorem length_payload {f : Format} {vs ns} (small : f.Small) (e : Encoded f.params vs ns) :
    (payload f.selector ns).length < wordMod := by
  rw [payload,List.length_append,length_words e]
  unfold Format.Small at small
  cases x : f.selector <;> rw [x] at small
  · exact small
  · rw [Option.elim_some,length_beBytes]; exact small

private theorem addr_id (a : Ethereum.AccountAddress) :
    EVM.address a = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

private theorem pay_zero {n : Nat} (zero : n = 0) : EVM.wordOfInt n = ⟨0⟩ := by
  cases zero; rfl

private theorem pay_nz {n : Nat} (small : n < wordMod) (nz : n ≠ 0) : EVM.wordOfInt n ≠ ⟨0⟩ := by
  intro h
  apply nz
  have eq := congrArg Ethereum.UInt256.toNat h
  rw [EVM.wordOfInt,if_neg (by omega)] at eq
  exact (Nat.mod_eq_of_lt small).symm.trans eq

variable {fmt : Format} {recv pay : Stele.Expr} {target eth : Eval} {k : Handle D}

structure MessageInputs (address value params payment bounded : Prop) : Prop where
  receive : address
  send : value
  args : params
  payable : payment
  small : bounded

abbrev SentFrom (u : Site) (pre : Assume) (fmt : Format)
    (recv pay : Stele.Expr) (target eth : Eval) (args : List Stele.Expr) (ys : List Expr) : Prop :=
  MessageInputs (Reads u target recv pre) (Reads u eth pay pre) (Arguments u pre args ys)
    (fmt.kind = .call ∨ pay = .intLit 0) fmt.Small

variable {pkt : Sonatina.Frontend.TProd L (.tensor Pair (Args fmt.params.length)) Γ}
  {address : Nat} {vs : List Stele.Value}

def Staged (u : Site) (l : Data) (e : EVM.State) (fmt : Format)
    (recv pay : Stele.Expr) (args : List Stele.Expr) (ρ : Env V Γ)
    (pkt : Sonatina.Frontend.TProd L (.tensor Pair (Args fmt.params.length)) Γ) :=
  ∃ (target : Nat) (vs : List Stele.Value),
    Stele.evalExpr? u.cfg (u.fr l) e recv = .ok (.address (.ofNat target)) ∧
    Stele.evalExpr? u.cfg (u.fr l) e pay = .ok (.int (Int.ofNat (prod pkt ρ).1.2)) ∧
    Stele.evalExprs? u.cfg (u.fr l) e args = .ok vs ∧
    Encoded fmt.params vs (Args.words fmt.params.length (prod pkt ρ).2) ∧
    (prod pkt ρ).1.1 = target ∧ (show Nat from (prod pkt ρ).1.2) < wordMod

private theorem finish_send (call : SentFrom u pre fmt recv pay target eth args ys)
    (align : Aligned u l e t) (staged : Staged u l e fmt recv pay args ρ pkt)
    (locals : FrameSync s ρ l) (compiled : k (replyScope s) = .ok body)
    (run : cmd (machineFor u.p)
      (issue (n := fmt.params.length) ⟨fmt.kind,fmt.selector⟩ pkt body) ρ t fuel = some out) :
    Sent u l e fmt recv pay args k fuel out := by
  obtain ⟨dstAddr,vs,addr,amt,ev,packet,atAddr,limit⟩ := staged
  let info : CallInfo fmt.params.length := ⟨fmt.kind,fmt.selector⟩
  have mode : info.kind = fmt.kind := rfl
  have tag : info.selector = fmt.selector := rfl
  have payable := call.payable
  have capacity := call.small
  have zero : info.kind = .call ∨ (show Nat from (prod pkt ρ).1.2) = 0 := by
    rcases payable with m | rfl
    · exact .inl (mode.trans m)
    · rw [Stele.evalExpr?] at amt
      exact .inr (Int.ofNat_inj.mp (Stele.Value.int.inj (Stele.EvalResult.ok.inj amt.symm)))
  by_cases allow : u.p = true ∨ (show Nat from (prod pkt ρ).1.2) = 0
  · have enough := length_payload capacity packet
    rw [← tag] at enough
    obtain ⟨ok,dst,bs,via,small,aligned,words⟩ :=
      align.interact (info := info) (x := prod pkt ρ) zero enough
    have path := issue_run (allow.imp_right (fun h => Or.inr ((wrap256_of_lt limit).trans h))) run
    rw [words] at path
    refine .completed addr amt ev ?_ packet ?_ small aligned locals compiled path
    · exact allow.symm.imp pay_zero (fun h => align.permission.symm.trans h)
    · unfold Called; rw [addr_id]
      unfold makeRequest Request.Via at via
      simp only [mode,tag,atAddr] at via
      cases hm : fmt.kind <;> rw [hm] at via <;> exact via
  · have off := Bool.eq_false_iff.mpr (mt Or.inl allow)
    have nz := mt Or.inr allow
    rw [issue_forbidden off (zero.resolve_right nz) (fun h => nz ((wrap256_of_lt limit).symm.trans h)) run]
    exact .forbidden addr amt ev (pay_nz limit nz) (align.permission.symm.trans off) off


abbrev Packet (f : Format) (s : Locals Γ) (a b : P Γ) (k : Handle D) :
    MsgCont Γ D f.params.length :=
  fun i v => do
    let pairArg := Sonatina.Frontend.pair (Sonatina.Frontend.rename i a)
      (Sonatina.Frontend.rename i b)
    return issue (n := f.params.length) ⟨f.kind,f.selector⟩ (Sonatina.Frontend.pair pairArg v)
      (← k (replyScope (Internal.shift i s)))

theorem send_ok (call : SentFrom u pre fmt recv pay target eth args ys)
    (align : Aligned u l e t) (valid : pre l e) (sync : Sync s ρ l) (names : Names s)
    (el : send u.slots fmt.kind target eth fmt.selector fmt.params ys s k = .ok d)
    (run : cmd (machineFor u.p) d ρ t fuel = some out) :
    Sent u l e fmt recv pay args k fuel out := by
  rcases word_ok call.receive align valid sync (D := D) (fun i b a => do
    Internal.check .address b
    eth (Internal.shift i s) fun m v => asWord v fun j t amt => do
      Internal.check .uint256 t
      let mj := m.comp j
      let sc := Internal.shift mj (Internal.shift i s)
      messageArgs u.slots fmt.params ys sc (Packet fmt sc (Sonatina.Frontend.rename mj a) amt k))
    el run with
    ⟨rev,rfl⟩ | ⟨Δ,j,b,a,d',ρ',x,ok,sel,addr,rep,path⟩
  · exact .receiver rev
  cases ch : Internal.check .address b <;> rw [ch] at ok
  · cases ok
  cases goodCheck ch
  have rep' := rep.2
  rw [Decode.unpack] at rep'
  split at rep' <;> cases rep'
  rcases word_ok call.send align valid (sync.shift j sel) (D := D) (fun m t amt => do
    Internal.check .uint256 t
    let sc := Internal.shift m (Internal.shift j s)
    messageArgs u.slots fmt.params ys sc (Packet fmt sc (Sonatina.Frontend.rename m a) amt k))
    ok path with
    ⟨rev,rfl⟩ | ⟨Θ,m,b,amt,d'',ρ'',x,ok2,sel2,val,rep2,path2⟩
  · exact .payment addr rev
  cases ch : Internal.check .uint256 b <;> rw [ch] at ok2
  · cases ok2
  cases goodCheck ch
  have vx := rep2.2
  rw [Decode.unpack] at vx
  cases vx
  let sc := Internal.shift m (Internal.shift j s)
  rcases args_run call.args align valid ((sync.shift j sel).shift m sel2)
      (Packet fmt sc (Sonatina.Frontend.rename m a) amt k) ok2 path2 with
    ⟨rev,rfl⟩ | ⟨Ξ,o,v,d₃,ρ₃,vs,ok3,sel3,ev,enc,path3⟩
  · exact .arguments addr val rev
  dsimp only [Packet] at ok3
  cases cb : k (replyScope (Internal.shift o sc)) <;> rw [cb] at ok3 <;> cases ok3
  refine finish_send call align ?_ ⟨(((sync.shift j sel).shift m sel2).shift o sel3),
    ((names.shift j).shift m).shift o⟩ cb path3
  unfold Staged
  have eq1 := Builder.prod_rename o amt ρ₃
  have eq2 := Builder.prod_rename o (Sonatina.Frontend.rename m a) ρ₃
  rw [sel3] at eq1 eq2
  rw [Builder.prod_rename m a ρ'',sel2] at eq2
  simp only [Builder.prod_pair]
  rw [eq1,eq2]
  exact ⟨_,vs,addr,val,ev,enc,rfl,rep2.1⟩

end SteleBridge.Elab
