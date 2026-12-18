import SteleBridge.DecodeReply
import SteleBridge.RawCall
import SteleBridge.Branch

/-! # Typed calls and recovering callee failure -/
set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd)

variable {u : Site} {pre : Assume} {l : Data} {e : EVM.State} {t : State}
  {Γ Δ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {out : Obs u Δ}
  {perm : Bool} {recv pay : Stele.Expr} {target eth : Eval}
  {ctrl : Control Δ} {fuel : Nat} {k : Tail Δ}
  {ret err : String} {args : List Stele.Expr} {ys : List Expr}
  {m : External} {a b : Block} {y n : List Stele.Stmt}

def typedFormat (perm : Bool) (m : External) : Format :=
  ⟨.ofPerm perm,some m.selector,m.params⟩

private theorem bind_ok {α β : Type} {x : Checked α} {f : α → Checked β} {y}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases h
  | ok x => exact ⟨_,rfl,h⟩

private theorem pure_ok {α : Type} {x y : α} (h : (pure x : Checked α) = .ok y) : x = y :=
  Except.ok.inj h

private theorem typedVia {addr amt vs ns ok dst bs}
    (abi : MatchesABI u.cfg m) (enc : Encoded (typedFormat perm m).params vs ns)
    (via : Called (typedFormat perm m).kind e addr amt
      ⟨(payload (typedFormat perm m).selector ns).toArray⟩ ok dst bs) :
    Stele.typedCallViaEVM u.cfg e (EVM.address addr) m.name amt vs (ok,dst,bs) perm :=
  ⟨_,abi.1 _ _ enc,by cases perm <;> exact via⟩

private theorem wordRep (bs : ByteArray) :
    Represents .uint256 (readBE 32 bs.data.toList) (.int (readBE 32 bs.data.toList)) :=
  ⟨readBE_lt 32 _,rfl⟩

private theorem reply_ok {yes : C (ReplyScope Γ) Δ} {bs : ByteArray}
    (ok : 32 ≤ bs.size ∧ bs.size < 2^255)
    (compiled : bindReply ret (replyScope s) k = .ok yes)
    (path : cmd (machineFor u.p) yes (replyEnv (resultWords true bs) ρ) t fuel = some out)
    (frame : Sync s ρ l) :
    ∃ body, k (pushVar ⟨.localVar ret,.uint256⟩ (replyScope s)) = .ok body ∧
      Sync (pushVar ⟨.localVar ret,.uint256⟩ (replyScope s))
        (readBE 32 bs.data.toList,replyEnv (resultWords true bs) ρ)
        (l.insert ret (.int (readBE 32 bs.data.toList))) ∧
      cmd (machineFor u.p) body (readBE 32 bs.data.toList,replyEnv (resultWords true bs) ρ)
        t fuel = some out := by
  unfold bindReply at compiled
  dsimp only at compiled
  cases tail : k (pushVar ⟨.localVar ret,.uint256⟩ (replyScope s)) <;> rw [tail] at compiled <;> cases compiled
  rw [Builder.cmd_letBind,Builder.prod_var] at path
  have reply := frameReply (v := resultWords true bs) frame
  refine ⟨_,rfl,reply.pushVar ⟨ret,.uint256⟩ (wordRep bs),?_⟩
  have eq : All.lookup (replyEnv (resultWords true bs) ρ) (.there .here) = readBE 32 bs.data.toList :=
    if_neg (Nat.not_lt.mpr ok.1)
  rw [eq] at path
  exact path

section
variable {exit : Exit Δ} {res : Stele.ExecResult}

private theorem catchError {bs : ByteArray}
    (post : Post u (l.insert err (.bytes bs)) b.changes exit k fuel ctrl res out) :
    Post u l (.localVar ret :: .localVar err :: (a.changes ++ b.changes)) exit k fuel ctrl res out :=
  Post.prepend (rest_insert (l := l) (v := .bytes bs) (name := err) (writes := [.localVar ret,.localVar err]) (by simp))
    (post.widen (w' := a.changes ++ b.changes) (fun _ => List.mem_append_right _))

private theorem catchResult {v}
    (post : Post u (l.insert ret v) a.changes exit k fuel ctrl res out) :
    Post u l (.localVar ret :: .localVar err :: (a.changes ++ b.changes)) exit k fuel ctrl res out :=
  Post.prepend (rest_insert (l := l) (v := v) (name := ret) (writes := [.localVar ret,.localVar err]) (by simp))
    (post.widen (w' := a.changes ++ b.changes) (fun _ => List.mem_append_left _))
end

theorem external_ok (abi : MatchesABI u.cfg m)
    (call : SentFrom u pre (typedFormat perm m) recv pay target eth args ys) :
    Correct u (typedBlock u.tables perm target eth m ys ret)
      (S u (.externalCall recv m.name pay args ret perm)) pre := by
  intro l e t align valid Γ Δ s ρ sync exit ctrl k d fuel out hc run
  have sent := send_ok call align valid sync
    (k := fun t => do return decodeReply (← bindReply ret t k) Internal.fail) hc run
  cases sent with
  | receiver rev => exact ⟨_,.externalCallReceiverRevert rev,.reverted⟩
  | payment a rev => exact ⟨_,.externalCallSendRevert a rev,.reverted⟩
  | arguments a v rev => exact ⟨_,.externalCallArgsRevert a v rev,.reverted⟩
  | forbidden a amt vals nz off mode => exact ⟨_,.externalCallStatic a amt vals nz off,.forbidden mode⟩
  | @completed addr vs ns success dst bs tt z n Γ₁ sc env d' a amt vals allowed enc via small aligned fs body path =>
    have invoked := typedVia (u := u) (perm := perm) abi enc via
    dsimp only at body
    obtain ⟨_,tail,eq⟩ := bind_ok body
    rw [← pure_ok eq] at path
    rw [decodeReply_ok u.p _ _ _ _ small] at path
    cases success
    · rw [if_neg (by decide),fail_run] at path
      cases path
      exact ⟨_,.externalCallFailure allowed a amt vals invoked,.reverted⟩
    · have dec := (abi.2 bs).trans (decodeResult m.name bs)
      rw [if_pos rfl] at path
      split at dec
      · rename_i size
        rw [if_pos size] at path
        obtain ⟨_,tail',live,next⟩ := reply_ok size tail path fs
        exact ⟨_,.externalCallSuccess allowed a amt vals invoked dec,.normal
          (aligned.insert (wordRep bs) ret) (rest_insert (l := l) (v := .int (readBE 32 bs.data.toList)) (name := ret) (writes := [.localVar ret]) (.head _))
          live tail' next⟩
      · rename_i size
        rw [if_neg size,fail_run] at path
        cases path
        exact ⟨_,.externalCallReturnDecodeRevert allowed a amt vals invoked dec,.reverted⟩

private theorem joinedDecode {A : Sonatina.Sequent.Ty Unit}
    {yes no : C (ReplyScope Γ) (A :: Δ)} {ok : Bool} {bs : ByteArray}
    {f : Unit → Checked (Sonatina.Frontend.TCons L A (ReplyScope Γ) Δ)} {code}
    (small : bs.size < wordMod)
    (built : joinTail (decodeReply yes no) f = .ok code)
    (path : cmd (machineFor u.p) code (replyEnv (resultWords ok bs) ρ) t fuel = some out) :
    ∃ z tail, cmd (machineFor u.p)
        (if ok then if 32 ≤ bs.size ∧ bs.size < 2^255 then yes else Internal.fail else no)
        (replyEnv (resultWords ok bs) ρ) t fuel = some z ∧
      (∀ v t, z = .inr (.inl v,t) → f () = .ok tail) ∧
      Fuel.resume (Sum.elim (Builder.cons (machineFor u.p) tail (replyEnv (resultWords ok bs) ρ))
        Fuel.ret) z fuel = some out := by
  rw [← decodeReply_ok u.p yes no ok bs small ρ]
  exact joined built path

theorem checked_ok (abi : MatchesABI u.cfg m)
    (call : SentFrom u pre (typedFormat perm m) recv pay target eth args ys)
    (yes : Correct u a (Seq u y)) (no : Correct u b (Seq u n)) :
    Correct u (checkedBlock u.tables perm target eth m ys ret err a b)
      (S u (.checkedCall recv m.name pay args ret y err n perm)) pre := by
  intro l e t align valid Γ Δ s ρ sync exit ctrl k d fuel out hc run
  have sent := send_ok call align valid sync (k := fun t => do
      let live := retainScalars (.localVar err :: (a.hidden ++ b.hidden)) t
      let vs := locals (.localVar ret :: .localVar err :: (a.changes ++ b.changes)) live
      let next : Tail (frame vs :: Δ) := Internal.resume vs .here
      let hit ← bindReply ret t fun z => a.run z exit.lift ctrl.lift next
      let miss ← b.run (hideBytes err t) exit.lift ctrl.lift next
      joinTail (decodeReply hit miss) fun _ => unpack k vs live) hc run
  cases sent with
  | receiver rev => exact ⟨_,.checkedCallReceiverRevert rev,.reverted⟩
  | payment dest rev => exact ⟨_,.checkedCallSendRevert dest rev,.reverted⟩
  | arguments dest v rev => exact ⟨_,.checkedCallArgsRevert dest v rev,.reverted⟩
  | forbidden dest amt vals nz off mode =>
    exact ⟨_,.checkedCallStatic dest amt vals nz off,.forbidden mode⟩
  | @completed addr vs ns success dst bs tt z amount Γ₁ sc env d' dest amt vals allowed enc via small aligned fs body path =>
    have invoked := typedVia (u := u) (perm := perm) abi enc via
    dsimp only at body
    obtain ⟨yesCmd,hit,body⟩ := bind_ok body
    obtain ⟨noCmd,miss,eq⟩ := bind_ok body
    obtain ⟨_,_,path,hu,go⟩ := joinedDecode (u := u) (ok := success) (ρ := env) small eq path
    have base := (frameReply (v := resultWords success bs) fs).retainScalars
      (.localVar err :: (a.hidden ++ b.hidden))
    cases success
    · rw [if_neg (by decide)] at path
      have live := frameHide (frameReply (v := resultWords false bs) fs) err bs
      obtain ⟨res,ex,post⟩ := no (aligned.bytes err bs) True.intro live exit.lift ctrl.lift _ miss path
      refine ⟨res,.checkedCallFail allowed dest amt vals invoked ex,?_⟩
      refine rejoin base hu ?_ go
      exact catchError (l := l) (a := a) (ret := ret) (err := err) (bs := bs) post
    · have dec := (abi.2 bs).trans (decodeResult m.name bs)
      rw [if_pos rfl] at path
      split at dec
      · rename_i size
        rw [if_pos size] at path
        obtain ⟨_,tail',live,next⟩ := reply_ok size hit path fs
        obtain ⟨res,ex,post⟩ := yes (aligned.insert (wordRep bs) ret) True.intro
          live exit.lift ctrl.lift _ tail' next
        refine ⟨res,.checkedCallSuccess allowed dest amt vals invoked dec ex,?_⟩
        refine rejoin base hu ?_ go
        exact catchResult (l := l) (b := b) (ret := ret) (err := err)
          (v := .int (readBE 32 bs.data.toList)) post
      · rename_i size
        rw [if_neg size,fail_run] at path
        cases path
        cases go
        exact ⟨_,.checkedCallReturnDecodeRevert allowed dest amt vals invoked dec,.reverted⟩

end SteleBridge.Elab
