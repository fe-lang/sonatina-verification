import SteleBridge.Message

/-! # Low-level messages with empty inputs and unobserved raw bytes -/
set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Frontend.Stele Frontend.Stele.Internal
open Builder (cmd)

variable {u : Site} {pre : Assume} {l : Data} {e : EVM.State} {t : State}
  {Γ Δ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {out : Obs u Δ}
  {kind : CallKind} {recv pay : Stele.Expr} {target eth : Eval}
  {ctrl : Control Δ} {fuel : Nat} {k : Tail Δ}
  {ok data : String}

def rawFormat (kind : CallKind) : Format := ⟨kind,none,[]⟩

theorem Aligned.bytes (h : Aligned u l e t) (name : String) (bs : ByteArray) :
    Aligned u (l.insert name (.bytes bs)) e t := by
  refine ⟨?_,h.env,h.fields,h.hash,h.store,h.immutable,h.readImm,h.input,h.procedures⟩
  intro a er b
  simp only [Data.insert]
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  split
  · simp
  · exact h.clean a er b

theorem frameReply {v} (h : Sync s ρ l) :
    Sync (replyScope s) (replyEnv v ρ) l := by
  exact h.shift _ (Thin.selectId ρ)

theorem frameHide (h : Sync s ρ l) (name : String) (bs : ByteArray) :
    Sync (hideBytes name s) ρ (l.insert name (.bytes bs)) := by
  intro b mem
  obtain ⟨has,neq⟩ := List.mem_filter.mp mem
  obtain ⟨x,hx,rep⟩ := h b has
  have ne : b.1.name ≠ .localVar name := by simpa using neq
  exact ⟨_,(Data.get?_insert ne).trans hx,rep⟩

theorem rest_insert {writes : List BindingName} {name : String} {v} (h : .localVar name ∈ writes) :
    Rest writes l (l.insert name v) :=
  fun _ skip => Data.get?_insert (fun eq => skip (eq.symm ▸ h))

private theorem raw_empty (u : Site) (l : Data) (e : EVM.State) :
    Stele.evalExpr? u.cfg (u.fr l) e (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  rw [Stele.evalExpr?,Stele.evalExpr?]
  rfl

def rawStmt (kind : CallKind) (recv pay : Stele.Expr) (ok data : String) :=
  let empty := Stele.Expr.newBytes (.intLit 0)
  match kind with
  | .call => Stele.Stmt.lowLevelCall recv pay empty ok data true
  | .staticcall => Stele.Stmt.lowLevelCall recv pay empty ok data false
  | .delegatecall => Stele.Stmt.delegateCall recv empty ok data

theorem raw_ok
    (call : SentFrom u pre (rawFormat kind) recv pay target eth [] []) :
    Correct u (rawBlock u.tables kind target eth ok data)
      (S u (rawStmt kind recv pay ok data)) pre := by
  intro l e t align valid Γ Δ s ρ sync exit ctrl k d fuel out hc run
  have emp := raw_empty u l e
  have sent := send_ok call align valid sync (k := fun t => rawReply ok data t k) hc run
  cases sent with
  | receiver rev =>
    cases kind
    · exact ⟨_,.lowLevelCallReceiverRevert rev,.reverted⟩
    · exact ⟨_,.lowLevelCallReceiverRevert rev,.reverted⟩
    · exact ⟨_,.delegateCallReceiverRevert rev,.reverted⟩
  | payment a rev =>
    cases kind
    · exact ⟨_,.lowLevelCallSendRevert a rev,.reverted⟩
    · exact ⟨_,.lowLevelCallSendRevert a rev,.reverted⟩
    · rw [call.payable.resolve_left (by decide),Stele.evalExpr?] at rev; cases rev
  | arguments _ _ rev => rw [Stele.evalExprs?] at rev; cases rev
  | forbidden a amt _ nz off mode =>
    cases kind
    · exact ⟨_,.lowLevelCallStatic a amt emp nz off,.forbidden mode⟩
    · exact ⟨_,.lowLevelCallStatic a amt emp nz off,.forbidden mode⟩
    · rw [call.payable.resolve_left (by decide),Stele.evalExpr?] at amt
      cases amt
      exact (nz rfl).elim
  | @completed addr vs ns success dst bs tt z n Γ₁ sc env d' a amt _ perm enc via _ aligned fs body path =>
    change Encoded [] vs ns at enc
    cases enc
    let result := ((l.insert ok (.bool success)).insert data (.bytes bs))
    have exec : Stele.ExecStmt u.cfg (u.fr l) e (rawStmt kind recv pay ok data)
        (.ok (u.fr result) dst) := by
      cases kind <;> cases success
      · exact .lowLevelCallFailure perm a amt emp via
      · exact .lowLevelCallSuccess perm a amt emp via
      · exact .lowLevelCallFailure perm a amt emp via
      · exact .lowLevelCallSuccess perm a amt emp via
      · exact .delegateCallFailure a emp via
      · exact .delegateCallSuccess a emp via
    have linked := (aligned.insert (boolRep success) ok).bytes data bs
    have rest : Rest [.localVar ok,.localVar data] l result := by
      intro name skip
      exact (rest_insert (l := l.insert ok (.bool success)) (v := .bytes bs)
        (name := data) (writes := [.localVar ok,.localVar data]) (by simp) name skip).trans
        (rest_insert (v := .bool success) (name := ok) (writes := [.localVar ok,.localVar data]) (by simp) name skip)
    have reply := frameReply (v := resultWords success bs) fs
    have live := frameHide (reply.pushVar ⟨ok,.bool⟩ (boolRep success)) data bs
    dsimp only [rawReply] at body
    cases tail : k (hideBytes data (pushVar ⟨.localVar ok,.bool⟩ (replyScope sc))) <;> rw [tail] at body <;> cases body
    rw [Builder.cmd_letBind,Builder.prod_var] at path
    exact ⟨_,exec,.normal linked rest live tail path⟩

end SteleBridge.Elab
