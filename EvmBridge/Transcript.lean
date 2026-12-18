import EvmBridge.Host
import EvmBridge.Message

/-! # Indexing the oracle's interaction points

The oracle is deterministic at each step. A script is selected from this
execution alone, before evaluating a source command or a lowered program.
A terminal state need never be inspected by a simulation. -/
namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

noncomputable def event (s : State) : Option HostOp :=
  (decode s.executionEnv.code s.machineState.pc).elim none fun d =>
    if d.1 == .GAS then some .gas
    else if d.1 == .CALL then some .call
    else if d.1 == .STATICCALL then some .staticcall
    else if d.1 == .DELEGATECALL then some .delegatecall
    else none

private noncomputable def nextState (s : State) : State :=
  (Xstep (D_J s.executionEnv.code 0) s).toOption.elim s fun p => p.2.elim p.1 (fun _ => s)

private noncomputable def timeline (x : OracleEntry) (n : Nat) : State :=
  Nat.rec (motive := fun _ => State) (fresh x.σ x.σ₀ x.gas x.A x.I) (fun _ s => nextState s) n

private noncomputable def count (x : OracleEntry) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k i => i + if (event (timeline x k)).isSome then 1 else 0) n

def Cursor (x : OracleEntry) (i : Nat) (s : State) : Prop :=
  ∃ n, timeline x n = s ∧ count x n = i

namespace Cursor
variable {x : OracleEntry} {i : Nat} {s u : State}

theorem start (x : OracleEntry) : Cursor x 0 (fresh x.σ x.σ₀ x.gas x.A x.I) :=
  ⟨0,rfl,rfl⟩

theorem advance (here : Cursor x i s) (step : Xstep (D_J s.executionEnv.code 0) s = .ok (u,none)) :
    Cursor x (i + if (event s).isSome then 1 else 0) u := by
  obtain ⟨n,rfl,rfl⟩ := here
  exact ⟨n+1,by change nextState (timeline x n) = _; rw [nextState,step]; rfl,rfl⟩

private theorem strict {n m : Nat} (lt : n < m) (tick : (event (timeline x n)).isSome) :
    count x n < count x m := by
  have mono : Monotone (count x) := monotone_nat_of_le_succ (fun k => Nat.le_add_right _ _)
  apply Nat.lt_of_lt_of_le _ (mono lt)
  change _ < count x n + if (event (timeline x n)).isSome then 1 else 0
  rw [if_pos tick]; exact Nat.lt_succ_self _

noncomputable def atEvent (x : OracleEntry) (i : Nat) : State :=
  open Classical in
  if h : ∃ s, Cursor x i s ∧ (event s).isSome then h.choose
  else fresh x.σ x.σ₀ x.gas x.A x.I

theorem unique (here : Cursor x i s) {op} (hit : event s = some op) :
    atEvent x i = s := by
  have existsEvent : ∃ t, Cursor x i t ∧ (event t).isSome := ⟨s,here,by rw [hit]; rfl⟩
  rw [atEvent,dif_pos existsEvent]
  generalize he : existsEvent.choose = t
  have seen := existsEvent.choose_spec
  rw [he] at seen
  clear he
  obtain ⟨⟨m,rfl,hm⟩,good⟩ := seen
  obtain ⟨n,rfl,hn⟩ := here
  rcases Nat.lt_trichotomy m n with lt | eq | lt
  · exact (Nat.ne_of_lt (strict lt good) (hm.trans hn.symm)).elim
  · rw [eq]
  · exact (Nat.ne_of_lt (strict lt (by rw [hit]; rfl)) (hn.trans hm.symm)).elim

end Cursor

private noncomputable def boundaryAt (x : OracleEntry) (i : Nat) : Option MessageFrame :=
  let s := Cursor.atEvent x i
  (event s).bind fun op => MessageFrame.ofState op s

noncomputable def script (x : OracleEntry) : Script where
  gas i := (Cursor.atEvent x i).machineState.gasAvailable.subNat 2 |>.toUInt256
  forwarded i := (boundaryAt x i).elim ⟨0⟩ (fun b => b.forwarded (Cursor.atEvent x i))
  substate i := (boundaryAt x i).elim x.A (fun b => b.warmed (Cursor.atEvent x i))

theorem Cursor.gas {x : OracleEntry} {i : Nat} {s : State} (here : Cursor x i s)
    (hit : event s = some .gas) :
    (script x).gas i = (s.machineState.gasAvailable.subNat 2).toUInt256 := by
  simp only [script,here.unique hit]

theorem Cursor.message {x : OracleEntry} {i : Nat} {s : State} {b : MessageFrame}
    (here : Cursor x i s) (hit : event s = some b.op) (atPc : MessageFrame.ofState b.op s = some b) :
    (script x).forwarded i = b.forwarded s ∧ (script x).substate i = b.warmed s := by
  simp only [script,boundaryAt,here.unique hit,hit,Option.bind_some,atPc,Option.elim_some,true_and]

end EvmBridge
