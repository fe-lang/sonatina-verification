import Frontend.Stele.Dialect
import Backend.Evm.EvmMachine

/-! # Interaction requests in scalar ABI format

One call consumes two entries in the execution transcript. The first
selects the amount offered by GAS and the second resolves the message.
A query only consults the current account view. -/

set_option autoImplicit false
namespace SteleBridge
open Sonatina Frontend.Stele

def hostQuery : Query → HostOp
  | .balance => .balance
  | .extcodesize => .extcodesize
  | .extcodehash => .extcodehash
  | .blockhash => .blockhash

def hostKind : CallKind → HostOp
  | .call => .call
  | .staticcall => .staticcall
  | .delegatecall => .delegatecall

def hostView (a : Frontend.Stele.Account) : AccountView :=
  ⟨a.store,a.transient,a.balance,a.present,a.token⟩

def payload (selector : Option Nat) (words : List Nat) : Bytes :=
  selector.elim [] (beBytes 4) ++ words.flatMap (beBytes 32)

def hostRequest (kind : CallKind) (gas addr amt : Nat) (selector : Option Nat)
    (words : List Nat) : Message :=
  ⟨wrap256 gas,addr % 2^160,if kind == .call then amt else 0,payload selector words⟩

def response (r : CallReply) : Response :=
  { store := r.storage, transient := r.transient, present := r.present, balance := r.balance
    token := r.token, success := r.success, size := r.data.length, word := readBE 32 r.data }

def sourceHost (h : CallHost) : Host where
  query i q a v := h.query i (hostQuery q) a (hostView v)
  gas i v := h.query i .gas 0 (hostView v)
  send i k a t sel words v :=
    let view := hostView v
    let msg := hostRequest k (h.query i .gas 0 view) a t sel words
    response (h.invoke (i+1) (hostKind k) msg view)

end SteleBridge
