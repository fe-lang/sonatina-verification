import SteleBridgeAuto.Transient

/-! # Differential messages for a transient slot with persistent storage at
the same numeric key. The runner checks the two maps independently. -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Extended
open Sonatina

inductive Expect
  | success (bytes : Bytes) (cell : Nat)
  | fail
  | decode
  | forbidden

structure Probe where
  label : String
  data : Bytes
  perm : Bool
  owner : Bool
  expect : Expect

def probes : List Probe :=
  let write := beBytes 4 0x29e99f07
  let read := beBytes 4 0x59e02dd7
  let arg := fun n => write ++ beBytes 32 n
  [⟨"TSTORE",arg 5,true,true,.success [] 64⟩,
   ⟨"TSTORE deletion",arg 1,true,true,.success [] 0⟩,
   ⟨"SHL truncation",arg (Nat.pow 2 255 + 5),true,true,.success [] 64⟩,
   ⟨"EXP wrapping",arg (Nat.pow 2 254 + 1),true,true,.success [] 0⟩,
   ⟨"TLOAD",read,true,true,.success (beBytes 32 77) 77⟩,
   ⟨"TLOAD static",read,false,true,.success (beBytes 32 77) 77⟩,
   ⟨"TSTORE static",arg 5,false,true,.forbidden⟩,
   ⟨"TSTORE absent",arg 5,true,false,.success [] 0⟩,
   ⟨"TLOAD absent",read,false,false,.success (beBytes 32 0) 0⟩,
   ⟨"missing arg",write,false,true,.decode⟩,
   ⟨"receive",[],true,true,.success [] 77⟩,
   ⟨"short fallback",[1,2],true,true,.fail⟩,
   ⟨"unknown fallback",[1,2,3,4],true,true,.fail⟩]

end SteleBridge.Extended
