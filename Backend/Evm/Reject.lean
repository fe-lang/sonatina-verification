import Sonatina.Driver

/-! Reasons a typed program may fail lowering or assembly. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed

inductive EvmReject where
  | runtimeSize
  | stackLimit
  | jumpWidthOverflow
  | stackReach
  | spillLimit
  | unsupportedPureOp
  | unsupportedEffectOp
  | exitHeightMismatch
  | danglingImport
  | footprintExceeded
  | invalidEntry
  | unsupportedLayout
  | missingBackEdge
  | unboundedGas
  deriving DecidableEq

abbrev Diagnostic := Driver.Reject EvmReject
abbrev Checked := Except Diagnostic

end Sonatina.Typed
