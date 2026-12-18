import Sonatina.Driver

/-! Reasons a typed program may fail lowering or assembly. -/

set_option autoImplicit false
namespace Sonatina.Typed

inductive EvmReject where
  | runtimeSize
  | stackLimit
  | jumpWidthOverflow
  | stackReach
  | spillLimit
  | unsupportedPureOp
  | unsupportedEffectOp
  | footprintExceeded
  | invalidEntry
  | unsupportedLayout
  | unboundedGas
  deriving DecidableEq

abbrev Diagnostic := Driver.Reject EvmReject
abbrev Checked := Except Diagnostic

end Sonatina.Typed
