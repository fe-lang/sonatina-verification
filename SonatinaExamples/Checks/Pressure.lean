import SonatinaExamples.Pressure

/-! # Two distinct let sites, each independently recomputable -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Pressure
open Sonatina.Examples.Pressure

/-- The small witness checks discovery alone. The native sweep also
assembles and executes all schedules on the twelve-input instance. -/
theorem bothSites :
    (Discover.joint (tests 0) (15, source 0 2 1) (sites 0 2 1)).length = 3 := by decide +kernel

theorem unknownSize :
    Discover.joint (tests 0) (15, source 0 2 1) (sites 0 3 4) = [] := (rfl)

theorem withPlacement :
    (Discover.joint (tests 0) (15, source 0 2 1) (schedule 0 2 1 [14])).length = 7 := by decide +kernel

end Sonatina.Examples.Checks.Pressure
