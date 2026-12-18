import SteleBridgeAuto.Extended
import SteleBridgeAuto.Deploy

/-! # Deployment and runtime of a looping initializer with both storage maps -/
set_option autoImplicit false

namespace SteleBridge.Extended

theorem refines : Stele.contractRefinement config image.initcode contract :=
  compileContract_refines agrees rfl compiled

end SteleBridge.Extended
