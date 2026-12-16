import Prelude.Iso

/-!
# Function extensionality from Lean's axiom

Optional axiom-backed function extensionality. This module is not imported by `Prelude`.
Function extensionality depends on `Quot.sound`, so proofs using it do not reduce to `rfl`.
-/

set_option autoImplicit false

universe u v

namespace Prelude.Axiom

/-- Function extensionality inherited from Lean's quotient-based equality theorem. -/
theorem funext {α : Type u} {P : α → Type v} {f g : (x : α) → P x}
    (p : Homotopy f g) : f = g :=
  _root_.funext p

end Prelude.Axiom
