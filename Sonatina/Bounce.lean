import Init

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina
universe u

/-- Each node suspends the next descent or resumption until the
interpreter has unwound its stack. -/
inductive Bounce (α : Type u) where
  | done (a : α)
  | more (k : Unit → Bounce α)

/-- Force suspended traversal steps in a tail loop. -/
def Bounce.run {α : Type u} : Bounce α → α
  | .done a => a
  | .more k => run (k ())

end Sonatina
