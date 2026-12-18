import Frontend.Stele.Elaborate

/-! # Constructor binders and live immutable outputs

Constructor arguments populate the initial open de Bruijn context. Immutable
locals use a private namespace and start at zero. Branches and loops thread
assignments to these names through the usual statement elaborator. The exit
tuple contains a word per use in the runtime, in relocation order.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Stele.Constructor
open Sonatina Sonatina.Frontend Prelude Internal

inductive Input where
  | argument (offset : Nat)
  | zero

abbrev Bindings := List (Param × Input)

def arguments (off : Nat) : List Param → Bindings
  | [] => []
  | p :: ps => (p,.argument off) :: arguments (off+32) ps

def bindings (params imms : List Param) : Bindings :=
  arguments 0 params ++ imms.map fun p => (p,.zero)

def ctx (xs : Bindings) : Ctx := xs.map fun _ => W

def scope : (xs : Bindings) → Locals (ctx xs)
  | [] => []
  | (p,_) :: xs => pushVar p (scope xs)

def Input.read (word : Nat → Nat) : Input → Nat
  | .argument n => word n
  | .zero => 0

def initial (word : Nat → Nat) : (xs : Bindings) → Sonatina.Sequent.Env V (ctx xs)
  | [] => ⟨⟩
  | (_,v) :: xs => (Input.read word v, initial word xs)

structure Decl where
  params : List Param
  /-- Immutable locals are already namespaced by the source importer. -/
  imms : List Param
  slots : List StorageDecl
  body : List Stmt

def Decl.inputs (d : Decl) := bindings d.params d.imms

abbrev Term (d : Decl) (outs : List Param) := C [frame outs, Pair] (ctx d.inputs)

/-- The head exit publishes the immutable tuple. The ordinary function
return exit stays separate, so an early return cannot become a patch value. -/
def elaborate (d : Decl) (outs : List Param) : Checked (Term d outs) := do
  validateParams d.params
  validateParams d.imms
  (stmts d.slots d.body).run (scope d.inputs) (.envelope none (.there .here))
    (resume outs .here)

end Frontend.Stele.Constructor
