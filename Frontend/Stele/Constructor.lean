import Frontend.Stele.Elaborate

/-! # Constructor binders and live immutable outputs

Constructor arguments populate the initial open de Bruijn context. Immutable
locals use a private namespace and start at zero. Branches and loops thread
assignments to these names through the usual statement elaborator. The exit
tuple contains a word per use in the runtime, in relocation order.
-/

set_option autoImplicit false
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

/-- Both fallthrough and a bare return publish exactly the current immutable
tuple at the head exit. The enclosing deployment linker owns this exit. -/
def elaborate (d : Decl) (outs : List Param) : Checked (Term d outs) := do
  validateParams d.params
  validateParams d.imms
  (stmts d.slots d.body).run (scope d.inputs) (.result (.publish outs) .here) .outside
    (resume outs .here)

end Frontend.Stele.Constructor
