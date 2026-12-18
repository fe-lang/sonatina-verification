import Frontend.Stele.Constructor
import SonatinaExamples.Stele.Link

/-! # Open constructor linking

The argument loader and the deployment exit depend on the enclosing
image, unlike a calldata-only input and a scalar return. The sequent
compiler sees the constructor as an ordinary open block. Its sole exit
is linked to code which copies the template, patches the returned words,
and publishes the result. Only the loader and publisher need relocation.
-/

set_option autoImplicit false
namespace SonatinaExamples.Stele.Constructor
open Sonatina Sonatina.Binding Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open _root_.Frontend.Stele _root_.Frontend.Stele.Constructor

def byte : Fin 32 := ⟨0,by decide⟩
def short : Fin 32 := ⟨1,by decide⟩

def copy (h dst src size : Nat) : Closed h h :=
  .before (.push short size) (.before (.push short src)
    (.before (.push byte dst) .codecopy))

def argument (base h : Nat) : _root_.Frontend.Stele.Constructor.Input → Closed h (h+1)
  | .argument n => .before (copy h 0 (base+n) 32) (.before .push0 .mload)
  | .zero => .push0

def loader (base : Nat) :
    (xs : Bindings) → {Γ : Internal.Ctx} → Thin Γ (ctx xs) → Closed 0 (ctxWidth Γ)
  | [], _, .nil => .skip
  | (_,v) :: xs, _, .keep i => .before (loader base xs i) (argument base _ v)
  | _ :: xs, _, .skip i => loader base xs i

def stores : (offsets : List Nat) → Closed offsets.length 0
  | [] => .skip
  | p :: ps => .before (.push short (64+p)) (.before .mstore (stores ps))

def publish (head len : Nat) (sites : List Nat) : Fragment sites.length none ⟨[],[]⟩ :=
  .before (copy _ 64 head len) (.before (stores sites)
    (.before (.push short len) (.before (.push byte 64) .ret)))

/-- Every patch consumes one word from the exit frame. -/
theorem frameWidth : ∀ (xs : List Param), width (Internal.frame (xs.map Internal.Var.ofImm)) = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    change 1 + width (Internal.frame ((y::ys).map Internal.Var.ofImm)) = (y::ys).length + 1
    rw [frameWidth (y::ys),Nat.add_comm]

def exitBlock {n : Nat} {ps : List Nat} (head len : Nat) (sites : List Nat) (size : sites.length = n) :
    Lower.Block n ps false :=
  .halt (size ▸ publish head len sites) none

theorem placedPublisher {head len n : Nat} {sites : List Nat} {size : sites.length = n}
    {code pc stop} {ps : List Nat} {a : Labels ps}
    (p : Placed (exitBlock (ps := ps) head len sites size).body code pc stop
      (project (exitBlock head len sites size).live a)) :
    Placed (publish head len sites) code pc stop ⟨⟩ := by
  cases size
  exact p

variable {decl : Decl} {outs : List Param}

/-- The publisher is the constructor's sole local exit. Callee ports
follow it, so both relocation passes share the very same relative bodies. -/
private def exits (outs : List Param) (lib : List Lower.Entry) : Exits 0 [Internal.frame (outs.map Internal.Var.ofImm)] :=
  .push [] { Exits.empty with library := lib }

structure Body (d : Constructor.Term decl outs) where
  entries : List Lower.Entry
  main : LoweredIn.{0,0,0,0,0,0} (provider false decl.declarations.procedures) ops (exits outs entries) d.thinΔ d.term (fun _ => False) true

def body (d : Constructor.Term decl outs) : Checked (Body d) := do
  let fs := decl.declarations.procedures
  let lib ← routines false fs
  (placeCommand [] pureCode short (exits outs lib.entries)
    d.thinΔ (.compact ⟨EffectCompiler.unwatched (effects fs),lib.resolve⟩) d.term true
    fun x => .done (.ok ⟨lib.entries,x⟩)).run

structure Object (d : Constructor.Term decl outs) (b : Body d) (head len : Nat)
    (sites : List Nat) where
  size : sites.length = 0 + width (Internal.frame (outs.map Internal.Var.ofImm))
  block : Lower.Block (ctxWidth d.supp) (b.entries.map Lower.Entry.height) false
  links : Links b.main.block (exitBlock head len sites size) block

def attach {d : Constructor.Term decl outs} (b : Body d) (head len : Nat) (sites : List Nat)
    (fits : sites.length = outs.length) : Object d b head len sites :=
  let size := fits.trans ((Nat.zero_add _).trans (frameWidth outs)).symm
  let linked := connect b.main.block (exitBlock head len sites size)
  ⟨size,linked.val,linked.property⟩

def Object.link {d : Constructor.Term decl outs} {b : Body d} {head len : Nat} {sites : List Nat}
    (o : Object d b head len sites) : Fragment 0 none ⟨[],[]⟩ :=
  .before (loader (head + len) decl.inputs d.thin) (Block.attach (es := b.entries) (ls := []) o.block rfl)

structure Image (d : Constructor.Term decl outs) (len : Nat) (sites : List Nat) where
  lowered : Body d
  head : Nat
  object : Object d lowered head len sites
  ops : List Opcode
  placement : assemble object.link = some ops
  size : (encode ops).length = head
  fits : head + len + 32 * decl.params.length ≤ 49152
  limit : len ≤ 24576
  bounded : sites.all (fun p => decide (p+32 ≤ len)) = true

/-- One sequent lowering. PUSH2 fixes the layout before the absolute
source offsets are known. The resolved image is assembled once and the
size check discharges the relocation equation. -/
def assembleImage (d : Constructor.Term decl outs) (len : Nat) (sites : List Nat)
    (widthOK : sites.length = outs.length) : Checked (Image d len sites) := do
  let b ← body d
  let draft := attach b 0 len sites widthOK
  let head := draft.link.byteSize
  if fit : head + len + 32 * decl.params.length ≤ 49152 then
    if limit : len ≤ 24576 then
      if safe : sites.all (fun p => decide (p+32 ≤ len)) then
        let obj := attach b head len sites widthOK
        if size : obj.link.byteSize = head then
          match asm : assembleExcept obj.link with
          | .error err => throw err
          | .ok code =>
            have ok := assembleExcept_ok asm
            return ⟨b, head, obj, code, ok, (assemble_length ok).trans size, fit, limit, safe⟩
        else throw ⟨[],.jumpWidthOverflow⟩
      else throw ⟨[],.invalidEntry⟩
    else throw ⟨[],.runtimeSize⟩
  else throw ⟨[],.runtimeSize⟩

end SonatinaExamples.Stele.Constructor
