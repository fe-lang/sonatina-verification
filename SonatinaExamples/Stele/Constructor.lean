import Frontend.Stele.Constructor
import SonatinaExamples.Stele.Link

/-! # Open constructor linking

The argument loader and the deployment exit depend on the enclosing
image, unlike a calldata-only input and a scalar return. The sequent
compiler sees the constructor as an ordinary open block. Its first exit
is linked to code which copies the template, patches the returned words,
and publishes the result. Only the loader and publisher need relocation.
-/

set_option autoImplicit false
set_option genInjectivity false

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

def exitBlock (head len : Nat) (sites : List Nat) : Lower.Block sites.length :=
  ⟨[], none, publish head len sites, none⟩

variable {decl : Decl} {outs : List Param}

abbrev Body (d : Constructor.Term decl outs) :=
  Lowered.{0,0,0,0,0,0} rt ops (.push [] (.last mixedReturn)) d.term

def body (d : Constructor.Term decl outs) : Checked (Body d) :=
  (command [] pureCode effects short (.push [] (.last mixedReturn)) d.term true
    fun x => .done (.ok x)).run

structure Object (d : Constructor.Term decl outs) (b : Body d) (head len : Nat)
    (sites : List Nat) where
  code : Fragment (ctxWidth d.supp) none ⟨[],[]⟩
  gas : Option Nat
  links : Links b.block (exitBlock head len sites) ⟨[],none,code,gas⟩

def attach {d : Constructor.Term decl outs} (b : Body d) (head len : Nat) (sites : List Nat) :
    Option (Object d b head len sites) := by
  refine (connect b.block (exitBlock head len sites)).bind ?_
  rintro ⟨⟨live,fall,k,gas⟩,link⟩
  cases live with
  | cons => exact none
  | nil =>
    cases fall with
    | some => exact none
    | none => exact some ⟨k,gas,link⟩

def Object.link {d : Constructor.Term decl outs} {b : Body d} {head len : Nat} {sites : List Nat}
    (o : Object d b head len sites) : Fragment 0 none ⟨[],[]⟩ :=
  .before (loader (head + len) decl.inputs d.thin) o.code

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
def assembleImage (d : Constructor.Term decl outs) (len : Nat) (sites : List Nat) :
    Checked (Image d len sites) := do
  let b ← body d
  let draft ← checked [] .exitHeightMismatch (attach b 0 len sites)
  let head := draft.link.byteSize
  if fit : head + len + 32 * decl.params.length ≤ 49152 then
    if limit : len ≤ 24576 then
      if safe : sites.all (fun p => decide (p+32 ≤ len)) then
        let obj ← checked [] .exitHeightMismatch (attach b head len sites)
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
