import SteleBridgeAuto.Constructor.Outputs

/-! # Runtime and initializer compilation

Each phase runs once, with a single shared table of selectors, storage
slots and immutable names. The final image ends at the runtime template.
Constructor arguments are supplied by the deployment ABI.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
namespace Creation

open Frontend.Stele Frontend.Stele.Constructor
open Sonatina Sonatina.Sequent SonatinaExamples.Stele.Constructor

structure Output where
  head : List Opcode
  runtime : List Opcode
  peak : Nat

def Output.initcode (a : Output) : ByteArray :=
  ⟨(encode a.head ++ encode a.runtime).toArray⟩

def context (src : ExtendedDecl) : Ingest.Bindings := { bindings src with ctor := true }

def decl (src : ExtendedDecl) (ps : List Param) (body : List Stmt) : Decl :=
  ⟨ps,src.immutables.map privatize,src.storage,body⟩

abbrev Term (src : ExtendedDecl) (ps : List Param) (body : List Stmt) (code : List Opcode) :=
  Constructor.Term (decl src ps body) (outputs src.immutables code)

/-- The auxiliary exit exists only to keep constructor bodies compatible
with the ordinary block elaborator. Reject any use of that exit. -/
def normalOnly {d : Decl} {outs : List Param} (program : Constructor.Term d outs) : Bool :=
  (noHead machine ops (program.term.route (Route.swapHead _ _ []))).isSome

theorem normalOnly_ok {d : Decl} {outs : List Param} {program : Constructor.Term d outs}
    (h : normalOnly program) {ρ s y t}
    (path : program.term.eval (ElgotModel.rel machine ops) ρ s (.inr (.inr (.inl y),t))) :
    False := by
  obtain ⟨ok,_⟩ := Option.isSome_iff_exists.mp h
  have eq := program.term.evalRoute (LawfulElgotModel.rel machine ops) (Route.swapHead _ _ []) ρ
    s (.inr (.inl y,t))
  have other := eq.mpr ⟨⟨.inr (.inr (.inl y),t),path,⟨⟨rfl⟩⟩⟩⟩
  exact ok.down (Classical.choice other)

def output {src ps body code} {d : Term src ps body code}
    (img : Image d (Template.image code).size (offsets code)) : Output :=
  ⟨img.ops,code,img.object.link.maxStack⟩

def finish (src : ExtendedDecl) (ps : List Param) (body : List Stmt) (code : List Opcode) :
    Except String Output :=
  match elaborate (decl src ps body) (outputs src.immutables code) with
  | .error _ => .error "constructor scope or type error"
  | .ok d =>
    if Grants.safe true true d.term && normalOnly d then
      match assembleImage d (Template.image code).size (offsets code) with
      | .error _ => .error "constructor layout, assembly or size limit"
      | .ok img => .ok (output (src := src) (ps := ps) (body := body) (code := code) img)
    else .error "unsupported constructor exit or access"

def declared (c : Stele.ContractDecl) (code : List Opcode) : Bool :=
  (Template.sites 0 code).all fun p => c.immutables.any fun d => d.name == p.2.2

def build (layout : Layout) (c : Stele.ContractDecl) : Except String Output := do
  let src ← Ingest.extended layout c
  let runtime ← prepare src
  let ps ← c.ctor.params.mapM readParam
  if ps.all (fun p => !secret p.name) && declared c runtime.code then
    let body ← Ingest.blockIn (context src) c.ctor.body
    Admission.statementsIn (context src) body
    finish src ps body runtime.code
  else throw "reserved constructor parameter or undeclared relocation"

variable {layout : Layout} {c : Stele.ContractDecl} {o : Output}

theorem build_ok (ok : build layout c = .ok o) :
    ∃ (src : ExtendedDecl) (ps : List Param) (body : List Stmt) (code : List Opcode)
      (d : Term src ps body code) (img : Image d (Template.image code).size (offsets code)),
    Ingest.extended layout c = .ok src ∧
    admitExtended src = .ok () ∧ compile layout c = .ok code ∧
    c.ctor.params.mapM readParam = .ok ps ∧ ps.all (fun p => !secret p.name) ∧ declared c code ∧
    Ingest.blockIn (context src) c.ctor.body = .ok body ∧
    Admission.statementsIn (context src) body = .ok () ∧
    elaborate (decl src ps body) (outputs src.immutables code) = .ok d ∧
    Grants.safe true true d.term ∧ normalOnly d ∧
    o = output (src := src) (ps := ps) (body := body) (code := code) img := by
  unfold build at ok
  obtain ⟨src,ing,ok⟩ := Ingest.bind_ok ok
  obtain ⟨a,prep,ok⟩ := Ingest.bind_ok ok
  obtain ⟨ps,parsed,ok⟩ := Ingest.bind_ok ok
  dsimp only at ok
  split at ok
  · rename_i pub
    obtain ⟨body,parsedBody,ok⟩ := Ingest.bind_ok ok
    obtain ⟨⟨⟩,adm,ok⟩ := Ingest.bind_ok ok
    have rc : compile layout c = .ok a.code := by
      unfold compile compileWith
      rw [ing]
      change (prepare src).map _ = _
      rw [prep]
      rfl
    have good : admitExtended src = .ok () := by
      unfold prepare at prep
      cases e : admitExtended src <;> rw [e] at prep
      · contradiction
    unfold finish at ok
    split at ok
    · contradiction
    rename_i d el
    split at ok
    · rename_i safe
      split at ok
      · contradiction
      next img _ =>
        cases ok
        exact ⟨src,ps,body,a.code,d,img,ing,good,rc,parsed,(Bool.and_eq_true _ _ |>.mp pub).1,
          (Bool.and_eq_true _ _ |>.mp pub).2,parsedBody,adm,el,
          (Bool.and_eq_true _ _ |>.mp safe).1,(Bool.and_eq_true _ _ |>.mp safe).2,rfl⟩
    · contradiction
  · contradiction

end Creation

def compileContract (layout : Layout) (c : Stele.ContractDecl) : Except String ByteArray :=
  (Creation.build layout c).map Creation.Output.initcode

end SteleBridge
