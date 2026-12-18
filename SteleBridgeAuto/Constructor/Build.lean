import SteleBridgeAuto.Constructor.Inputs
import SteleBridgeAuto.Constructor.Image
import SteleBridge.Relocation

/-! # Resolving the constructor's output tuple

Relocations are ordered by byte offset. A repeated immutable contributes
one copy for each occurrence, and unused declarations have no patch site.
-/

set_option autoImplicit false

namespace SteleBridge.Creation
open Frontend.Stele Frontend.Stele.Internal Frontend.Stele.Constructor
open Sonatina Sonatina.Sequent Sonatina.Typed.Lower
open Reasoning.Immutables Elab

def resultParam (imms : List Param) (slot : Nat × Nat × String) : Param :=
  let key := slot.2.2
  ⟨privateName key, ((imms.find? (·.name == key)).map Param.ty).getD .uint256⟩

def outputs (imms : List Param) (code : List Opcode) : List Param :=
  (Template.sites 0 code).map (resultParam imms)

def offsets (code : List Opcode) := (Template.sites 0 code).map Prod.fst

private theorem wordValue {ty n v} (r : Represents ty n v) :
    Stele.valueToWord v = some (Ethereum.UInt256.ofNat n) := by
  obtain ⟨lt,dec⟩ := r
  cases ty with
  | uint256 =>
    cases dec
    simp [Stele.valueToWord,EVM.wordOfInt,Int.not_lt.mpr (Int.natCast_nonneg n)]; rfl
  | bool =>
    rw [Decode.unpack] at dec
    split at dec
    · cases dec
      have casesN : n = 0 ∨ n = 1 := by omega
      rcases casesN with rfl|rfl <;> rfl
    · contradiction
  | address =>
    rw [Decode.unpack] at dec
    split at dec
    next small =>
      cases dec
      change some (Ethereum.UInt256.ofNat (n % 2^160)) = _
      rw [Nat.mod_eq_of_lt small]
    · contradiction

private theorem unpackField {imms site l x}
    (h : Field (resultParam imms site) l x) : x = (wordsOf l.imms site.2.2).toNat := by
  obtain ⟨v,look,rep⟩ := h
  change l.get? (privateName site.2.2) = _ at look
  rw [Data.private_get] at look
  rw [wordsOf_of_get look (wordValue rep)]
  exact (wrap256_of_lt rep.1).symm

private theorem encodeFrame (sites : List (Nat × Nat × String)) {imms l x}
    (h : Packed (sites.map (resultParam imms)) l x) :
    enc (frame (sites.map (resultParam imms))) x =
      sites.map (fun p => (wordsOf l.imms p.2.2).toNat) := by
  induction sites with
  | nil => rfl
  | cons p sites ih =>
    cases sites with
    | nil => exact congrArg (fun n => [n]) (unpackField h)
    | cons q sites =>
      change Field (resultParam imms p) l x.1 ∧ Packed ((q::sites).map (resultParam imms)) l x.2 at h
      exact congrArg₂ List.cons (unpackField h.1) (ih h.2)

theorem publishes {imms code l x}
    (h : Packed (outputs imms code) l x) :
    ∃ words : List (Nat × Ethereum.UInt256), offsets code = words.map Prod.fst ∧
      enc (frame (outputs imms code)) x = words.map (fun p => p.2.toNat) ∧
      Reasoning.Theory.writeCascade (Template.image code) words = runtimeCodeOf code l.imms := by
  refine ⟨(Template.relocations code).writes (wordsOf l.imms),?_,?_,?_⟩
  · simp [Reasoning.Immutables.Layout.writes,Template.relocations,offsets,List.map_map,Function.comp_def]
  · simpa [Reasoning.Immutables.Layout.writes,Template.relocations,outputs,List.map_map,Function.comp_def]
      using encodeFrame (Template.sites 0 code) h
  · exact Template.deployed code l.imms (CallData.basic 0 0 [] (fun _ => 0))

end SteleBridge.Creation

/-! ## Runtime and initializer compilation

Each phase runs once, with a single shared table of selectors, storage
slots and immutable names. The final image ends at the runtime template.
Constructor arguments are supplied by the deployment ABI.
-/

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

/-- The elaborated constructor and the concrete linked image it publishes. -/
structure PreparedCtor where
  src : ExtendedDecl
  params : List Param
  body : List Stmt
  code : List Opcode
  program : Term src params body code
  image : Image program (Template.image code).size (offsets code)

def PreparedCtor.output (p : PreparedCtor) : Output :=
  ⟨p.image.ops,p.code,p.image.object.link.maxStack⟩

private def finish (src : ExtendedDecl) (ps : List Param) (body : List Stmt) (code : List Opcode)
    (info : Template.Summary) : Except String Output :=
  match elaborate (decl src ps body) (info.patches.map (resultParam src.immutables)) with
  | .error _ => .error "constructor scope or type error"
  | .ok d =>
    if Grants.safe true true d.term && normalOnly d then
      match assembleImage d info.size (info.patches.map Prod.fst) with
      | .error _ => .error "constructor layout, assembly or size limit"
      | .ok img => .ok ⟨img.ops,code,img.object.link.maxStack⟩
    else .error "unsupported constructor exit or access"

def declared (c : Stele.ContractDecl) (info : Template.Summary) : Bool :=
  info.patches.all fun p => c.immutables.any fun d => d.name == p.2.2

private def link (src : ExtendedDecl) (c : Stele.ContractDecl) (code : List Opcode)
    (info : Template.Summary) : Except String Output := do
  let ps ← c.ctor.params.mapM readParam
  if ps.all (fun p => !secret p.name) && declared c info then
    let body ← Ingest.blockIn (context src) c.ctor.body
    Admission.statementsIn (context src) body
    finish src ps body code info
  else throw "reserved constructor parameter or undeclared relocation"

/-- Link the initializer against a separately checked runtime. -/
def buildWith (layout : Layout) (c : Stele.ContractDecl) (r : Template.Ready) :
    Except String Output :=
  (Ingest.extended layout c).bind fun src => link src c r.code r.info

def build (layout : Layout) (c : Stele.ContractDecl) : Except String Output := do
  let src ← Ingest.extended layout c
  let runtime ← prepare src
  link src c runtime.code (Template.summary runtime.code)

variable {layout : Layout} {c : Stele.ContractDecl} {o : Output}

theorem buildWith_eq (r : Template.Ready) (ok : compile layout c = .ok r.code) :
    buildWith layout c r = build layout c := by
  have checked := r.link
  unfold buildWith build
  unfold compile compileWith at ok
  cases h : Ingest.extended layout c <;> rw [h] at ok
  · contradiction
  rename_i src
  change (prepare src).map _ = _ at ok
  change _ = (prepare src).bind _
  cases h : prepare src <;> rw [h] at ok
  · contradiction
  rename_i a
  have eq : a.code = r.code := Except.ok.inj ok
  rw [← eq] at checked ⊢
  rw [← checked]
  rfl

/-- Compilation evidence shared by all deployment calls of an image. -/
structure PreparedCtor.Valid (p : PreparedCtor) (layout : Layout) (c : Stele.ContractDecl) : Prop where
  ing : Ingest.extended layout c = .ok p.src
  adm : admitExtended p.src = .ok ()
  params : c.ctor.params.mapM readParam = .ok p.params
  publicParams : p.params.all (fun q => !secret q.name)
  parsed : Ingest.blockIn (context p.src) c.ctor.body = .ok p.body
  safe : Admission.statementsIn (context p.src) p.body = .ok ()
  el : elaborate (decl p.src p.params p.body) (outputs p.src.immutables p.code) = .ok p.program
  grants : Grants.safe true true p.program.term
  normal : normalOnly p.program

theorem build_ok (ok : build layout c = .ok o) :
    ∃ p : PreparedCtor, p.Valid layout c ∧ compile layout c = .ok p.code ∧
      declared c (Template.summary p.code) ∧ o = p.output := by
  unfold build at ok
  obtain ⟨src,ing,ok⟩ := Ingest.bind_ok ok
  obtain ⟨a,prep,ok⟩ := Ingest.bind_ok ok
  unfold link at ok
  obtain ⟨ps,parsed,ok⟩ := Ingest.bind_ok ok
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
        obtain ⟨publicNames,sites⟩ := (Bool.and_eq_true _ _ |>.mp pub)
        exact ⟨⟨src,ps,body,a.code,d,img⟩,
          ⟨ing,good,parsed,publicNames,parsedBody,adm,el,
            (Bool.and_eq_true _ _ |>.mp safe).1,(Bool.and_eq_true _ _ |>.mp safe).2⟩,
          rc,sites,rfl⟩
    · contradiction
  · contradiction

end Creation

def compileContract (layout : Layout) (c : Stele.ContractDecl) : Except String ByteArray :=
  (Creation.build layout c).map Creation.Output.initcode

end SteleBridge
