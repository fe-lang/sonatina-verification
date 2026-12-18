import Sonatina.Sequent.Verify
import Sonatina.Resources.HeapMachine
import Backend.Evm.EvmMachine

/-! # ERC-20 transfer

The successful branches pass unit to a common event continuation. This
continuation captures sender, recipient and amount. No writes happen before
both balance checks succeed. A self-transfer checks the available balance,
leaves storage untouched and takes the same event continuation.
-/

set_option autoImplicit false
namespace Sonatina.Examples.Erc20
open Prelude Sequent Binding

abbrev W : Ty Unit := .base ()
abbrev Bit : Ty Unit := .sum .one .one
abbrev Pair : Ty Unit := .tensor W W
abbrev EventArgs := Ty.tensor W (.tensor W (.tensor W Pair))
abbrev Done : Ctx Unit := [W]
abbrev Notify : Ctx Unit := [.one]
abbrev notifyIn : Thin Notify [.one,W] := .keep (.skip .nil)

def selector : Nat := 0xa9059cbb
def topic : Nat := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef

inductive Pure : Ty Unit → Ty Unit → Type where
  | literal (x : Nat) : Pure .one W
  | eq : Pure Pair Bit
  | lt : Pure Pair Bit
  | sub : Pure Pair W
  | add : Pure Pair W
  | div : Pure Pair W

inductive Op : Ty Unit → Ty Unit → Type where
  | size : Op .one W
  | callvalue : Op .one W
  | caller : Op .one W
  | wordAt : Op W W
  | slot : Op W W
  | load : Op W W
  | store : Op Pair .one
  | log3 : Op EventArgs .one
  | revert : Op .one .zero

abbrev L : Sig := ⟨Unit,Pure,Op⟩
abbrev V : Unit → Type := fun _ => Nat

def flag (b : Bool) : Val V Bit := if b then .inr () else .inl ()

def ops : PureOp L V
  | _,_, .literal n, _ => wrap256 n
  | _,_, .eq, (x,y) => flag (decide (wrap256 x = wrap256 y))
  | _,_, .lt, (x,y) => flag (decide (wrap256 x < wrap256 y))
  | _,_, .sub, (x,y) => wrap256 (wordMod + wrap256 x - wrap256 y)
  | _,_, .add, (x,y) => wrap256 (Nat.add x y)
  | _,_, .div, (x,y) => wrap256 x / wrap256 y

def lit (n : Nat) : Producer L W [] := .const (.literal n)
def duo : Producer L Pair [W,W] := .pair .var (.left (.right .nil)) .var

def reject : Consumer L .one [] [] := .drop (.perform .revert .unit .nil .absurd)
def notify : Command L [] Notify := .cut .unit .nil .covar

/-- (credited balance, recipient slot, sender balance, sender slot, amount). -/
def writes : Command L [W,W,W,W,W] Notify :=
  .perform .store (.pair .var (.right (.left (.right .nil))) (.prim .sub duo))
    (.right (.right (.left (.left (.left .nil)))))
    (.drop (.perform .store (.pair .var (.right (.left .nil)) .var)
      (.left (.left .nil)) (.drop notify)))

/-- Reject a wrapped sum below the original recipient balance. -/
def credit : Command L [W,W,W,W,W] Notify :=
  .cut (.prim .add duo) (.both (.right (.right (.right (.both .nil)))))
    (.muTilde (.cut (.prim .lt duo) (.both (.left (.right (.right (.right (.right .nil))))))
      (.caseSum (.drop writes) (.left (.left (.left (.left (.left .nil))))) (.left .nil) reject)))

def recipient : Command L [W,W,W,W] Notify :=
  .perform .slot .var (.right (.right (.left (.right .nil))))
    (.muTilde (.perform .load .var (.both (.right (.right (.right .nil)))) (.muTilde credit)))

/-- (sender balance, sender slot, sender, recipient, amount). -/
def debit : Command L [W,W,W,W,W] Notify :=
  .cut (.prim .lt duo) (.both (.right (.right (.right (.both .nil)))))
    (.caseSum (.drop (.cut (.prim .eq duo)
      (.right (.right (.left (.both (.right .nil)))))
      (.caseSum (.drop recipient) (.left (.left (.left (.left .nil)))) (.both .nil) (.drop notify))))
      (.left (.left (.left (.left (.left .nil))))) (.left .nil) reject)

def balances : Command L [W,W,W] Notify :=
  .perform .slot .var (.both (.right (.right .nil)))
    (.muTilde (.perform .load .var (.both (.right (.right (.right .nil)))) (.muTilde debit)))

/-- LOG3 uses a fixed 32-byte payload in the first scratch word. -/
def emitOnly : Command L [W,W,W] Done :=
  .perform .log3
    (.pair .var (.right (.right (.left .nil)))
      (.pair (lit 0) (.right (.right .nil)) (.pair (lit topic) (.right (.right .nil)) duo)))
    (.left (.left (.left .nil)))
    (.drop (.cut (lit 1) .nil .covar))

def event : Consumer L .one [W,W,W] Done := .drop emitOnly

def commit : Command L [W,W] Done :=
  .perform .caller .unit (.right (.right .nil)) (.muTilde
    (.join balances (.both (.both (.both .nil))) (.right .nil) event))

def below (n : Nat) : Producer L Bit [W] := .prim .lt (.pair .var (.left .nil) (lit n))

def body : Command L [] Done :=
  .perform .wordAt (lit 36) .nil (.muTilde
    (.perform .wordAt (lit 4) (.right .nil) (.muTilde
      (.cut (below (2^160)) (.both (.right .nil))
        (.caseSum reject (.right (.right .nil)) (.right .nil) (.drop commit))))))

def dispatch : Producer L Bit [W] :=
  .prim .eq (.pair (.prim .div (.pair .var (.left .nil) (lit (2^224)))) (.left .nil) (lit selector))

def bySelector : Command L [] Done :=
  .perform .wordAt (lit 0) .nil (.muTilde
    (.cut dispatch (.left .nil) (.caseSum reject .nil (.right .nil) (.drop body))))

def nonpayable : Command L [] Done :=
  .perform .callvalue .unit .nil (.muTilde
    (.cut (.prim .eq (.pair .var (.left .nil) (lit 0))) (.left .nil)
      (.caseSum reject .nil (.right .nil) (.drop bySelector))))

def transfer : Command L [] Done :=
  .perform .size .unit .nil (.muTilde
    (.cut (below 68) (.left .nil) (.caseSum (.drop nonpayable) .nil (.left .nil) reject)))

abbrev Cells := Heap Nat Nat
/-- The exclusive token owns the two scratch words and the current log. -/
abbrev Token := CallData × List Log
abbrev R := Option Token × Cells
abbrev Stop := Unit ⊕ Unit

def slot (cd : CallData) (a : Nat) := wrap256 (cd.hash (beBytes 32 a ++ beBytes 32 0))
def sender (cd : CallData) := wrap256 cd.caller
def recipientId (cd : CallData) := wrap256 (cd.word 4)
def amount (cd : CallData) := wrap256 (cd.word 36)
def src (cd : CallData) := slot cd (sender cd)
def dst (cd : CallData) := slot cd (recipientId cd)
def eventLog (cd : CallData) : Log := ⟨[topic,sender cd,recipientId cd],beBytes 32 (amount cd)⟩

namespace Provider
open Container

inductive Field where | size | value | fromAddr | data (offset : Nat)

inductive Kind where | env | hash | heap | emit | abort

def parts : Kind → Container
  | .env => ⟨Field,fun _ => Nat⟩
  | .hash => ⟨Nat,fun _ => Nat⟩
  | .heap => Heap.container Nat Nat
  | .emit => ⟨Log,fun _ => PUnit⟩
  | .abort => ⟨Unit,fun _ => PEmpty⟩

def readEnv : Field → CallData → Nat
  | .size => fun cd => wrap256 cd.size
  | .value => fun cd => wrap256 cd.callvalue
  | .fromAddr => sender
  | .data i => fun cd => wrap256 (cd.word i)

def work {X : Type} (step : Token → X × Token) (s : R) : Stop ⊕ (X × R) :=
  match s.1 with
  | none => .inl (.inl ())
  | some t => .inr ((step t).1,some (step t).2,s.2)

def providers : (i : Kind) → Container.Machine (parts i) R Stop
  | .env => fun a => work (fun t => (readEnv a.1 t.1,t)) a.2
  | .hash => fun a => work (fun t => (slot t.1 a.1,t)) a.2
  | .heap => fun a => Sum.map Sum.inl (fun y => (y.1,a.2.1,y.2)) (Heap.machine (a.1,a.2.2))
  | .emit => fun a => work (fun t => (⟨⟩,t.1,List.append t.2 [a.1])) a.2
  | .abort => fun _ => .inl (.inr ())

def HasToken (s : R) := (t : Token) × PLift (s.1 = some t)

def workSpec {C : Container} (step : (a : C.Shape) → Token → C.Pos a × Token) :
    DepPoly (C.runtime R Stop) where
  Pre a := HasToken a.2
  Post a h
    | .inl _ => Empty
    | .inr (x,t) => PLift (x = (step a.1 h.1).1) × PLift (t.1 = some (step a.1 h.1).2)
      × PLift (t.2 = a.2.2)

def heapSpec : DepPoly ((Heap.container Nat Nat).runtime R Stop) where
  Pre a := Heap.spec.Pre (a.1,a.2.2)
  Post a h
    | .inl _ => Empty
    | .inr (x,t) => PLift (t.1 = a.2.1) × Heap.spec.Post (a.1,a.2.2) h (.inr (x,t.2))

def contracts : (i : Kind) → DepPoly ((parts i).runtime R Stop)
  | .env => workSpec (fun a t => (readEnv a t.1,t))
  | .hash => workSpec (fun a t => (slot t.1 a,t))
  | .heap => heapSpec
  | .emit => workSpec (fun a t => (⟨⟩,t.1,List.append t.2 [a]))
  | .abort => ⟨fun _ => PUnit,fun _ _ o => PLift (o = .inl (.inr ()))⟩

def workEvidence {C : Container} (step : (a : C.Shape) → Token → C.Pos a × Token) :
    Evidence ((workSpec (C := C) step).frame (fun _ => PUnit.{1}))
      (fun a => work (step a.1) a.2) := by
  rintro ⟨q,s⟩ @⟨l,f,⟨t,⟨tok⟩⟩,σ,_⟩
  have j : PRSA.Join l.1 f.1 s.1 := σ.1
  rw [tok] at j
  have free : f.1 = none := PMap.frameFree j (fun h => nomatch h)
  rw [free] at j
  change Framed _ f (work _ s)
  unfold work
  rw [← j.down.down]
  refine ⟨(some (step q t).2,l.2),⟨?_,σ.2⟩,⟨rfl⟩,⟨rfl⟩,⟨rfl⟩⟩
  change PRSA.Join (some _) f.1 (some _)
  rw [free]
  exact PRSA.Join.owned _

def heapEvidence : Evidence (heapSpec.frame (fun _ => PUnit.{1})) (providers .heap) := by
  rintro ⟨q,s⟩ @⟨l,f,pre,σ,_⟩
  have h := Heap.framed (fun _ => PUnit.{1}) (q,s.2) {px := pre,sep := σ.2,qx := ⟨⟩}
  change Framed _ f (Sum.map Sum.inl (fun y => (y.1,s.1,y.2)) (Heap.machine (q,s.2)))
  generalize Heap.machine (q,s.2) = out at h ⊢
  cases out with
  | inl e => exact (Heap.safe _ pre e h.down ()).elim
  | inr y => exact ⟨(l.1,h.1),⟨σ.1,h.2.1⟩,⟨rfl⟩,h.2.2⟩

def receipts : (i : Kind) → Evidence ((contracts i).frame (fun _ => PUnit.{1})) (providers i)
  | .env => workEvidence (C := parts .env) (fun a t => (readEnv a t.1,t))
  | .hash => workEvidence (C := parts .hash) (fun a t => (slot t.1 a,t))
  | .heap => heapEvidence
  | .emit => workEvidence (C := parts .emit) (fun a t => (⟨⟩,t.1,List.append t.2 [a]))
  | .abort => fun _ _ => ⟨⟨rfl⟩⟩

end Provider

open Container Provider

/-- Each operation routes to a provider of the appropriate response type. -/
structure Service (X : Type) where
  call : R → Stop ⊕ (X × R)
  pre : R → Type
  post : (s : R) → pre s → Stop ⊕ (X × R) → Type
  run : (s : R) → (h : PRSA.Star pre (fun _ => PUnit.{1}) s) →
    Framed (post h.left h.px) h.right (call s)

def service (q : (Container.sigma parts).Shape) : Service ((Container.sigma parts).Pos q) where
  call s := Container.Machine.copair providers (q,s)
  pre s := (DepPoly.sigmaRuntime contracts).Pre (q,s)
  post s := (DepPoly.sigmaRuntime contracts).Post (q,s)
  run s h := Evidence.copair (m := providers)
    (t := fun i => (contracts i).frame (fun _ => PUnit.{1})) receipts (q,s) h

def eventArg (x : Val V EventArgs) : Log :=
  ⟨[x.2.2.1,x.2.2.2.1,x.2.2.2.2],beBytes 32 x.1⟩

set_option backward.match.sparseCases false in
def route : (q : Request L.Base L.Eff V) → Service (Val V q.output)
  | ⟨.size,_⟩ => service ⟨.env,Field.size⟩
  | ⟨.callvalue,_⟩ => service ⟨.env,Field.value⟩
  | ⟨.caller,_⟩ => service ⟨.env,Field.fromAddr⟩
  | ⟨.wordAt,x⟩ => service ⟨.env,Field.data x⟩
  | ⟨.slot,x⟩ => service ⟨.hash,x⟩
  | ⟨.load,x⟩ => service ⟨.heap,Heap.Op.load (wrap256 x)⟩
  | ⟨.store,x⟩ => service ⟨.heap,Heap.Op.store (wrap256 x.1) (wrap256 x.2)⟩
  | ⟨.log3,x⟩ =>
    let emit := service ⟨.emit,eventArg x⟩
    { call := emit.call
      pre := fun s => PLift (x.2.1 = (0 : Nat)) × emit.pre s
      post := fun s h => emit.post s h.2
      run := fun s h => emit.run s {px := h.px.2,sep := h.sep,qx := h.qx} }
  | ⟨.revert,_⟩ => service ⟨.abort,()⟩

def machine : Container.Machine (Eff L.Base L.Eff V) R Stop := fun q => (route q.1).call q.2

def basic : DepPoly ((Eff L.Base L.Eff V).runtime R Stop) where
  Pre q := (route q.1).pre q.2
  Post q := (route q.1).post q.2

abbrev spec := basic.frame (fun _ => PUnit.{1})
def evidence : Evidence spec machine := fun q h => (route q.1).run q.2 h
abbrev model := ElgotModel.rel machine ops

end Sonatina.Examples.Erc20
