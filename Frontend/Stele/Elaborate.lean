import Frontend.Stele.Syntax
import Frontend.Stele.Leaf
import Sonatina.Frontend

/-! # Scalar runtime elaboration

Each local carries its source type alongside a single word occurrence.
Expression continuations receive the weakening induced by effect replies.
Comparisons stay as sums until materialization in a local, storage or ABI
slot. Control flow threads only rebound locals through loop and join ports. -/

set_option autoImplicit false
namespace Frontend.Stele
open Sonatina.Frontend Sonatina.Binding Prelude

/- Implementation of the scalar elaborator. The source simulation uses these
definitions to reason about open blocks before the dispatcher closes them. -/
namespace Internal

abbrev Ctx := Sonatina.Sequent.Ctx Unit
abbrev P := TProd L W
abbrev B := TProd L Bit
abbrev C := TCmd L
abbrev Checked := Except SteleError

structure Var where
  name : BindingName
  ty : Ty

def Var.ofLocal (p : Param) : Var := ⟨.localVar p.name, p.ty⟩
def Var.ofImm (p : Param) : Var := ⟨.immutable p.name, p.ty⟩

abbrev Locals (Γ : Ctx) := List (Var × Elem W Γ)
abbrev Slots := List StorageDecl

variable {Γ Δ Γ₁ : Ctx}

def findVar (s : Locals Γ) (x : BindingName) : Checked (Var × Elem W Γ) :=
  match s.find? (fun b => b.1.name == x) with
  | some v => .ok v
  | none => match x with
    | .localVar n => .error (.unknownLocal n)
    | .immutable n => .error (.unknownSlot n)

def shift (i : Thin Γ Γ₁) (s : Locals Γ) : Locals Γ₁ :=
  s.map fun (p,x) => (p,i.embed x)

def pushVar (v : Var) (s : Locals Γ) : Locals (W :: Γ) :=
  (v,.here) :: shift (.skip (Thin.id Γ)) (s.filter fun x => x.1.name != v.name)

def slot (slots : Slots) (x : String) : Checked StorageDecl :=
  match slots.find? (fun b => b.name == x) with
  | some v => .ok v
  | none => .error (.unknownSlot x)

def scalarSlot (slots : Slots) (x : String) : Checked StorageDecl := do
  let v ← slot slots x
  if v.keys.isEmpty then return v
  throw (.unsupported "missing mapping key")

/-- The indexed form cannot bypass a scalar's Boolean or address decoder. -/
def mappingSlot (slots : Slots) (x : String) : Checked StorageDecl := do
  let v ← slot slots x
  if v.keys.isEmpty then throw (.unsupported "scalar cannot be indexed")
  return v

def check (t a : Ty) : Checked Unit :=
  if t = a then .ok () else .error (.expected t a)

def lit : Nat → P Γ
  | 0 => const .zero
  | 1 => const .one
  | n => const (.literal n)

def fail : C Γ Δ := perform (.inr (.inr .revert)) unit absurd

def enforce (p : B Γ) (d : C Γ Δ) := branch p d fail

/-- `inv` records whether true is represented by the left branch. -/
inductive Value (Γ : Ctx) where
  | word (ty : Ty) (p : P Γ)
  | test (inv : Bool) (p : B Γ)

def Value.guard : Value Γ → Checked (Bool × B Γ)
  | .test inv p => .ok (inv,p)
  | .word t p => do check .bool t; return (true,prim .iszero p)

def choose (b : Bool × B Γ) (yes no : C Γ Δ) : C Γ Δ :=
  match b.1 with
  | false => branch b.2 yes no
  | true => branch b.2 no yes

abbrev Next (Γ Δ : Ctx) := ∀ {Γ₁ : Ctx}, Thin Γ Γ₁ → Value Γ₁ → Checked (C Γ₁ Δ)
abbrev Eval := ∀ {Γ Δ : Ctx}, Locals Γ → Next Γ Δ → Checked (C Γ Δ)

def asWord (v : Value Γ)
    (k : ∀ {Γ₁ : Ctx}, Thin Γ Γ₁ → Ty → P Γ₁ → Checked (C Γ₁ Δ)) : Checked (C Γ Δ) :=
  match v with
  | .word t p => k (.id _) t p
  | .test inv b => do
    let body ← k (.skip (.id _)) .bool (var .here)
    return join (choose (inv,b) (returnVal (lit 1)) (returnVal (lit 0)))
      (Sonatina.Frontend.bind body)

def asCond (e : Eval) (s : Locals Γ)
    (k : ∀ {Γ₁ : Ctx}, Thin Γ Γ₁ → Bool × B Γ₁ → Checked (C Γ₁ Δ)) : Checked (C Γ Δ) :=
  e s fun i x => do k i (← x.guard)

set_option backward.match.sparseCases false in
def binary (op : BinaryOp) (checked : Bool) (t u : Ty) (a b : P Γ) (k : Next Γ Δ) :
    Checked (C Γ Δ) := do
  check t u
  let arg := pair a b
  let emit := fun p => @k Γ (.id _) (.word .uint256 p)
  let test := fun inv p => @k Γ (.id _) (.test inv p)
  match op with
  | .eq => test false (prim .eq arg)
  | .ne => test true (prim .eq arg)
  | .and | .or => throw (.unsupported "strict Boolean operation")
  | .lt | .le | .gt | .ge =>
    if t = .bool then throw (.unsupported "ordered Boolean comparison")
    match op with
    | .lt => test false (prim .lt arg)
    | .le => test true (prim .gt arg)
    | .gt => test false (prim .gt arg)
    | _ => test true (prim .lt arg)
  | _ =>
    check .uint256 t
    match op with
    | .div => return branch (prim .iszero b) fail (← emit (prim .div arg))
    | .mod => return branch (prim .iszero b) fail (← emit (prim .mod arg))
    | .sub =>
      let d ← emit (prim .sub arg)
      return if checked then branch (prim .lt arg) fail d else d
    | .add =>
      let sum := prim (L := L) .add arg
      let d ← emit sum
      return if checked then branch (prim .lt (pair sum a)) fail d else d
    | .mul =>
      let prod := prim (L := L) .mul arg
      let d ← emit prod
      -- A zero divisor suffices for a zero product. Both accepted edges
      -- send unit to a single continuation to avoid copying its body.
      let safe := prim (L := L) .eq (pair (prim .div (pair prod b)) a)
      let pass : C Γ (.one :: Δ) := returnVal unit
      let guard := branch (L := L) (prim .iszero b) pass (enforce safe pass)
      return if checked then join guard (drop d) else d
    | _ => throw (.unsupported "binary operator")

def strictOp (op : BinaryOp) (checked : Bool) (x y : Eval) : Eval :=
  fun s k => x s fun i a => asWord a fun j t l =>
    let ij := i.comp j
    y (shift ij s) fun m b => asWord b fun n u r =>
      let mn := m.comp n
      binary op checked t u (rename mn l) r fun p => k ((ij.comp mn).comp p)

/-- The right operand is evaluated only on the non-short-circuiting edge. -/
def shortCircuit (isOr : Bool) (x y : Eval) : Eval :=
  fun s k => asCond x s fun i g => do
    let rhs ← asCond (Δ := W :: _) y (shift i s) fun _ c =>
      .ok (choose c (returnVal (lit 1)) (returnVal (lit 0)))
    let tail ← k (.skip i) (.word .bool (var .here))
    let d := if isOr then choose g (returnVal (lit 1)) rhs else choose g rhs (returnVal (lit 0))
    return join d (Sonatina.Frontend.bind tail)

def decoded (t : Ty) (d : C (W :: Γ) Δ) : C (W :: Γ) Δ :=
  match t with
  | .uint256 => d
  | .bool => enforce (prim .lt (pair (var .here) (lit 2))) d
  | .address => enforce (prim .lt (pair (var .here) (lit (2^160)))) d

def request (op : L.Eff .one W) (ty : Ty) : Eval :=
  fun {_ _} _ k => do return call op unit (decoded ty (← k (.skip (.id _)) (.word ty (var .here))))

/-- A checked affine expression with positive literal multiplier admits
one bound on the input. The constants are evaluated as naturals. -/
def affine (x : Eval) (a b : Nat) : Eval :=
  fun s k => x s fun i v => asWord v fun j t p => do
    check .uint256 t
    let limit := (Sonatina.wordMod - 1 - b) / a + 1
    let r := prim (L := L) .add (pair (prim .mul (pair p (lit a))) (lit b))
    let d ← k (i.comp j) (.word .uint256 r)
    return if b ≥ Sonatina.wordMod then fail else
      if a == 0 || limit == Sonatina.wordMod then d else
        enforce (prim .lt (pair p (lit limit))) d

set_option backward.match.sparseCases false in
def scalarLeaf : Expr → Bool
  | .intLit n => decide (n < Sonatina.wordMod)
  | .var _ | .env _ | .storage _ | .mapped .. | .inRange _ _ | .extra .. => true
  | _ => false

set_option backward.match.sparseCases false in
/-- Stele's range check observes the final mathematical integer. Testing
every intermediate word would be wrong if a later operator could bring
an overflowed value back into range. Admit scalar operands, explicit inner
checks, and the nonnegative affine form with a single exact bound. -/
def checkable : Expr → Bool
  | .binary .add (.binary .mul x (.intLit _)) (.intLit _) => scalarLeaf x
  | .binary _ a b => scalarLeaf a && scalarLeaf b
  | _ => true

abbrev KeyCont (Γ Δ : Ctx) := ∀ {Γ₁ : Ctx}, Thin Γ Γ₁ → P Γ₁ → Checked (C Γ₁ Δ)

def castWord (t : Ty) (x : Eval) : Eval :=
  fun s k => x s fun i v => asWord v fun j u p => do
    if t = u then k (i.comp j) (.word t p)
    else if t = .address && u = .uint256 then
      k (i.comp j) (.word .address (prim .mod (pair p (lit (2^160)))))
    else if t = .uint256 && u = .address then k (i.comp j) (.word .uint256 p)
    else throw (.expected t u)

set_option backward.match.sparseCases false in
def math (op : Arithmetic) (x y : Eval) : Eval :=
  fun s k => x s fun i v => asWord v fun j t a => do
    check .uint256 t
    let ij := i.comp j
    y (shift ij s) fun m w => asWord w fun n u b => do
      check .uint256 u
      let mn := m.comp n
      let l := rename mn a
      let arg := match op with
        | .shl | .shr | .sar => pair b l
        | _ => pair l b
      let d ← k (.skip (ij.comp mn)) (.word .uint256 (var .here))
      let r := call (L := L) (.inr (.inr (.extra (.binary op)))) arg d
      return match op with
      | .sdiv | .srem => branch (prim .iszero b) fail r
      | _ => r

set_option backward.match.sparseCases false in
def addressField : Field → Ty
  | .this | .origin | .coinbase => .address
  | _ => .uint256

def bitStep (o : Arithmetic) (a b : P Γ) (body : C (W :: Γ) Δ) : C Γ Δ :=
  call (.inr (.inr (.extra (.binary o)))) (pair a b) body

/-- Canonicalize a storage word. Boolean fields are true for every nonzero bit pattern. -/
def canonical (ty : Ty) (k : C (W :: Γ) Δ) : C (W :: Γ) Δ :=
  match ty with
  | .uint256 => k
  | .address => letBind (prim .mod (pair (var .here) (lit (2^160))))
      (renameInputs (.keep (.skip (.id _))) k)
  | .bool => join (branch (prim .iszero (var .here)) (returnVal (lit 0)) (returnVal (lit 1)))
      (Sonatina.Frontend.bind (renameInputs (.keep (.skip (.id _))) k))

def unpackSlot (entry : StorageDecl) (k : C (W :: Γ) Δ) : C (W :: Γ) Δ :=
  let body := canonical entry.ty k
  if entry.range.whole then body else
    bitStep .shr (lit entry.range.shift) (var .here) <|
    bitStep .bitAnd (var .here) (lit entry.range.mask) <|
      renameInputs (.keep (.skip (.skip (.id _)))) body

/-- The clear mask is a compile-time constant. Preserve the exact ordinary
word store for a full-width slot, with no extra read or bit operations. -/
def putSlot (load : L.Eff W W) (store : L.Eff Pair .one) (s : Slice)
    (key value : P Γ) (k : C Γ Δ) : C Γ Δ :=
  if s.whole then perform store (pair key value) (drop k) else
    let clear := Sonatina.wordMod - 1 - (s.mask <<< s.shift)
    let skip := Thin.skip (x := W) (Thin.id Γ)
    let far := Thin.skip (x := W) (.skip (x := W) (.skip (x := W) (.skip (x := W) skip)))
    call load key <|
    bitStep .bitAnd (var .here) (lit clear) <|
    bitStep .bitAnd (rename (.skip skip) value) (lit s.mask) <|
    bitStep .shl (lit s.shift) (var .here) <|
    bitStep .bitOr (var (.there (.there .here))) (var .here) <|
      perform store (pair (rename far key) (var .here)) (drop (renameInputs far k))

set_option backward.match.sparseCases false in
mutual
def expr (slots : Tables) : Expr → Bool → Eval
  | .intLit n, checked => fun _ k => do
    if checked && decide (n ≥ Sonatina.wordMod) then return fail
    k (.id _) (.word .uint256 (lit n))
  | .boolLit b, _ => fun _ k => k (.id _) (.word .bool (lit (if b then 1 else 0)))
  | .var x, _ => fun s k => do
    let v ← findVar s (.localVar x)
    k (.id _) (.word v.1.ty (var v.2))
  | .env .callvalue, _ => request (.inl .callvalue) .uint256
  | .env .caller, _ => request (.inl .caller) .address
  | .storage x, _ => fun _ k => do
    let v ← scalarSlot slots.storage x
    return call (.inr (.inl .load)) (lit v.slot)
      (unpackSlot v (← k (.skip (.id _)) (.word v.ty (var .here))))
  | .mapped name keys, _ => fun s k => do
    let v ← mappingSlot slots.storage name
    resolve slots keys v.keys s (lit v.slot) fun i a => do
      return call (.inr (.inl .load)) a (unpackSlot v (← k (.skip i) (.word v.ty (var .here))))
  | .unary .not x, _ => fun s k =>
    asCond (expr slots x false) s fun i b => k i (.test (!b.1) b.2)
  | .binary .and x y, _ => shortCircuit false (expr slots x false) (expr slots y false)
  | .binary .or x y, _ => shortCircuit true (expr slots x false) (expr slots y false)
  | .binary .add (.binary .mul x (.intLit a)) (.intLit b), true =>
    affine (expr slots x true) a b
  | .binary op x y, checked => strictOp op checked (expr slots x checked) (expr slots y checked)
  | .inRange .uint256 x, _ => fun s k =>
    match checkable x with
    | false => .error (.unsupported "unbounded intermediate in checked expression")
    | true => expr slots x true s fun i v => asWord v fun j t p => do
        check .uint256 t
        k (i.comp j) (.word t p)
  | .inRange _ _, _ => fun _ _ => .error (.unsupported "non-uint256 range check")

  | .extra (.env f) .nil, _ => request (.inr (.inr (.extra (.env f)))) (addressField f)
  | .extra (.ctorLocal name) .nil, _ => fun s k => do
    let v ← findVar s (.immutable name)
    k (.id _) (.word v.1.ty (var v.2))
  | .extra (.immutable name) .nil, _ => fun s k => do
    if slots.ctor then throw (.unsupported "runtime immutable reference in constructor")
    let some d := slots.immutables.find? (·.name == name) | throw (.unknownSlot name)
    request (.inr (.inr (.extra (.immutable d.name)))) d.ty s k
  | .extra (.cast t) (.cons x .nil), _ => castWord t (expr slots x false)
  | .extra (.query q) (.cons x .nil), _ => fun s k =>
    expr slots x false s fun i v => asWord v fun j t p => do
      check q.input t
      return call (.inr (.inr (.extra (.query q)))) p
        (← k (.skip (i.comp j)) (.word .uint256 (var .here)))
  | .extra .bitNot (.cons x .nil), _ => fun s k =>
    expr slots x false s fun i v => asWord v fun j t p => do
      check .uint256 t
      return call (.inr (.inr (.extra .bitNot))) p
        (← k (.skip (i.comp j)) (.word .uint256 (var .here)))
  | .extra (.binary op) (.cons x (.cons y .nil)), _ =>
    math op (expr slots x false) (expr slots y false)
  | .extra (.wrapping op) (.cons x (.cons y .nil)), _ =>
    match op with
    | .add | .sub | .mul => strictOp op false (expr slots x false) (expr slots y false)
    | _ => fun _ _ => .error (.unsupported "wrapping operator")
  | .extra (.transient name) keys, _ => fun s k => do
    let entry ← slot slots.transient name
    resolve slots keys entry.keys s (lit entry.slot) fun i key => do
      return call (.inr (.inr (.extra .tload))) key
        (unpackSlot entry (← k (.skip i) (.word entry.ty (var .here))))
  | .extra .., _ => fun _ _ => .error (.unsupported "invalid operand count")

/-- A key expression may itself read storage or revert. Hash its word
with the previous slot before proceeding to the next key. -/
def resolve (slots : Tables) : Keys → List Ty → {Γ Δ : Ctx} → Locals Γ → P Γ → KeyCont Γ Δ → Checked (C Γ Δ)
  | .nil, [], _, _, _, a, k => k (.id _) a
  | .cons x xs, t :: ts, _, _, s, a, k =>
    expr slots x false s fun i v => asWord v fun j u b => do
      check t u
      let ij := i.comp j
      return call (.inr (.inr .hash)) (pair b (rename ij a))
        (← resolve slots xs ts (shift (.skip ij) s) (var .here)
          fun m => k ((Thin.skip ij).comp m))
  | _, _, _, _, _, _, _ => .error (.unsupported "mapping key count")
end

abbrev Tail (Δ : Ctx) := ∀ {Γ}, Locals Γ → Checked (C Γ Δ)

def frame : List Var → Sonatina.Sequent.Ty Unit
  | [] => .one
  | [_] => W
  | _ :: b :: rest => .tensor W (frame (b :: rest))

def field (v : Var) (s : Locals Γ) : Checked (P Γ) := do
  let x ← findVar s v.name
  check v.ty x.1.ty
  return var x.2

def pack (s : Locals Γ) : (vs : List Var) → Checked (TProd L (frame vs) Γ)
  | [] => .ok unit
  | [v] => field v s
  | v :: b :: vs => do return pair (← field v s) (← pack s (b :: vs))

set_option backward.match.sparseCases false in
/-- A dead nested tail does not need a cut to unpack it. -/
def unpackTail {T : Sonatina.Sequent.Ty Unit} :
    TCons L T (W :: T :: Γ) Δ → TCons L (.tensor W T) Γ Δ
  | ⟨_,j,_,i,.drop d⟩ => splitPair ⟨_,j,_,i,d⟩
  | tail => splitPair (cut (var (.there .here)) tail)

def unpack (k : Tail Δ) :
    (vs : List Var) → {Γ : Ctx} → Locals Γ → Checked (TCons L (frame vs) Γ Δ)
  | [], _, s => do return drop (← k s)
  | [v], _, s => do return Sonatina.Frontend.bind (← k (pushVar v s))
  | [v,w], _, s => do return splitPair (← k (pushVar v (pushVar w s)))
  | v :: w :: u :: vs, Γ, s => do
    let t := frame (w :: u :: vs)
    let scope := pushVar v (shift (.skip (x := t) (Thin.id Γ)) s)
    let tail ← unpack k (w :: u :: vs) scope
    return unpackTail tail

def resume (vs : List Var) (i : Elem (frame vs) Δ) : Tail Δ :=
  fun s => do return cut (← pack s vs) (covar i)

/-- An external return either encodes an ABI result or publishes the
current immutable frame, even from inside a loop or branch. -/
inductive ResultKind where
  | void
  | publish (outs : List Var)
  | word (ty : Ty)

def ResultKind.shape : ResultKind → Sonatina.Sequent.Ty Unit
  | .void => .one
  | .word _ => W
  | .publish outs => frame outs

inductive Exit (Δ : Ctx) where
  | none
  | result (t : ResultKind) (i : Elem t.shape Δ)

def Exit.envelope : Option Ty → Exit ABIExits
  | Option.none => .result .void .here
  | some ty => .result (.word ty) (.there .here)

def Exit.ty : Exit Δ → Option Ty
  | .result (.word ty) _ => some ty
  | .result .void _ | .result (.publish _) _ | .none => Option.none

def Exit.lift {a} : Exit Δ → Exit (a :: Δ)
  | .none => .none
  | .result t i => .result t (.there i)

def Exit.send (ret : Exit Δ) (p : P Γ) : Checked (C Γ Δ) :=
  match ret with
  | .result (.word _) i => .ok (cut p (covar i))
  | .result .void _ | .result (.publish _) _ | .none => .error .invalidReturn

/-- A loop exit transports the names needed at its destination. The
post block of a for-loop can have a different frame from the loop tail. -/
structure LoopExit (Δ : Ctx) where
  vars : List Var
  label : Elem (frame vars) Δ

inductive Control (Δ : Ctx) where
  | outside
  | inside (leave next : LoopExit Δ)

def Control.lift {a} : Control Δ → Control (a :: Δ)
  | .outside => .outside
  | .inside b c => .inside ⟨b.vars,.there b.label⟩ ⟨c.vars,.there c.label⟩

def loopControl (vs : List Var) : Control (frame vs :: frame vs :: Δ) :=
  .inside ⟨vs,.there .here⟩ ⟨vs,.here⟩

structure Block where
  changes : List BindingName
  run : ∀ {Γ Δ}, Locals Γ → Exit Δ → Control Δ → Tail Δ → Checked (C Γ Δ)
  hidden : List BindingName

/-- Keep scalar assignments separate from names rebound to omitted byte strings.
Guard invalidation uses all changes, including byte bindings. -/
def Block.writes (b : Block) := b.changes.filter fun x => !b.hidden.contains x

def retainScalars (hidden : List BindingName) (s : Locals Γ) : Locals Γ :=
  s.filter fun x => !hidden.contains x.1.name

def sequence (x y : Block) : Block :=
  ⟨x.changes ++ y.changes, fun s ret ctrl k => x.run s ret ctrl fun t => y.run t ret ctrl k,x.hidden ++ y.hidden⟩

def locals (names : List BindingName) (s : Locals Γ) : List Var :=
  (s.filter fun p => names.contains p.1.name).map Prod.fst

/-- Only elaborate a continuation reached by a fallthrough edge. -/
def joinTail {A : Sonatina.Sequent.Ty Unit} (d : C Γ (A :: Δ))
    (k : Unit → Checked (TCons L A Γ Δ)) : Checked (C Γ Δ) :=
  match d with
  | ⟨_,g,_,.skip e,d⟩ => .ok ⟨_,g,_,e,d⟩
  | ⟨_,g,_,.keep e,d⟩ => do return join ⟨_,g,_,.keep e,d⟩ (← k ())

def branchBlock (test : Eval) (yes no : Block) : Block :=
  ⟨yes.changes ++ no.changes, fun s ret ctrl k => asCond test s fun i cond => do
    let scope := shift i s
    let live := retainScalars (yes.hidden ++ no.hidden) scope
    let vs := locals (yes.changes ++ no.changes) live
    let left ← yes.run scope (ret.lift (a := frame vs)) ctrl.lift (resume vs .here)
    let right ← no.run scope ret.lift ctrl.lift (resume vs .here)
    joinTail (choose cond left right) fun _ => unpack k vs live,yes.hidden ++ no.hidden⟩

def loopBlock (test : Eval) (body : Block) : Block :=
  ⟨body.changes, fun s ret _ k => do
    let s := retainScalars body.hidden s
    let vs := locals body.changes s
    let init ← pack s vs
    let tail ← unpack k vs s
    let back := ret.lift (a := frame vs) |>.lift (a := frame vs)
    let step ← unpack (Δ := frame vs :: frame vs :: _) (fun t =>
      asCond test t fun i cond => do
        let scope := shift i t
        let next ← body.run scope back (loopControl vs) (resume vs .here)
        let done ← resume vs (.there .here) scope
        return choose cond next done) vs s
    return join (loop init step) tail,body.hidden⟩

def loopExit (leave : Bool) : Block :=
  ⟨[], fun s _ ctrl _ => match ctrl with
    | .outside => .error (.unsupported "loop exit outside body")
    | .inside b c => if leave then resume b.vars b.label s else resume c.vars c.label s,[]⟩

/-- One shared post block receives both fallthrough and continue.
Break skips it. The post position permits no abrupt control transfer. -/
def withPost (body post : Block) : Block :=
  ⟨body.changes ++ post.changes, fun s ret ctrl k => match ctrl with
    | .outside => .error (.unsupported "post outside loop")
    | .inside b _ => do
      let live := retainScalars body.hidden s
      let vs := locals body.changes live
      let tail ← unpack (fun t => post.run t .none .outside k) vs live
      let arm ← body.run s ret.lift (.inside ⟨b.vars,.there b.label⟩ ⟨vs,.here⟩) (resume vs .here)
      return join arm tail,body.hidden ++ post.hidden⟩

def forBlock (init : Block) (test : Eval) (post body : Block) : Block :=
  let iter := loopBlock test (withPost body post)
  ⟨init.changes ++ iter.changes, fun s ret ctrl k =>
    init.run s ret .outside fun t => iter.run t ret ctrl k,init.hidden ++ iter.hidden⟩

set_option backward.match.sparseCases false in
def setLocal (x : BindingName) (value : Eval) (asType : Option Ty) (decl : Bool) : Block :=
  ⟨[x], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    if !decl then check (← findVar s x).1.ty t
    if let some ty := asType then check ty t
    return letBind p (← k (pushVar ⟨x,t⟩ (shift (i.comp j) s))),[]⟩

def setSlot (slots : Tables) (name : String) (value : Eval) : Block :=
  ⟨[], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    let entry ← scalarSlot slots.storage name
    check entry.ty t
    return putSlot (.inr (.inl .load)) (.inr (.inl .store)) entry.range (lit entry.slot) p
      (← k (shift (i.comp j) s)),[]⟩

def setMap (slots : Tables) (name : String) (keys : Keys) (value : Eval) : Block :=
  ⟨[], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    let entry ← mappingSlot slots.storage name
    check entry.ty t
    let ij := i.comp j
    resolve slots keys entry.keys (shift ij s) (lit entry.slot) fun m a => do
      return putSlot (.inr (.inl .load)) (.inr (.inl .store)) entry.range
        a (rename m p) (← k (shift (ij.comp m) s)),[]⟩

def setTransient (slots : Tables) (entry : StorageDecl) (keys : Keys) (value : Eval) : Block :=
  ⟨[], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    check entry.ty t
    let ij := i.comp j
    resolve slots keys entry.keys (shift ij s) (lit entry.slot) fun m a => do
      return putSlot (.inr (.inr (.extra .tload))) (.inr (.inr (.extra .tstore))) entry.range
        a (rename m p) (← k (shift (ij.comp m) s)),[]⟩

/-- Stele observes evaluation failures and static violations, but no log
payload. Sequence the effects of every argument before the empty log. -/
def emitArgs (slots : Tables) : List Expr → {Γ Δ : Ctx} → Locals Γ → Tail Δ → Checked (C Γ Δ)
  | [], _, _, s, k => do return perform (.inr (.inr .log)) unit (drop (← k s))
  | x :: xs, _, _, s, k => expr slots x false s fun i _ => emitArgs slots xs (shift i s) k

abbrev MsgCont (Γ Δ : Ctx) (n : Nat) :=
  ∀ {Γ₁ : Ctx}, Thin Γ Γ₁ → TProd L (Args n) Γ₁ → Checked (C Γ₁ Δ)

set_option backward.match.sparseCases false in
def messageArgs (slots : Tables) : (ts : List Ty) → List Expr → {Γ Δ : Ctx} →
    Locals Γ → MsgCont Γ Δ ts.length → Checked (C Γ Δ)
  | [], [], _, _, _, k => k (.id _) unit
  | t :: ts, x :: xs, _, _, s, k =>
    expr slots x false s fun i a => asWord a fun j u p => do
      check t u
      let ij := i.comp j
      messageArgs slots ts xs (shift ij s) fun m rest =>
        k (ij.comp m) (pair (rename m p) rest)
  | _, _, _, _, _, _ => .error (.unsupported "external argument count")

abbrev ReplyScope (Γ : Ctx) := W :: W :: W :: Pair :: Γ

def replyScope {Γ} (s : Locals Γ) : Locals (ReplyScope Γ) :=
  shift (.skip (.skip (.skip (.skip (.id Γ))))) s

def issue {n} (c : CallInfo n) (p : TProd L (.tensor Pair (Args n)) Γ)
    (d : C (ReplyScope Γ) Δ) : C Γ Δ :=
  perform (.inr (.inr (.extra (.message c)))) p
    (splitPair (cut (var (.there .here)) (splitPair d)))

def send (slots : Tables) (kind : CallKind) (recv pay : Eval)
    (selector : Option Nat) (params : List Ty) (args : List Expr)
    (s : Locals Γ) (k : ∀ {Γ₁ : Ctx}, Locals (ReplyScope Γ₁) → Checked (C (ReplyScope Γ₁) Δ)) :
    Checked (C Γ Δ) :=
  recv s fun i v => asWord v fun j t addr => do
    check .address t
    let ij := i.comp j
    pay (shift ij s) fun m b => asWord b fun n u val => do
      check .uint256 u
      let mn := m.comp n
      let sc := shift mn (shift ij s)
      messageArgs slots params args sc fun a words => do
        let pairArg := pair (rename a (rename mn addr)) (rename a val)
        return issue (n := params.length) ⟨kind,selector⟩ (pair pairArg words)
          (← k (replyScope (shift a sc)))

/-- Non-canonical uint256 return lengths revert even in a checked call. -/
def decodeReply (yes no : C (ReplyScope Γ) Δ) : C (ReplyScope Γ) Δ :=
  let ok := var (L := L) (Γ := ReplyScope Γ) (.there (.there .here))
  let size : P (ReplyScope Γ) := var .here
  branch (prim .iszero ok) no
    (branch (prim .lt (pair size (lit 32))) fail
      (enforce (prim .lt (pair size (lit (2^255)))) yes))

def bindReply (name : String) (s : Locals (ReplyScope Γ)) (k : Tail Δ) :
    Checked (C (ReplyScope Γ) Δ) := do
  return letBind (var (.there .here)) (← k (pushVar ⟨.localVar name,.uint256⟩ s))

def typedBlock (slots : Tables) (perm : Bool) (recv pay : Eval) (meth : External)
    (args : List Expr) (ret : String) : Block :=
  ⟨[.localVar ret], fun s _ _ k =>
    send slots (.ofPerm perm) recv pay (some meth.selector) meth.params args s fun t => do
      return decodeReply (← bindReply ret t k) fail,[]⟩

/-- Raw return bytes are not represented in the scalar scope. Shadowing
a prior scalar with the same name removes the old binding. -/
def hideBytes (name : String) (s : Locals Γ) : Locals Γ :=
  s.filter fun x => x.1.name != .localVar name

def rawReply (ok data : String) (s : Locals (ReplyScope Γ)) (k : Tail Δ) :
    Checked (C (ReplyScope Γ) Δ) := do
  return letBind (var (.there (.there .here)))
    (← k (hideBytes data (pushVar ⟨.localVar ok,.bool⟩ s)))

def rawBlock (slots : Tables) (kind : CallKind) (recv pay : Eval) (ok data : String) : Block :=
  ⟨[.localVar ok,.localVar data], fun s _ _ k =>
    send slots kind recv pay none [] [] s fun t => rawReply ok data t k,[.localVar data]⟩

def checkedBlock (slots : Tables) (perm : Bool) (recv pay : Eval) (meth : External)
    (args : List Expr) (ret err : String) (yes no : Block) : Block :=
  ⟨.localVar ret :: .localVar err :: (yes.changes ++ no.changes), fun s exit ctrl k =>
    send slots (.ofPerm perm) recv pay (some meth.selector) meth.params args s fun t => do
      let live := retainScalars (.localVar err :: (yes.hidden ++ no.hidden)) t
      let vs := locals (.localVar ret :: .localVar err :: (yes.changes ++ no.changes)) live
      let next : Tail (frame vs :: _) := resume vs .here
      let success ← bindReply ret t fun z => yes.run z exit.lift ctrl.lift next
      let failure ← no.run (hideBytes err t) exit.lift ctrl.lift next
      joinTail (decodeReply success failure) fun _ => unpack k vs live,
   .localVar err :: (yes.hidden ++ no.hidden)⟩

def emitBlock (slots : Tables) (args : List Expr) : Block :=
  ⟨[], fun s _ _ k => emitArgs slots args s k,[]⟩

set_option backward.match.sparseCases false in
def Exit.value (ret : Exit Δ) (t : Ty) (p : P Γ) : Checked (C Γ Δ) := do
  let some r := ret.ty | throw .invalidReturn
  check r t
  ret.send p

def returning (x : Eval) : Block :=
  ⟨[], fun s ret _ _ => x s fun _ v => asWord v fun _ => ret.value,[]⟩

set_option backward.match.sparseCases false in
def done (ret : Exit Δ) : Tail Δ :=
  match ret with
  | .result (.publish outs) i => resume outs i
  | .result .void i => fun _ => .ok (cut unit (covar i))
  | .result (.word _) _ | .none => fun _ => .error .invalidReturn

/-- The result is bound only after a successful return. -/
def findEntry (name : String) : (fs : List Entry) → Option (Fin fs.length × Entry)
  | [] => none
  | f :: fs => if f.name == name then some (⟨0,Nat.zero_lt_succ _⟩,f) else
      (findEntry name fs).map fun (i,g) => (i.succ,g)

def failed (e : SteleError) : Block := ⟨[],fun _ _ _ _ => .error e,[]⟩

def callEntry {n : Nat} (index : Fin n) (entry : Entry) (arg : Eval) (dest : String) : Block :=
  ⟨[.localVar dest], fun s _ _ k => arg s fun i v => asWord v fun j t p => do
    check entry.arg.ty t
    let body ← k (pushVar ⟨.localVar dest,entry.ret⟩ (shift (i.comp j) s))
    return call (.inr (.inr (.extra (.call (.call index))))) p body,[]⟩

set_option backward.match.sparseCases false in
mutual
  def stmts (slots : Tables) : List Stmt → Block
    | [] => ⟨[],fun s _ _ k => k s,[]⟩
    | x :: xs => sequence (stmt slots x) (stmts slots xs)

  def stmt (slots : Tables) : Stmt → Block
    | .letDecl name ty x => setLocal (.localVar name) (expr slots x false) ty true
    | .assign .localVar name x => setLocal (.localVar name) (expr slots x false) none false
    | .setImmutable n x =>
      match slots.immutables.find? (·.name == n) with
      | some d => if slots.ctor then setLocal (.immutable n) (expr slots x false) (some d.ty) true
        else ⟨[],fun _ _ _ _ => .error (.unsupported "immutable write outside constructor"),[]⟩
      | none => ⟨[],fun _ _ _ _ => .error (.unknownSlot n),[]⟩
    | .assign .storage name x => setSlot slots name (expr slots x false)
    | .tstore name keys x =>
      match slots.transient.find? (·.name == name) with
      | some e => setTransient slots e keys (expr slots x false)
      | none => failed (.unknownSlot name)
    | .storeMap n keys x => setMap slots n keys (expr slots x false)
    | .emit _ args => emitBlock slots args
    | .require x => ⟨[],fun s _ _ k => asCond (expr slots x false) s fun i guard => do
        return choose guard (← k (shift i s)) fail,[]⟩
    | .ite c t f => branchBlock (expr slots c false) (stmts slots t) (stmts slots f)
    | .while c body => loopBlock (expr slots c false) (stmts slots body)
    | .for init c post body =>
      forBlock (stmts slots init) (expr slots c false) (stmts slots post) (stmts slots body)
    | .break => loopExit true
    | .continue => loopExit false
    | .external perm recv pay meth args ret =>
      match slots.external.find? (·.name == meth) with
      | none => failed (.unknownCallable meth)
      | some meth => typedBlock slots perm (expr slots recv false) (expr slots pay false) meth args ret
    | .raw kind recv pay ok data =>
      rawBlock slots kind (expr slots recv false) (expr slots pay false) ok data
    | .checked perm recv pay meth args ret err y n =>
      match slots.external.find? (·.name == meth) with
      | none => failed (.unknownCallable meth)
      | some meth =>
        checkedBlock slots perm (expr slots recv false) (expr slots pay false) meth args ret err
          (stmts slots y) (stmts slots n)
    | .letGas name =>
      ⟨[.localVar name], fun s _ _ k => do
        return call (.inr (.inr (.extra .gas))) unit (← k (pushVar ⟨.localVar name,.uint256⟩ s)),[]⟩
    | .return [] => ⟨[],fun s ret _ _ => done ret s,[]⟩
    | .return [x] => returning (expr slots x false)
    | .return _ => ⟨[],fun _ _ _ _ => .error .invalidReturn,[]⟩
    | .internalCall name [x] dest =>
      match findEntry name slots.procedures with
      | none => failed (.unknownCallable name)
      | some (i,e) =>
        let work := callEntry i e (expr slots x false) dest
        if e.nonpayable then
          sequence ⟨[],fun s _ _ k => asCond (expr slots (.binary .eq (.env .callvalue) (.intLit 0)) false) s
            fun j guard => do return choose guard (← k (shift j s)) fail,[]⟩ work
        else work
    | .internalCall _ _ _ => failed (.unsupported "scalar call expects one argument")
end

/-- Check the body against the one-word private calling convention. The
projection rejects effects other than abort, loops and recursive calls. -/
def procedure (slots : Tables) (arg : Param) (ret : Ty) (xs : List Stmt) :
    Checked Procedure := do
  let out : Exit [W] := .result (.word ret) .here
  let t ← (stmts slots xs).run (pushVar (.ofLocal arg) (Γ := []) []) out .outside (done out)
  ofTerm t
where
  ofTerm : C [W] [W] → Checked Procedure
    | d =>
      match Procedure.extract d with
      | some p => .ok p.val
      | none => .error (.unsupported "callee outside scalar leaf fragment")

def body (c : Tables) (f : FunctionDecl) (ret : Exit Δ) (s : Locals Γ) : Checked (C Γ Δ) :=
  (stmts c f.body).run s ret .outside (done ret)

def decodeParams (c : Tables) (f : FunctionDecl) (ret : Exit Δ) :
    List Param → Nat → {Γ : Ctx} → Locals Γ → Checked (C Γ Δ)
  | [], _, _, s => body c f ret s
  | x :: xs, off, _, s => do
    let tail ← decodeParams c f ret xs (off + 32) (pushVar (.ofLocal x) s)
    return call (.inl .calldataload) (lit off) (decoded x.ty tail)

def validateParams : List Param → Checked Unit
  | [] => .ok ()
  | p :: ps => if ps.any (fun q => p.name == q.name) then .error (.duplicate p.name)
    else validateParams ps

def validateSlots : Slots → Checked Unit
  | [] => .ok ()
  | s :: slots =>
    if s.slot ≥ Sonatina.wordMod || s.range.size.val == 0 then .error (.invalidSlot s.slot)
    else if !s.keys.isEmpty && decide (s.ty ≠ .uint256) then .error (.expected .uint256 s.ty)
    else if slots.any (fun t => s.name == t.name || (s.slot == t.slot &&
        s.range.offset.val < t.range.offset.val + t.range.size.val &&
        t.range.offset.val < s.range.offset.val + s.range.size.val)) then .error (.duplicate s.name)
    else validateSlots slots

def validateTransitions : List TransitionDecl → Checked Unit
  | [] => .ok ()
  | t :: ts => do
    if t.selector ≥ 2^32 || ts.any (fun u => u.selector == t.selector) then
      throw (.invalidSelector t.selector)
    if ts.any (fun u => u.name == t.name) then throw (.duplicate t.name)
    validateParams t.params
    validateTransitions ts

def validateFunctions : List FunctionDecl → Checked Unit
  | [] => .ok ()
  | f :: fs => do
    if fs.any (fun g => g.name == f.name) then throw (.duplicate f.name)
    validateParams f.params
    validateFunctions fs

def validateInterface (c : ContractDecl) : Checked Unit := do
  validateFunctions c.functions
  validateTransitions c.transitions
  match c.functions.find? (fun f => c.transitions.any (·.name == f.name)) with
  | some f => throw (.duplicate f.name)
  | none => pure ()

def uniqueNames : List String → Checked Unit
  | [] => .ok ()
  | n :: ns => if ns.contains n then .error (.duplicate n) else uniqueNames ns

def validateTables (t : Tables) : Checked Unit := do
  validateSlots t.storage
  validateSlots t.transient
  validateParams t.immutables
  uniqueNames (t.procedures.map Entry.name)
  uniqueNames (t.external.map External.name)
  match t.external.find? (fun m => 2^32 ≤ m.selector) with
  | some m => throw (.invalidSelector m.selector)
  | none => pure ()

def dispatch
    (arm : TransitionDecl → Checked (C [W,W] Δ)) (ts : List TransitionDecl)
    (otherwise : C [W,W] Δ := fail) : Checked (C [W,W] Δ) :=
  match ts with
  | [] => .ok otherwise
  | t :: ts => do
    let size : P [W,W] := var (.there .here)
    let selector := prim (L := L) .div (pair (var .here) (lit (2^224)))
    let dec ← arm t
    -- The modern decoder compares the argument length as a signed
    -- word. Trailing data is valid, a negative argument length is not.
    let yes := if t.params.isEmpty then dec else
      branch (prim .lt (pair size (lit (4 + 32 * t.params.length)))) fail
        (enforce (prim .lt (pair size (lit (2^255 + 4)))) dec)
    return branch (prim .eq (pair selector (lit t.selector))) yes (← dispatch arm ts otherwise)

def runtime (c : ContractDecl)
    (arm : TransitionDecl → Checked (C [W,W] Δ)) :
    Except SteleError (Sonatina.Sequent.ScopedCmd L [] Δ) := do
  if c.transitions.isEmpty then return TCmd.closed fail
  let d ← dispatch arm c.transitions
  let loaded := call (L := L) (.inl .calldataload) (lit 0) d
  let guard := branch (L := L) (prim .lt (pair (var .here) (lit 4))) fail loaded
  return TCmd.closed (call (.inl .calldatasize) unit guard)

end Internal
open Internal
variable {Γ Δ Γ₁ : Ctx}

def ExtendedDecl.tables (c : ExtendedDecl) : Tables :=
  ⟨⟨c.immutables,c.transient,false,c.procedures,c.external⟩,c.storage⟩

set_option backward.match.sparseCases false in
mutual
  private def targets : Stmt → List String
    | .internalCall name _ _ => [name]
    | .ite _ t f | .checked _ _ _ _ _ _ _ t f => callsIn t ++ callsIn f
    | .while _ b => callsIn b
    | .for init _ post b => callsIn init ++ callsIn post ++ callsIn b
    | _ => []
  private def callsIn : List Stmt → List String
    | [] => []
    | x :: xs => targets x ++ callsIn xs
end

set_option backward.match.sparseCases false in
private def makeEntry (slots : Tables) (f : FunctionDecl) : Checked Entry := do
  let [x] := f.params | throw (.unsupported "scalar call expects one argument")
  let some ty := f.returnType | throw .invalidReturn
  let guard := match f.body with
    | .require (.binary .eq (.env .callvalue) (.intLit 0)) :: _ => true
    | _ => false
  return ⟨f.name,x,ty,← procedure slots x ty (if guard then f.body.drop 1 else f.body),guard,none⟩

/-- A public function used internally also enters its indexed routine from
the ABI arm. The result reuses the argument binding in that arm alone. -/
def prepareContract (c : ContractDecl) : Checked ExtendedDecl := do
  validateInterface c
  validateSlots c.storage
  let slots : Tables := { storage := c.storage }
  let names := c.transitions.flatMap (fun t => callsIn t.body)
  let functions ← c.functions.mapM (makeEntry slots)
  let (aliases,arms) ← resolvePublic slots names c.transitions
  return { toContractDecl := { c with functions := [], transitions := arms },
           procedures := functions ++ aliases }
where
  resolvePublic (slots : Tables) (names : List String) :
      List TransitionDecl → Checked (List Entry × List TransitionDecl)
    | [] => .ok ([],[])
    | t :: ts => do
      let (fs,arms) ← resolvePublic slots names ts
      if names.contains t.name then
        let e ← makeEntry slots t.toFunctionDecl
        return ({e with exportSelector := some t.selector} :: fs, {t with body := [.internalCall t.name [.var e.arg.name] e.arg.name,
          .return [.var e.arg.name]]} :: arms)
      else return (fs,t :: arms)

set_option backward.match.sparseCases false in
/-- The dispatcher for contracts with a single scalar result per entry.
Use the two-exit ABI dispatcher for a mixture of scalar and void returns. -/
def elaborate (c : ContractDecl) : Except SteleError (Sonatina.Sequent.ScopedCmd L [] [W]) := do
  let r ← prepareContract c
  runtime r.toContractDecl fun t => do
    let some ty := t.returnType | throw .invalidReturn
    decodeParams r.tables t.toFunctionDecl (.result (.word ty) .here) t.params 4 []

/-- ABI returns use the first exit for void and the second for one word. -/
def elaborateABI (c : ContractDecl) : Except SteleError (Sonatina.Sequent.ScopedCmd L [] ABIExits) := do
  let r ← prepareContract c
  runtime r.toContractDecl fun t =>
    decodeParams r.tables t.toFunctionDecl (.envelope t.returnType) t.params 4 []

def noArgs (c : Tables) (f : Option FunctionDecl) : Checked (C Γ ABIExits) := do
  match f with
  | none => return fail
  | some t =>
    unless t.params.isEmpty && t.returnType.isNone do
      throw (.unsupported "expected no-argument void handler")
    body c t (.envelope none) []

/-- Only an explicitly exported routine can share a name with an ABI
entry. Private procedures and public transitions are separate declarations. -/
private def validateExports (ts : List TransitionDecl) : List Entry → Checked Unit
  | [] => .ok ()
  | p :: ps =>
    match p.exportSelector, ts.find? (·.name == p.name) with
    | none, none => validateExports ts ps
    | none, some _ => .error (.duplicate p.name)
    | some _, none => .error (.unknownCallable p.name)
    | some sel, some t =>
      if sel != t.selector then .error (.invalidSelector sel)
      else if t.params.map Param.ty != [p.arg.ty] || t.returnType != some p.ret then
        .error (.unsupported "incompatible exported routine signature")
      else validateExports ts ps

def validateExtended (c : ExtendedDecl) : Checked Unit := do
  validateInterface c.toContractDecl
  validateExports c.transitions c.procedures
  validateTables c.tables
  unless c.functions.isEmpty do throw (.unsupported "resolve function declarations before dispatch")

/-- Only completely empty messages select receive. Short nonempty messages
and unrecognized selectors select fallback. ABI failures after a selector
match abort without consulting either handler. -/
def elaborateExtended (c : ExtendedDecl) :
    Checked (Sonatina.Sequent.ScopedCmd L [] ABIExits) := do
  let r := c.tables
  validateExtended c
  if c.transitions.isEmpty && c.fallback.isNone && c.receive.isNone then return TCmd.closed fail
  let short ← noArgs (Γ := [W]) r c.fallback
  let small ← match c.receive with
    | some f => do
      let yes ← noArgs (Γ := [W]) r (some f)
      pure (branch (L := L) (prim .iszero (var .here)) yes short)
    | none => pure short
  let d ← dispatch (fun t =>
    decodeParams r t.toFunctionDecl (.envelope t.returnType) t.params 4 [])
    c.transitions (← noArgs r c.fallback)
  let loaded := call (L := L) (.inl .calldataload) (lit 0) d
  let guard := branch (L := L) (prim .lt (pair (var .here) (lit 4))) small loaded
  return TCmd.closed (call (.inl .calldatasize) unit guard)

end Frontend.Stele
