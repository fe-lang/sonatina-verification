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
abbrev Locals (Γ : Ctx) := List (Param × Elem W Γ)
abbrev Slots := List StorageDecl

variable {Γ D Δ : Ctx}

def findVar (s : Locals Γ) (x : String) : Checked (Param × Elem W Γ) :=
  match s.find? (fun b => b.1.name == x) with
  | some v => .ok v
  | none => .error (.unknownLocal x)

def shift (i : Thin Γ Δ) (s : Locals Γ) : Locals Δ :=
  s.map fun (p,x) => (p,i.embed x)

def pushVar (v : Param) (s : Locals Γ) : Locals (W :: Γ) :=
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

def fail : C D Γ := perform (.inr (.inr .revert)) unit absurd

def enforce (p : B Γ) (d : C D Γ) := branch p d fail

/-- `inv` records whether true is represented by the left branch. -/
inductive Value (Γ : Ctx) where
  | word (ty : Ty) (p : P Γ)
  | test (inv : Bool) (p : B Γ)

def Value.guard : Value Γ → Checked (Bool × B Γ)
  | .test inv p => .ok (inv,p)
  | .word t p => do check .bool t; return (true,prim .iszero p)

def choose (b : Bool × B Γ) (yes no : C D Γ) : C D Γ :=
  match b.1 with
  | false => branch b.2 yes no
  | true => branch b.2 no yes

abbrev Next (Γ D : Ctx) := ∀ {Δ : Ctx}, Thin Γ Δ → Value Δ → Checked (C D Δ)
abbrev Eval := ∀ {Γ D : Ctx}, Locals Γ → Next Γ D → Checked (C D Γ)

def asWord (v : Value Γ)
    (k : ∀ {Δ : Ctx}, Thin Γ Δ → Ty → P Δ → Checked (C D Δ)) : Checked (C D Γ) :=
  match v with
  | .word t p => k (.id _) t p
  | .test inv b => do
    let body ← k (.skip (.id _)) .bool (var .here)
    return join (choose (inv,b) (returnVal (lit 1)) (returnVal (lit 0)))
      (Sonatina.Frontend.bind body)

def asCond (e : Eval) (s : Locals Γ)
    (k : ∀ {Δ : Ctx}, Thin Γ Δ → Bool × B Δ → Checked (C D Δ)) : Checked (C D Γ) :=
  e s fun i x => do k i (← x.guard)

set_option backward.match.sparseCases false in
def binary (op : BinaryOp) (checked : Bool) (t u : Ty) (a b : P Γ) (k : Next Γ D) :
    Checked (C D Γ) := do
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
      let pass : C (.one :: D) Γ := returnVal unit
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
    let rhs ← asCond (D := W :: _) y (shift i s) fun _ c =>
      .ok (choose c (returnVal (lit 1)) (returnVal (lit 0)))
    let tail ← k (.skip i) (.word .bool (var .here))
    let d := if isOr then choose g (returnVal (lit 1)) rhs else choose g rhs (returnVal (lit 0))
    return join d (Sonatina.Frontend.bind tail)

def decoded (t : Ty) (d : C D (W :: Γ)) : C D (W :: Γ) :=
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

abbrev KeyCont (Γ D : Ctx) := ∀ {Δ : Ctx}, Thin Γ Δ → P Δ → Checked (C D Δ)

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

def bitStep (o : Arithmetic) (a b : P Γ) (body : C D (W :: Γ)) : C D Γ :=
  call (.inr (.inr (.extra (.binary o)))) (pair a b) body

/-- Canonicalize a storage word. Boolean fields are true for every nonzero bit pattern. -/
def canonical (ty : Ty) (k : C D (W :: Γ)) : C D (W :: Γ) :=
  match ty with
  | .uint256 => k
  | .address => letBind (prim .mod (pair (var .here) (lit (2^160))))
      (renameInputs (.keep (.skip (.id _))) k)
  | .bool => join (branch (prim .iszero (var .here)) (returnVal (lit 0)) (returnVal (lit 1)))
      (Sonatina.Frontend.bind (renameInputs (.keep (.skip (.id _))) k))

def unpackSlot (entry : StorageDecl) (k : C D (W :: Γ)) : C D (W :: Γ) :=
  let body := canonical entry.ty k
  if entry.range.whole then body else
    bitStep .shr (lit entry.range.shift) (var .here) <|
    bitStep .bitAnd (var .here) (lit entry.range.mask) <|
      renameInputs (.keep (.skip (.skip (.id _)))) body

/-- The clear mask is a compile-time constant. Preserve the exact ordinary
word store for a full-width slot, with no extra read or bit operations. -/
def putSlot (load : L.Eff W W) (store : L.Eff Pair .one) (s : Slice)
    (key value : P Γ) (k : C D Γ) : C D Γ :=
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
def expr (slots : Slots) : Expr → Bool → Eval
  | .intLit n, checked => fun _ k => do
    if checked && decide (n ≥ Sonatina.wordMod) then return fail
    k (.id _) (.word .uint256 (lit n))
  | .boolLit b, _ => fun _ k => k (.id _) (.word .bool (lit (if b then 1 else 0)))
  | .var x, _ => fun s k => do
    let v ← findVar s x
    k (.id _) (.word v.1.ty (var v.2))
  | .env .callvalue, _ => request (.inl .callvalue) .uint256
  | .env .caller, _ => request (.inl .caller) .address
  | .storage x, _ => fun _ k => do
    let v ← scalarSlot slots x
    return call (.inr (.inl .load)) (lit v.slot)
      (unpackSlot v (← k (.skip (.id _)) (.word v.ty (var .here))))
  | .mapped name keys, _ => fun s k => do
    let v ← mappingSlot slots name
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
  | .extra (.ctorLocal _ name) .nil, _ => fun s k => do
    let v ← findVar s name
    k (.id _) (.word v.1.ty (var v.2))
  | .extra (.immutable d) .nil, _ => request (.inr (.inr (.extra (.immutable d.name)))) d.ty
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
  | .extra (.transient entry) keys, _ => fun s k => do
    resolve slots keys entry.keys s (lit entry.slot) fun i key => do
      return call (.inr (.inr (.extra .tload))) key
        (unpackSlot entry (← k (.skip i) (.word entry.ty (var .here))))
  | .extra .., _ => fun _ _ => .error (.unsupported "invalid operand count")

/-- A key expression may itself read storage or revert. Hash its word
with the previous slot before proceeding to the next key. -/
def resolve (slots : Slots) : Keys → List Ty → {Γ D : Ctx} → Locals Γ → P Γ → KeyCont Γ D → Checked (C D Γ)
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

abbrev Tail (D : Ctx) := ∀ {Γ}, Locals Γ → Checked (C D Γ)

def frame : List Param → Sonatina.Sequent.Ty Unit
  | [] => .one
  | [_] => W
  | _ :: b :: rest => .tensor W (frame (b :: rest))

def field (v : Param) (s : Locals Γ) : Checked (P Γ) := do
  let x ← findVar s v.name
  check v.ty x.1.ty
  return var x.2

def pack (s : Locals Γ) : (vs : List Param) → Checked (TProd L (frame vs) Γ)
  | [] => .ok unit
  | [v] => field v s
  | v :: b :: vs => do return pair (← field v s) (← pack s (b :: vs))

def unpack (k : Tail D) :
    (vs : List Param) → {Γ : Ctx} → Locals Γ → Checked (TCons L (frame vs) D Γ)
  | [], _, s => do return drop (← k s)
  | [v], _, s => do return Sonatina.Frontend.bind (← k (pushVar v s))
  | [v,w], _, s => do return splitPair (← k (pushVar v (pushVar w s)))
  | v :: w :: u :: vs, Γ, s => do
    let t := frame (w :: u :: vs)
    let scope := pushVar v (shift (.skip (x := t) (Thin.id Γ)) s)
    let tail ← unpack k (w :: u :: vs) scope
    return splitPair (cut (var (.there .here)) tail)

def resume (vs : List Param) (i : Elem (frame vs) D) : Tail D :=
  fun s => do return cut (← pack s vs) (covar i)

/-- An external return either encodes an ABI result or publishes the
current immutable frame, even from inside a loop or branch. -/
inductive ResultKind where
  | abi (t : Option Ty)
  | publish (outs : List Param)
  | post (vs : List Param)
  | word (ty : Ty)

def ResultKind.shape : ResultKind → Sonatina.Sequent.Ty Unit
  | .abi _ => Pair
  | .word _ => W
  | .publish outs | .post outs => frame outs

inductive Exit (D : Ctx) where
  | scalar (t : Option Ty) (i : Elem W D)
  | result (t : ResultKind) (i : Elem t.shape D)

abbrev Exit.envelope (ty : Option Ty) (i : Elem Pair D) : Exit D := .result (.abi ty) i

def Exit.ty : Exit D → Option Ty
  | .scalar ty _ | .result (.abi ty) _ => ty
  | .result (.word ty) _ => some ty
  | .result (.publish _) _ | .result (.post _) _ => none

def Exit.lift {a} : Exit D → Exit (a :: D)
  | .scalar t i => .scalar t (.there i)
  | .result t i => .result t (.there i)

def returnABI (t : Option Ty) (i : Elem Pair D) (p : P Γ) : C D Γ :=
  cut (pair (lit (if t.isSome then 32 else 0)) p) (covar i)

def Exit.send (ret : Exit D) (p : P Γ) : Checked (C D Γ) :=
  match ret with
  | .scalar _ i | .result (.word _) i => .ok (cut p (covar i))
  | .result (.abi t) i => .ok (returnABI t i p)
  | .result (.publish _) _ | .result (.post _) _ => .error .invalidReturn

/-- A loop exit transports the names needed at its destination. The
post block of a for-loop can have a different frame from the loop tail. -/
structure LoopExit (D : Ctx) where
  vars : List Param
  label : Elem (frame vars) D

inductive Control (D : Ctx) where
  | outside
  | inside (leave next : LoopExit D)

def Control.lift {a} : Control D → Control (a :: D)
  | .outside => .outside
  | .inside b c => .inside ⟨b.vars,.there b.label⟩ ⟨c.vars,.there c.label⟩

def loopControl (vs : List Param) : Control (frame vs :: frame vs :: D) :=
  .inside ⟨vs,.there .here⟩ ⟨vs,.here⟩

structure Block where
  writes : List String
  run : ∀ {Γ D}, Locals Γ → Exit D → Control D → Tail D → Checked (C D Γ)
  returns : Bool

def sequence (x y : Block) : Block :=
  ⟨x.writes ++ y.writes, fun s ret ctrl k => x.run s ret ctrl fun t => y.run t ret ctrl k,x.returns || y.returns⟩

def locals (names : List String) (s : Locals Γ) : List Param :=
  (s.filter fun p => names.contains p.1.name).map Prod.fst

def branchBlock (test : Eval) (yes no : Block) : Block :=
  ⟨yes.writes ++ no.writes, fun s ret ctrl k => asCond test s fun i cond => do
    let scope := shift i s
    if yes.returns && no.returns then
      return choose cond (← yes.run scope ret ctrl k) (← no.run scope ret ctrl k)
    let vs := locals (yes.writes ++ no.writes) scope
    let tail ← unpack k vs scope
    let left ← yes.run scope (ret.lift (a := frame vs)) ctrl.lift (resume vs .here)
    let right ← no.run scope ret.lift ctrl.lift (resume vs .here)
    return join (choose cond left right) tail,yes.returns && no.returns⟩

def loopBlock (test : Eval) (body : Block) : Block :=
  ⟨body.writes, fun s ret _ k => do
    let vs := locals body.writes s
    let init ← pack s vs
    let tail ← unpack k vs s
    let back := ret.lift (a := frame vs) |>.lift (a := frame vs)
    let step ← unpack (D := frame vs :: frame vs :: _) (fun t =>
      asCond test t fun i cond => do
        let scope := shift i t
        let next ← body.run scope back (loopControl vs) (resume vs .here)
        let done ← resume vs (.there .here) scope
        return choose cond next done) vs s
    return join (loop init step) tail,false⟩

def loopExit (leave : Bool) : Block :=
  ⟨[], fun s _ ctrl _ => match ctrl with
    | .outside => .error (.unsupported "loop exit outside body")
    | .inside b c => if leave then resume b.vars b.label s else resume c.vars c.label s,true⟩

/-- One shared post block receives both fallthrough and continue.
Break skips it. The post position permits no abrupt control transfer. -/
def withPost (body post : Block) : Block :=
  ⟨body.writes ++ post.writes, fun s ret ctrl k => match ctrl with
    | .outside => .error (.unsupported "post outside loop")
    | .inside b c => do
      let vs := locals body.writes s
      let tail ← unpack (fun t => post.run t (.result (.post c.vars) c.label) .outside k) vs s
      let arm ← body.run s ret.lift (.inside ⟨b.vars,.there b.label⟩ ⟨vs,.here⟩) (resume vs .here)
      return join arm tail,false⟩

def forBlock (init : Block) (test : Eval) (post body : Block) : Block :=
  let iter := loopBlock test (withPost body post)
  ⟨init.writes ++ iter.writes, fun s ret ctrl k =>
    init.run s ret .outside fun t => iter.run t ret ctrl k,init.returns⟩

set_option backward.match.sparseCases false in
def setLocal (x : String) (value : Eval) (asType : Option Ty) (decl : Bool) : Block :=
  ⟨[x], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    if !decl then check (← findVar s x).1.ty t
    if let some ty := asType then check ty t
    return letBind p (← k (pushVar ⟨x,t⟩ (shift (i.comp j) s))),false⟩

def setSlot (slots : Slots) (name : String) (value : Eval) : Block :=
  ⟨[], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    let entry ← scalarSlot slots name
    check entry.ty t
    return putSlot (.inr (.inl .load)) (.inr (.inl .store)) entry.range (lit entry.slot) p
      (← k (shift (i.comp j) s)),false⟩

def setMap (slots : Slots) (name : String) (keys : Keys) (value : Eval) : Block :=
  ⟨[], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    let entry ← mappingSlot slots name
    check entry.ty t
    let ij := i.comp j
    resolve slots keys entry.keys (shift ij s) (lit entry.slot) fun m a => do
      return putSlot (.inr (.inl .load)) (.inr (.inl .store)) entry.range
        a (rename m p) (← k (shift (ij.comp m) s)),false⟩

def setTransient (slots : Slots) (entry : StorageDecl) (keys : Keys) (value : Eval) : Block :=
  ⟨[], fun s _ _ k => value s fun i v => asWord v fun j t p => do
    check entry.ty t
    let ij := i.comp j
    resolve slots keys entry.keys (shift ij s) (lit entry.slot) fun m a => do
      return putSlot (.inr (.inr (.extra .tload))) (.inr (.inr (.extra .tstore))) entry.range
        a (rename m p) (← k (shift (ij.comp m) s)),false⟩

/-- Stele observes evaluation failures and static violations, but no log
payload. Sequence the effects of every argument before the empty log. -/
def emitArgs (slots : Slots) : List Expr → {Γ D : Ctx} → Locals Γ → Tail D → Checked (C D Γ)
  | [], _, _, s, k => do return perform (.inr (.inr .log)) unit (drop (← k s))
  | x :: xs, _, _, s, k => expr slots x false s fun i _ => emitArgs slots xs (shift i s) k

abbrev MsgCont (Γ D : Ctx) (n : Nat) :=
  ∀ {Δ : Ctx}, Thin Γ Δ → TProd L (Args n) Δ → Checked (C D Δ)

set_option backward.match.sparseCases false in
def messageArgs (slots : Slots) : (ts : List Ty) → List Expr → {Γ D : Ctx} →
    Locals Γ → MsgCont Γ D ts.length → Checked (C D Γ)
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
    (d : C D (ReplyScope Γ)) : C D Γ :=
  perform (.inr (.inr (.extra (.message c)))) p
    (splitPair (cut (var (.there .here)) (splitPair d)))

def send (slots : Slots) (kind : CallKind) (recv pay : Eval)
    (selector : Option Nat) (params : List Ty) (args : List Expr)
    (s : Locals Γ) (k : ∀ {Δ : Ctx}, Locals (ReplyScope Δ) → Checked (C D (ReplyScope Δ))) :
    Checked (C D Γ) :=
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
def decodeReply (yes no : C D (ReplyScope Γ)) : C D (ReplyScope Γ) :=
  let ok := var (L := L) (Γ := ReplyScope Γ) (.there (.there .here))
  let size : P (ReplyScope Γ) := var .here
  branch (prim .iszero ok) no
    (branch (prim .lt (pair size (lit 32))) fail
      (enforce (prim .lt (pair size (lit (2^255)))) yes))

def bindReply (name : String) (s : Locals (ReplyScope Γ)) (k : Tail D) :
    Checked (C D (ReplyScope Γ)) := do
  return letBind (var (.there .here)) (← k (pushVar ⟨name,.uint256⟩ s))

def typedBlock (slots : Slots) (perm : Bool) (recv pay : Eval) (meth : External)
    (args : List Expr) (ret : String) : Block :=
  ⟨[ret], fun s _ _ k =>
    send slots (.ofPerm perm) recv pay (some meth.selector) meth.params args s fun t => do
      return decodeReply (← bindReply ret t k) fail, false⟩

/-- Raw return bytes are not represented in the scalar scope. Shadowing
a prior scalar with the same name removes the old binding. -/
def hideBytes (name : String) (s : Locals Γ) : Locals Γ :=
  s.filter fun x => x.1.name != name

def rawReply (ok data : String) (s : Locals (ReplyScope Γ)) (k : Tail D) :
    Checked (C D (ReplyScope Γ)) := do
  return letBind (var (.there (.there .here)))
    (← k (hideBytes data (pushVar ⟨ok,.bool⟩ s)))

def rawBlock (slots : Slots) (kind : CallKind) (recv pay : Eval) (ok data : String) : Block :=
  ⟨[ok,data], fun s _ _ k =>
    send slots kind recv pay none [] [] s fun t => rawReply ok data t k,false⟩

def checkedBlock (slots : Slots) (perm : Bool) (recv pay : Eval) (meth : External)
    (args : List Expr) (ret err : String) (yes no : Block) : Block :=
  ⟨ret :: err :: (yes.writes ++ no.writes), fun s exit ctrl k =>
    send slots (.ofPerm perm) recv pay (some meth.selector) meth.params args s fun t => do
      let success ← bindReply ret t fun z => yes.run z exit ctrl k
      let failure ← no.run (hideBytes err t) exit ctrl k
      return decodeReply success failure,yes.returns && no.returns⟩

def emitBlock (slots : Slots) (args : List Expr) : Block :=
  ⟨[], fun s _ _ k => emitArgs slots args s k,false⟩

set_option backward.match.sparseCases false in
def Exit.value (ret : Exit D) (t : Ty) (p : P Γ) : Checked (C D Γ) := do
  let some r := ret.ty | throw .invalidReturn
  check r t
  ret.send p

def returning (x : Eval) : Block :=
  ⟨[], fun s ret _ _ => x s fun _ v => asWord v fun _ => ret.value,true⟩

set_option backward.match.sparseCases false in
def done (ret : Exit D) : Tail D :=
  match ret with
  | .result (.publish outs) i => resume outs i
  | _ => fun _ => match ret.ty with
    | none => ret.send (lit 0)
    | some _ => .error .invalidReturn

/-- The result is bound only after a successful return. -/
def invoke (entry : Entry) (arg : Eval) (dest : String) : Block :=
  ⟨[dest], fun s _ _ k => arg s fun i v => asWord v fun j t p => do
    check entry.arg.ty t
    let body ← k (pushVar ⟨dest,entry.ret⟩ (shift (i.comp j) s))
    return call (.inr (.inr (.extra (.invoke entry.code)))) p body,false⟩

set_option backward.match.sparseCases false in
mutual
  def stmts (slots : Slots) : List Stmt → Block
    | [] => ⟨[],fun s _ _ k => k s,false⟩
    | x :: xs => sequence (stmt slots x) (stmts slots xs)

  def stmt (slots : Slots) : Stmt → Block
    | .letDecl name ty x => setLocal name (expr slots x false) ty true
    | .assign .localVar name x => setLocal name (expr slots x false) none false
    | .assign .storage name x => setSlot slots name (expr slots x false)
    | .tstore e keys x => setTransient slots e keys (expr slots x false)
    | .storeMap n keys x => setMap slots n keys (expr slots x false)
    | .emit _ args => emitBlock slots args
    | .require x => ⟨[],fun s _ _ k => asCond (expr slots x false) s fun i guard => do
        return choose guard (← k (shift i s)) fail,false⟩
    | .ite c t f => branchBlock (expr slots c false) (stmts slots t) (stmts slots f)
    | .while c body => loopBlock (expr slots c false) (stmts slots body)
    | .for init c post body =>
      forBlock (stmts slots init) (expr slots c false) (stmts slots post) (stmts slots body)
    | .break => loopExit true
    | .continue => loopExit false
    | .external perm recv pay meth args ret =>
      typedBlock slots perm (expr slots recv false) (expr slots pay false) meth args ret
    | .raw kind recv pay ok data =>
      rawBlock slots kind (expr slots recv false) (expr slots pay false) ok data
    | .checked perm recv pay meth args ret err y n =>
      checkedBlock slots perm (expr slots recv false) (expr slots pay false) meth args ret err
        (stmts slots y) (stmts slots n)
    | .letGas name =>
      ⟨[name], fun s _ _ k => do
        return call (.inr (.inr (.extra .gas))) unit (← k (pushVar ⟨name,.uint256⟩ s)),false⟩
    | .return [] => ⟨[],fun s ret _ _ => done ret s,true⟩
    | .return [x] => returning (expr slots x false)
    | .return _ => ⟨[],fun _ _ _ _ => .error .invalidReturn,true⟩
    | .invoke entry x dest => invoke entry (expr slots x false) dest
    | .internalCall _ _ _ =>
      ⟨[],fun _ _ _ _ => .error (.unsupported "internal call outside shared dispatcher"),false⟩
end

/-- Check the body against the one-word private calling convention. The
projection rejects effects other than abort, loops and recursive calls. -/
def procedure (slots : Slots) (arg : Param) (ret : Ty) (xs : List Stmt) :
    Checked Procedure := do
  let out : Exit [W] := .result (.word ret) .here
  let t ← (stmts slots xs).run (pushVar arg (Γ := []) []) out .outside (done out)
  ofTerm t
where
  ofTerm : C [W] [W] → Checked Procedure
    | ⟨_,.keep .nil,_,.keep .nil,d⟩ =>
      match Procedure.extract d with
      | some p => .ok p.val
      | none => .error (.unsupported "callee outside scalar leaf fragment")
    | ⟨_,.skip .nil,_,_,_⟩ => .error (.unsupported "nonreturning procedure")
    | ⟨_,.keep .nil,_,.skip .nil,_⟩ => .error (.unsupported "unused procedure argument")

def body (c : ContractDecl) (f : FunctionDecl) (ret : Exit D) (s : Locals Γ) : Checked (C D Γ) :=
  (stmts c.storage f.body).run s ret .outside (done ret)

def decodeParams (c : ContractDecl) (f : FunctionDecl) (ret : Exit D) :
    List Param → Nat → {Γ : Ctx} → Locals Γ → Checked (C D Γ)
  | [], _, _, s => body c f ret s
  | x :: xs, off, _, s => do
    let tail ← decodeParams c f ret xs (off + 32) (pushVar x s)
    return call (.inl .calldataload) (lit off) (decoded x.ty tail)

def validateParams : List Param → Checked Unit
  | [] => .ok ()
  | p :: ps => if ps.any (fun q => p.name == q.name) then .error (.duplicate p.name)
    else validateParams ps

def validateSlots : Slots → Checked Unit
  | [] => .ok ()
  | s :: slots =>
    if s.slot ≥ Sonatina.wordMod then .error (.invalidSlot s.slot)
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

def validate (c : ContractDecl) : Checked Unit := do
  validateSlots c.storage
  validateFunctions c.functions
  validateTransitions c.transitions

def dispatch {A : Sonatina.Sequent.Ty Unit}
    (arm : TransitionDecl → Checked (C [A] [W,W])) (ts : List TransitionDecl)
    (otherwise : C [A] [W,W] := fail) : Checked (C [A] [W,W]) :=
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

def runtime {A : Sonatina.Sequent.Ty Unit} (c : ContractDecl)
    (arm : TransitionDecl → Checked (C [A] [W,W])) :
    Except SteleError (Sonatina.Sequent.ScopedCmd L [A] []) := do
  validate c
  if c.transitions.isEmpty then return TCmd.closed fail
  let d ← dispatch arm c.transitions
  let loaded := call (L := L) (.inl .calldataload) (lit 0) d
  let guard := branch (L := L) (prim .lt (pair (var .here) (lit 4))) fail loaded
  return TCmd.closed (call (.inl .calldatasize) unit guard)

end Internal
open Internal
variable {Γ D Δ : Ctx}

/-- The dispatcher for contracts with a single scalar result per entry.
Use the length-tagged dispatcher for a mixture of scalar and void returns. -/
def elaborate (c : ContractDecl) : Except SteleError (Sonatina.Sequent.ScopedCmd L [W] []) :=
  runtime c fun t => do
    if t.returnType.isNone then throw .invalidReturn
    decodeParams c t.toFunctionDecl (.scalar t.returnType .here) t.params 4 []

/-- Uniform ABI envelope. A void transition yields (0,0), a scalar one (32,x). -/
def elaborateABI (c : ContractDecl) : Except SteleError (Sonatina.Sequent.ScopedCmd L [Pair] []) :=
  runtime c fun t =>
    decodeParams c t.toFunctionDecl (.envelope t.returnType .here) t.params 4 []

def noArgs (c : ContractDecl) (f : Option FunctionDecl) : Checked (C [Pair] Γ) := do
  match f with
  | none => return fail
  | some t =>
    unless t.params.isEmpty && t.returnType.isNone do
      throw (.unsupported "expected no-argument void handler")
    body c t (.envelope none .here) []

/-- Only completely empty messages select receive. Short nonempty messages
and unrecognized selectors select fallback. ABI failures after a selector
match abort without consulting either handler. -/
def elaborateExtended (c : ExtendedDecl) :
    Checked (Sonatina.Sequent.ScopedCmd L [Pair] []) := do
  let r := c.toContractDecl
  validate r
  validateSlots c.transient
  validateParams c.immutables
  if c.transitions.isEmpty && c.fallback.isNone && c.receive.isNone then return TCmd.closed fail
  let short ← noArgs (Γ := [W]) r c.fallback
  let small ← match c.receive with
    | some f => do
      let yes ← noArgs (Γ := [W]) r (some f)
      pure (branch (L := L) (prim .iszero (var .here)) yes short)
    | none => pure short
  let d ← dispatch (fun t =>
    decodeParams r t.toFunctionDecl (.envelope t.returnType .here) t.params 4 [])
    r.transitions (← noArgs r c.fallback)
  let loaded := call (L := L) (.inl .calldataload) (lit 0) d
  let guard := branch (L := L) (prim .lt (pair (var .here) (lit 4))) small loaded
  return TCmd.closed (call (.inl .calldatasize) unit guard)

/-- Stele resolves an internal function before a callable public transition. -/
def lookupCallable (c : ContractDecl) (name : String) : Except SteleError FunctionDecl :=
  match c.functions.find? (fun f => f.name == name) with
  | some f => .ok f
  | none =>
    match c.transitions.find? (fun t => t.name == name) with
    | some t => .ok t.toFunctionDecl
    | none => .error (.unknownCallable name)

private def unary (f : FunctionDecl) : Checked Param :=
  match f.params with
  | [x] => .ok x
  | [] | _ :: _ :: _ => .error (.unsupported "shared calls require one argument")

private def routineBody (c : ContractDecl) (f : FunctionDecl) (x : Param) :
    Checked (Sonatina.Sequent.Command L [W] [W]) := do
  let d ← body c f (.scalar f.returnType .here) (pushVar x (Γ := []) [])
  exactOne d
where
  exactOne : C [W] [W] → Checked (Sonatina.Sequent.Command L [W] [W])
    | ⟨_, .keep .nil, _, .keep .nil, d⟩ => .ok d
    | ⟨_, .skip .nil, _, _, _⟩ => .error (.unsupported "nonreturning routine")
    | ⟨_, .keep .nil, _, .skip .nil, _⟩ => .error (.unsupported "unused routine argument")

/-- Produce one shared body. Its total verification certificate determines
the call contract when the consuming client constructs a CallTable. -/
def elaborateRoutine (c : ContractDecl) (name : String) :
    Except SteleError (Sonatina.Sequent.Command L [W] [W]) := do
  validate c
  let f ← lookupCallable c name
  if f.returnType.isNone then throw .invalidReturn
  routineBody c f (← unary f)

private structure Forward where
  selector : Nat
  resume : C [Pair] [W,W]

set_option backward.match.sparseCases false in
/-- Sharing a guard is safe here because both call entries execute the
same test of immutable callvalue before any other effect. -/
private def nonpayableHead : List Stmt → Bool
  | .require (.binary .eq (.env .callvalue) (.intLit 0)) :: _ => true
  | _ => false

set_option backward.match.sparseCases false in
private def forwarded (c : ContractDecl) (f : FunctionDecl) (x : Param) (ret : Ty)
    (t : TransitionDecl) : Checked Forward := do
  let arg ← unary t.toFunctionDecl
  check x.ty arg.ty
  let endAt : Exit [Pair] := .envelope t.returnType .here
  if t.name == f.name && !(c.functions.any (fun g => g.name == t.name)) then
    return ⟨t.selector,← endAt.send (var .here)⟩
  let tail := if nonpayableHead t.body && nonpayableHead f.body then t.body.drop 1 else t.body
  match tail with
  | .internalCall target [.var value] dest :: rest =>
    if target != f.name then throw (.unknownCallable target)
    if value != arg.name then throw (.unknownLocal value)
    let post ← (stmts c.storage rest).run (pushVar ⟨dest,ret⟩ (Γ := [W]) []) endAt .outside (done endAt)
    return ⟨t.selector,post⟩
  | _ => throw (.unsupported "transition must forward its unary argument to the shared routine")

private def known : List Forward → C [.one, Pair] [W,W]
  | [] => fail
  | arm :: arms =>
    branch (prim .eq (pair (var .here) (lit arm.selector))) (returnVal unit) (known arms)

private def resumeCall : List Forward → C [Pair] [W,W]
  | [] => fail
  | [arm] => arm.resume
  | arm :: b :: arms =>
    branch (prim .eq (pair (var (.there .here)) (lit arm.selector))) arm.resume (resumeCall (b :: arms))

private def withCalls : Sonatina.Sequent.SigHom L.Pure L.Eff Lc.Pure Lc.Eff :=
  ⟨id,Sum.inl⟩

private def liftC (x : C D Γ) : TCmd Lc D Γ :=
  ⟨_,x.thinD,_,x.thinG,x.term.mapSig withCalls⟩

private def liftP (x : P Γ) : TProd Lc W Γ :=
  ⟨_,x.thin,x.term.mapSig withCalls⟩

private def sharedDispatcher (x : Param) (arms : List Forward) :
    Sonatina.Sequent.ScopedCmd Lc [Pair] [] :=
  let ret := liftC (resumeCall arms)
  let invoke : TCmd Lc [Pair] [W,W,W] := call (.inr (.call ())) (var .here)
    (Sonatina.Frontend.renameInputs (.keep (.skip (.keep (.skip .nil)))) ret)
  let arg : TCmd Lc [Pair] [W,W,W] :=
    match x.ty with
    | .uint256 => invoke
    | .bool => require (.inl (.inr (.inr .revert)))
        (prim .lt (pair (var .here) (liftP (lit 2)))) invoke
    | .address => require (.inl (.inr (.inr .revert)))
        (prim .lt (pair (var .here) (liftP (lit (2^160))))) invoke
  let size : TProd Lc W [W,W] := var (.there .here)
  let decode : TCmd Lc [Pair] [W,W] :=
    branch (prim .lt (pair size (liftP (lit 36)))) (liftC fail)
      (require (.inl (.inr (.inr .revert)))
        (prim .lt (pair size (liftP (lit (2^255 + 4)))))
        (call (.inl (.inl .calldataload)) (liftP (lit 4)) arg))
  let dispatch := join (liftC (known arms)) (drop decode)
  let sel : TCmd Lc [Pair] [W,W] :=
    letBind (prim .div (pair (var .here) (liftP (lit (2^224)))))
      (Sonatina.Frontend.renameInputs (.keep (.skip (.keep .nil))) dispatch)
  let loaded := call (L := Lc) (.inl (.inl .calldataload)) (liftP (lit 0)) sel
  let guard := branch (L := Lc) (prim .lt (pair (var .here) (liftP (lit 4)))) (liftC fail) loaded
  TCmd.closed (call (.inl (.inl .calldatasize)) unit guard)

/-- Factor a dispatcher whose public entries share a unary call. Each
forwarder can have a distinct continuation. The selector is the only live
caller word across the call when multiple arms remain. -/
def elaborateShared (c : ContractDecl) (name : String) :
    Except SteleError (Sonatina.Sequent.ScopedCmd Lc [Pair] []) := do
  validate c
  let f ← lookupCallable c name
  let x ← unary f
  match f.returnType with
  | none => throw .invalidReturn
  | some t =>
    let _ ← routineBody c f x
    let arms ← c.transitions.mapM (forwarded c f x t)
    return sharedDispatcher x arms

end Frontend.Stele
