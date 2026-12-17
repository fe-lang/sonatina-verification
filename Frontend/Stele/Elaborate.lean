import Frontend.Stele.Syntax
import Frontend.Stele.Dialect
import Sonatina.Frontend

/-! # Scalar runtime elaboration

Each local carries its source type alongside a single word occurrence.
Expression continuations receive the weakening induced by effect replies.
Comparisons stay as sums until materialization in a local, storage or ABI
slot. Control flow threads only rebound locals through loop and join ports. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Stele
open Sonatina.Frontend Sonatina.Binding Prelude

private abbrev Ctx := Sonatina.Sequent.Ctx Unit
private abbrev P := TProd L W
private abbrev B := TProd L Bit
private abbrev C := TCmd L
private abbrev Checked := Except SteleError
private abbrev Locals (Γ : Ctx) := List (Param × Elem W Γ)
private abbrev Slots := List StorageDecl

variable {Γ D Δ : Ctx}

private def findVar (s : Locals Γ) (x : String) : Checked (Param × Elem W Γ) :=
  match s.find? (fun b => b.1.name == x) with
  | some v => .ok v
  | none => .error (.unknownLocal x)

private def shift (i : Thin Γ Δ) (s : Locals Γ) : Locals Δ :=
  s.map fun (p,x) => (p,i.embed x)

private def pushVar (v : Param) (s : Locals Γ) : Locals (W :: Γ) :=
  (v,.here) :: shift (.skip (Thin.id Γ)) (s.filter fun x => x.1.name != v.name)

private def slot (slots : Slots) (x : String) : Checked StorageDecl :=
  match slots.find? (fun b => b.name == x) with
  | some v => .ok v
  | none => .error (.unknownSlot x)

private def check (t a : Ty) : Checked Unit :=
  if t = a then .ok () else .error (.expected t a)

private def lit : Nat → P Γ
  | 0 => const .zero
  | 1 => const .one
  | n => const (.literal n)

private def fail : C D Γ := perform (.inr (.inr .revert)) unit absurd

private def enforce (p : B Γ) (d : C D Γ) := branch p d fail

/-- `inv` records whether true is represented by the left branch. -/
private inductive Value (Γ : Ctx) where
  | word (ty : Ty) (p : P Γ)
  | test (inv : Bool) (p : B Γ)

private def Value.guard : Value Γ → Checked (Bool × B Γ)
  | .test inv p => .ok (inv,p)
  | .word t p => do check .bool t; return (true,prim .iszero p)

private def choose (b : Bool × B Γ) (yes no : C D Γ) : C D Γ :=
  match b.1 with
  | false => branch b.2 yes no
  | true => branch b.2 no yes

private abbrev Next (Γ D : Ctx) := ∀ {Δ : Ctx}, Thin Γ Δ → Value Δ → Checked (C D Δ)
private abbrev Eval := ∀ {Γ D : Ctx}, Locals Γ → Next Γ D → Checked (C D Γ)

private def asWord (v : Value Γ)
    (k : ∀ {Δ : Ctx}, Thin Γ Δ → Ty → P Δ → Checked (C D Δ)) : Checked (C D Γ) :=
  match v with
  | .word t p => k (.id _) t p
  | .test inv b => do
    let body ← k (.skip (.id _)) .bool (var .here)
    return join (choose (inv,b) (returnVal (lit 1)) (returnVal (lit 0)))
      (Sonatina.Frontend.bind body)

private def asCond (e : Eval) (s : Locals Γ)
    (k : ∀ {Δ : Ctx}, Thin Γ Δ → Bool × B Δ → Checked (C D Δ)) : Checked (C D Γ) :=
  e s fun i x => do k i (← x.guard)

set_option backward.match.sparseCases false in
private def binary (op : BinaryOp) (checked : Bool) (t u : Ty) (a b : P Γ) (k : Next Γ D) :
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

private def strictOp (op : BinaryOp) (checked : Bool) (x y : Eval) : Eval :=
  fun s k => x s fun i a => asWord a fun j t l =>
    let ij := i.comp j
    y (shift ij s) fun m b => asWord b fun n u r =>
      let mn := m.comp n
      binary op checked t u (rename mn l) r fun p => k ((ij.comp mn).comp p)

/-- The right operand is evaluated only on the non-short-circuiting edge. -/
private def shortCircuit (isOr : Bool) (x y : Eval) : Eval :=
  fun s k => asCond x s fun i g => do
    let rhs ← asCond (D := W :: _) y (shift i s) fun _ c =>
      .ok (choose c (returnVal (lit 1)) (returnVal (lit 0)))
    let tail ← k (.skip i) (.word .bool (var .here))
    let d := if isOr then choose g (returnVal (lit 1)) rhs else choose g rhs (returnVal (lit 0))
    return join d (Sonatina.Frontend.bind tail)

private def decoded (t : Ty) (d : C D (W :: Γ)) : C D (W :: Γ) :=
  match t with
  | .uint256 => d
  | .bool => enforce (prim .lt (pair (var .here) (lit 2))) d
  | .address => enforce (prim .lt (pair (var .here) (lit (2^160)))) d

private def request (op : L.Eff .one W) (ty : Ty) : Eval :=
  fun {_ _} _ k => do return call op unit (decoded ty (← k (.skip (.id _)) (.word ty (var .here))))

/-- A checked affine expression with positive literal multiplier admits
one bound on the input. The constants are evaluated as naturals. -/
private def affine (x : Eval) (a b : Nat) : Eval :=
  fun s k => x s fun i v => asWord v fun j t p => do
    check .uint256 t
    let limit := (Sonatina.wordMod - 1 - b) / a + 1
    let r := prim (L := L) .add (pair (prim .mul (pair p (lit a))) (lit b))
    let d ← k (i.comp j) (.word .uint256 r)
    return if b ≥ Sonatina.wordMod then fail else
      if a == 0 || limit == Sonatina.wordMod then d else
        enforce (prim .lt (pair p (lit limit))) d

set_option backward.match.sparseCases false in
private def scalarLeaf : Expr → Bool
  | .intLit n => decide (n < Sonatina.wordMod)
  | .var _ | .env _ | .storage _ | .inRange _ _ => true
  | _ => false

set_option backward.match.sparseCases false in
/-- Stele's range check observes the final mathematical integer. Testing
every intermediate word would be wrong if a later operator could bring
an overflowed value back into range. Admit scalar operands, explicit inner
checks, and the nonnegative affine form with a single exact bound. -/
private def checkable : Expr → Bool
  | .binary .add (.binary .mul x (.intLit _)) (.intLit _) => scalarLeaf x
  | .binary _ a b => scalarLeaf a && scalarLeaf b
  | _ => true

set_option backward.match.sparseCases false in
private def expr (slots : Slots) : Expr → Bool → Eval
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
    let v ← slot slots x
    return call (.inr (.inl .load)) (lit v.slot)
      (decoded v.ty (← k (.skip (.id _)) (.word v.ty (var .here))))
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

private abbrev Tail (D : Ctx) := ∀ {Γ}, Locals Γ → Checked (C D Γ)

private def frame : List Param → Sonatina.Sequent.Ty Unit
  | [] => .one
  | [_] => W
  | _ :: b :: rest => .tensor W (frame (b :: rest))

private def field (v : Param) (s : Locals Γ) : Checked (P Γ) := do
  let x ← findVar s v.name
  check v.ty x.1.ty
  return var x.2

private def pack (s : Locals Γ) : (vs : List Param) → Checked (TProd L (frame vs) Γ)
  | [] => .ok unit
  | [v] => field v s
  | v :: b :: vs => do return pair (← field v s) (← pack s (b :: vs))

private def unpack (k : Tail D) :
    (vs : List Param) → {Γ : Ctx} → Locals Γ → Checked (TCons L (frame vs) D Γ)
  | [], _, s => do return drop (← k s)
  | [v], _, s => do return Sonatina.Frontend.bind (← k (pushVar v s))
  | [v,w], _, s => do return splitPair (← k (pushVar v (pushVar w s)))
  | v :: w :: u :: vs, Γ, s => do
    let t := frame (w :: u :: vs)
    let scope := pushVar v (shift (.skip (x := t) (Thin.id Γ)) s)
    let tail ← unpack k (w :: u :: vs) scope
    return splitPair (cut (var (.there .here)) tail)

private def resume (vs : List Param) (i : Elem (frame vs) D) : Tail D :=
  fun s => do return cut (← pack s vs) (covar i)

private inductive Exit (D : Ctx) where
  | scalar (t : Option Ty) (i : Elem W D)
  | envelope (t : Option Ty) (i : Elem Pair D)

private def Exit.ty : Exit D → Option Ty
  | .scalar ty _ | .envelope ty _ => ty

private def Exit.lift {a} : Exit D → Exit (a :: D)
  | .scalar t i => .scalar t (.there i)
  | .envelope t i => .envelope t (.there i)

private def Exit.send (ret : Exit D) (p : P Γ) : C D Γ :=
  match ret with
  | .scalar _ i => cut p (covar i)
  | .envelope t i => cut (pair (lit (if t.isSome then 32 else 0)) p) (covar i)

private structure Block where
  writes : List String
  run : ∀ {Γ D}, Locals Γ → Exit D → Tail D → Checked (C D Γ)
  returns : Bool

private def sequence (x y : Block) : Block :=
  ⟨x.writes ++ y.writes, fun s ret k => x.run s ret fun t => y.run t ret k,x.returns || y.returns⟩

private def locals (names : List String) (s : Locals Γ) : List Param :=
  (s.filter fun p => names.contains p.1.name).map Prod.fst

private def branchBlock (test : Eval) (yes no : Block) : Block :=
  ⟨yes.writes ++ no.writes, fun s ret k => asCond test s fun i cond => do
    let scope := shift i s
    if yes.returns && no.returns then
      return choose cond (← yes.run scope ret k) (← no.run scope ret k)
    let vs := locals (yes.writes ++ no.writes) scope
    let tail ← unpack k vs scope
    let left ← yes.run scope (ret.lift (a := frame vs)) (resume vs .here)
    let right ← no.run scope ret.lift (resume vs .here)
    return join (choose cond left right) tail,yes.returns && no.returns⟩

private def loopBlock (test : Eval) (body : Block) : Block :=
  ⟨body.writes, fun s ret k => do
    let vs := locals body.writes s
    let init ← pack s vs
    let tail ← unpack k vs s
    let back := ret.lift (a := frame vs) |>.lift (a := frame vs)
    let step ← unpack (D := frame vs :: frame vs :: _) (fun t =>
      asCond test t fun i cond => do
        let scope := shift i t
        let next ← body.run scope back (resume vs .here)
        let done ← resume vs (.there .here) scope
        return choose cond next done) vs s
    return join (loop init step) tail,false⟩

set_option backward.match.sparseCases false in
private def setLocal (x : String) (value : Eval) (asType : Option Ty) (decl : Bool) : Block :=
  ⟨[x], fun s _ k => value s fun i v => asWord v fun j t p => do
    if !decl then check (← findVar s x).1.ty t
    if let some ty := asType then check ty t
    return letBind p (← k (pushVar ⟨x,t⟩ (shift (i.comp j) s))),false⟩

private def setSlot (slots : Slots) (name : String) (value : Eval) : Block :=
  ⟨[], fun s _ k => value s fun i v => asWord v fun j t p => do
    let entry ← slot slots name
    check entry.ty t
    return perform (.inr (.inl .store)) (pair (lit entry.slot) p)
      (drop (← k (shift (i.comp j) s))),false⟩

set_option backward.match.sparseCases false in
private def returning (x : Eval) : Block :=
  ⟨[], fun s ret _ => x s fun _ v => asWord v fun _ t p => do
    let some r := ret.ty | throw .invalidReturn
    check r t
    return ret.send p,true⟩

private def done (ret : Exit D) : Tail D :=
  fun _ => match ret.ty with
  | none => .ok (ret.send (lit 0))
  | some _ => .error .invalidReturn

set_option backward.match.sparseCases false in
mutual
  private def stmts (slots : Slots) : List Stmt → Block
    | [] => ⟨[],fun s _ k => k s,false⟩
    | x :: xs => sequence (stmt slots x) (stmts slots xs)

  private def stmt (slots : Slots) : Stmt → Block
    | .letDecl name ty x => setLocal name (expr slots x false) ty true
    | .assign .localVar name x => setLocal name (expr slots x false) none false
    | .assign .storage name x => setSlot slots name (expr slots x false)
    | .require x => ⟨[],fun s _ k => asCond (expr slots x false) s fun i guard => do
        return choose guard (← k (shift i s)) fail,false⟩
    | .ite c t f => branchBlock (expr slots c false) (stmts slots t) (stmts slots f)
    | .while c body => loopBlock (expr slots c false) (stmts slots body)
    | .return [] => ⟨[],fun s ret _ => done ret s,true⟩
    | .return [x] => returning (expr slots x false)
    | .return _ => ⟨[],fun _ _ _ => .error .invalidReturn,true⟩
    | .internalCall _ _ _ =>
      ⟨[],fun _ _ _ => .error (.unsupported "internal call outside shared dispatcher"),false⟩
end

private def body (c : ContractDecl) (f : FunctionDecl) (ret : Exit D) (s : Locals Γ) : Checked (C D Γ) :=
  (stmts c.storage f.body).run s ret (done ret)

private def decodeParams (c : ContractDecl) (f : FunctionDecl) (ret : Exit D) :
    List Param → Nat → {Γ : Ctx} → Locals Γ → Checked (C D Γ)
  | [], _, _, s => body c f ret s
  | x :: xs, off, _, s => do
    let tail ← decodeParams c f ret xs (off + 32) (pushVar x s)
    return call (.inl .calldataload) (lit off) (decoded x.ty tail)

private def validateParams : List Param → Checked Unit
  | [] => .ok ()
  | p :: ps => if ps.any (fun q => p.name == q.name) then .error (.duplicate p.name)
    else validateParams ps

private def validateSlots : Slots → Checked Unit
  | [] => .ok ()
  | s :: slots =>
    if s.slot ≥ Sonatina.wordMod then .error (.invalidSlot s.slot)
    else if slots.any (fun t => s.slot == t.slot || s.name == t.name) then .error (.duplicate s.name)
    else validateSlots slots

private def validateTransitions : List TransitionDecl → Checked Unit
  | [] => .ok ()
  | t :: ts => do
    if t.selector ≥ 2^32 || ts.any (fun u => u.selector == t.selector) then
      throw (.invalidSelector t.selector)
    if ts.any (fun u => u.name == t.name) then throw (.duplicate t.name)
    validateParams t.params
    validateTransitions ts

private def validateFunctions : List FunctionDecl → Checked Unit
  | [] => .ok ()
  | f :: fs => do
    if fs.any (fun g => g.name == f.name) then throw (.duplicate f.name)
    validateParams f.params
    validateFunctions fs

private def validate (c : ContractDecl) : Checked Unit := do
  validateSlots c.storage
  validateFunctions c.functions
  validateTransitions c.transitions

private def dispatch {A : Sonatina.Sequent.Ty Unit}
    (arm : TransitionDecl → Checked (C [A] [W,W])) : List TransitionDecl → Checked (C [A] [W,W])
  | [] => .ok fail
  | t :: ts => do
    let size : P [W,W] := var (.there .here)
    let selector := prim (L := L) .div (pair (var .here) (lit (2^224)))
    let dec ← arm t
    -- The modern decoder compares the argument length as a signed
    -- word. Trailing data is valid, a negative argument length is not.
    let yes := if t.params.isEmpty then dec else
      branch (prim .lt (pair size (lit (4 + 32 * t.params.length)))) fail
        (enforce (prim .lt (pair size (lit (2^255 + 4)))) dec)
    return branch (prim .eq (pair selector (lit t.selector))) yes (← dispatch arm ts)

private def runtime {A : Sonatina.Sequent.Ty Unit} (c : ContractDecl)
    (arm : TransitionDecl → Checked (C [A] [W,W])) :
    Except SteleError (Sonatina.Sequent.Command L [A] []) := do
  validate c
  let d ← dispatch arm c.transitions
  let loaded := call (L := L) (.inl .calldataload) (lit 0) d
  let guard := branch (L := L) (prim .lt (pair (var .here) (lit 4))) fail loaded
  return TCmd.closed (call (.inl .calldatasize) unit guard)

/-- The dispatcher for contracts with a single scalar result per entry.
Use the length-tagged dispatcher for a mixture of scalar and void returns. -/
def elaborate (c : ContractDecl) : Except SteleError (Sonatina.Sequent.Command L [W] []) :=
  runtime c fun t => do
    if t.returnType.isNone then throw .invalidReturn
    decodeParams c t.toFunctionDecl (.scalar t.returnType .here) t.params 4 []

/-- Uniform ABI envelope. A void transition yields (0,0), a scalar one (32,x). -/
def elaborateABI (c : ContractDecl) : Except SteleError (Sonatina.Sequent.Command L [Pair] []) :=
  runtime c fun t =>
    decodeParams c t.toFunctionDecl (.envelope t.returnType .here) t.params 4 []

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
    | ⟨_, .keep .nil, d⟩ => .ok d
    | ⟨_, .skip .nil, _⟩ => .error (.unsupported "unused routine argument")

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
    return ⟨t.selector,endAt.send (var .here)⟩
  let tail := if nonpayableHead t.body && nonpayableHead f.body then t.body.drop 1 else t.body
  match tail with
  | .internalCall target [.var value] dest :: rest =>
    if target != f.name then throw (.unknownCallable target)
    if value != arg.name then throw (.unknownLocal value)
    let post ← (stmts c.storage rest).run (pushVar ⟨dest,ret⟩ (Γ := [W]) []) endAt (done endAt)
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
  ⟨_,x.thin,x.term.mapSig withCalls⟩

private def liftP (x : P Γ) : TProd Lc W Γ :=
  ⟨_,x.thin,x.term.mapSig withCalls⟩

private def sharedDispatcher (x : Param) (arms : List Forward) :
    Sonatina.Sequent.Command Lc [Pair] [] :=
  let ret := liftC (resumeCall arms)
  let invoke : TCmd Lc [Pair] [W,W,W] := call (.inr (.call ())) (var .here)
    (Sonatina.Frontend.rename (.keep (.skip (.keep (.skip .nil)))) ret)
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
      (Sonatina.Frontend.rename (.keep (.skip (.keep .nil))) dispatch)
  let loaded := call (L := Lc) (.inl (.inl .calldataload)) (liftP (lit 0)) sel
  let guard := branch (L := Lc) (prim .lt (pair (var .here) (liftP (lit 4)))) (liftC fail) loaded
  TCmd.closed (call (.inl (.inl .calldatasize)) unit guard)

/-- Factor a dispatcher whose public entries share a unary call. Each
forwarder can have a distinct continuation. The selector is the only live
caller word across the call when multiple arms remain. -/
def elaborateShared (c : ContractDecl) (name : String) :
    Except SteleError (Sonatina.Sequent.Command Lc [Pair] []) := do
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
