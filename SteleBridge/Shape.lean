import SteleBridge.Arithmetic

/-! # Recovering scalar expressions after successful ingestion -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Frontend.Stele

def bin : BinaryOp → Stele.BinaryOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .and => .and
  | .or => .or

mutual
def source : Expr → Stele.Expr
  | .intLit n => .intLit n
  | .boolLit b => .boolLit b
  | .var x => .var x
  | .env .caller => .env .caller
  | .env .callvalue => .env .callvalue
  | .storage x => .storage { base := x }
  | .mapped n xs => .storage ⟨n,sourceKeys xs⟩
  | .unary .not x => .unary .not (source x)
  | .binary op x y => .binary (bin op) (source x) (source y)
  | .inRange _ e => .inRange Arithmetic.uint256 (source e)

def sourceKeys : Keys → List Stele.StorageRefStep
  | .nil => []
  | .cons x xs => .mindex (source x) :: sourceKeys xs
end

private theorem integer {i t} (h : Ingest.integer i = .ok t) :
    i = Arithmetic.uint256 ∧ t = .uint256 := by
  cases i with
  | sint => cases h
  | uint n =>
    by_cases good : n.val = 256
    · change (if n.val = 256 then Except.ok Ty.uint256 else .error "expected uint256") = Except.ok t at h
      rw [if_pos good] at h
      cases h
      exact ⟨congrArg ABI.IntType.uint (Subtype.ext (by assumption)), rfl⟩
    · change (if n.val = 256 then Except.ok Ty.uint256 else .error "expected uint256") = Except.ok t at h
      rw [if_neg good] at h
      cases h

private theorem op {b o} (h : Ingest.binary b = .ok o) : b = bin o := by
  cases b <;> cases h <;> rfl

mutual
theorem shape {e : Stele.Expr} {a : Expr} (ing : Ingest.expr e = .ok a) :
    e = source a := by
  cases e <;> try cases ing
  all_goals try rfl
  case intLit n =>
    cases n with
    | negSucc => cases ing
    | ofNat n =>
      change (if n < Nat.pow 2 256 then Except.ok (Expr.intLit n) else .error "integer literal outside uint256") = Except.ok a at ing
      split at ing <;> cases ing
      rfl
  case env v => cases v <;> cases ing <;> rfl
  case storage r =>
    rcases r with ⟨n,_|⟨x,xs⟩⟩
    · cases ing; rfl
    · change (Expr.mapped n <$> Ingest.keys (x::xs)) = .ok a at ing
      cases h : Ingest.keys (x::xs) <;> rw [h] at ing <;> cases ing
      rw [shapeKeys h]; rfl
  case inRange i x =>
    change (do return Expr.inRange (← Ingest.integer i) (← Ingest.expr x)) = Except.ok a at ing
    cases hi : Ingest.integer i <;> rw [hi] at ing
    · cases ing
    cases hx : Ingest.expr x <;> rw [hx] at ing <;> cases ing
    rw [(integer hi).1, shape hx]; rfl
  case unary o x =>
    cases o <;> try cases ing
    change (Expr.unary .not <$> Ingest.expr x) = Except.ok a at ing
    cases hx : Ingest.expr x <;> rw [hx] at ing <;> cases ing
    rw [shape hx]; rfl
  case binary o x y =>
    change (do return Expr.binary (← Ingest.binary o) (← Ingest.expr x) (← Ingest.expr y)) = Except.ok a at ing
    cases ho : Ingest.binary o <;> rw [ho] at ing
    · cases ing
    cases hx : Ingest.expr x <;> rw [hx] at ing
    · cases ing
    cases hy : Ingest.expr y <;> rw [hy] at ing <;> cases ing
    rw [op ho,shape hx,shape hy]; rfl

theorem shapeKeys {steps : List Stele.StorageRefStep} {xs : Keys}
    (h : Ingest.keys steps = .ok xs) : steps = sourceKeys xs := by
  cases steps with
  | nil => cases h; rfl
  | cons step rest =>
    cases step with
    | mindex x =>
      change (do return Keys.cons (← Ingest.expr x) (← Ingest.keys rest)) = Except.ok xs at h
      cases a : Ingest.expr x <;> rw [a] at h
      · cases h
      cases b : Ingest.keys rest <;> rw [b] at h <;> cases h
      rw [shape a, shapeKeys b]; rfl
    | _ => cases h
end

end SteleBridge.Elab
