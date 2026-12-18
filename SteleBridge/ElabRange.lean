import SteleBridge.ElabBinary
import SteleBridge.ElabShort
import SteleBridge.ElabLeaf

/-! # Applying a range check to a scalar result -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

/-- A checked binary expression can already have discharged the guard.
Otherwise the elaborator's explicit type check forces a canonical uint. -/
def Range (w : Context) (e : Expr) : Prop :=
  ∃ x, (x = source e ∨ x = .inRange Arithmetic.uint256 (source e)) ∧
    Sim w (expr w.slots e true) x

theorem wrapSim {w : Context} {e : Expr} (mode : Bool) (sub : checkable e = true → Range w e) :
    Sim w (expr w.slots (.inRange .uint256 e) mode) (source (.inRange .uint256 e)) := by
  intro Γ D s ρ sync k d fuel out ok run
  change (match checkable e with
    | false => Except.error (SteleError.unsupported "unbounded intermediate in checked expression")
    | true => expr w.slots e true s fun i v => asWord v fun j t p => do
        check .uint256 t
        k (i.comp j) (.word t p)) = .ok d at ok
  cases valid : checkable e <;> rw [valid] at ok
  · cases ok
  obtain ⟨x,tag,sim⟩ := sub valid
  dsimp only at ok
  rcases sim s ρ sync _ d fuel out ok run with ⟨err,stop⟩ | ⟨Δ,i,v,d',ρ',X,kv,si,hx,rep,path⟩
  · left
    refine ⟨?_,stop⟩
    rcases tag with rfl|rfl
    · rw [srcRange,Stele.evalExpr?.eq_26,err]; rfl
    · exact err
  dsimp only at kv
  obtain ⟨_,j,t,p,body,ρ'',kp,sj,word,last⟩ := asWord_ok (w := w) rep kv path
  cases t <;> try cases kp
  refine .inr ⟨_,i.comp j,.word .uint256 p,body,ρ'',X,kp,
    by rw [Thin.selectComp,sj,si],?_,word,last⟩
  rcases tag with rfl|rfl
  · rw [srcRange]
    rw [word.nat] at hx ⊢
    erw [Arithmetic.inRange _ hx,if_pos]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr word.1⟩
  · exact hx

theorem openBinary {w : Context} {o : BinaryOp} {x y : Expr}
    (quiet : arithmetic o = false)
    (l : Sim w (expr w.slots x false) (source x))
    (r : Sim w (expr w.slots y false) (source y)) :
    Sim w (expr w.slots (.binary o x y) false) (source (.binary o x y)) := by
  by_cases a : o = .and
  · subst o; exact shortSim false l r
  by_cases b : o = .or
  · subst o; exact shortSim true l r
  have ok : Sim w (strictOp o false (expr w.slots x false) (expr w.slots y false)) (binarySource o (source x) (source y)) := strictSim (checked := false) a b (by simp [quiet]) l r
  rw [binarySource,if_neg (by simp [quiet])] at ok
  cases o <;> first | contradiction | exact ok

theorem rangedBinary {w : Context} {o : BinaryOp} {x y : Expr}
    (leaf : scalarLeaf x = true)
    (l : Sim w (expr w.slots x true) (source x))
    (r : Sim w (expr w.slots y true) (source y))
    (l' : Sim w (expr w.slots x false) (source x))
    (r' : Sim w (expr w.slots y false) (source y)) : Range w (.binary o x y) := by
  by_cases a : o = .and
  · subst o; exact ⟨_,.inl rfl,shortSim false l' r'⟩
  by_cases b : o = .or
  · subst o; exact ⟨_,.inl rfl,shortSim true l' r'⟩
  refine ⟨binarySource o (source x) (source y),?_,?_⟩
  · rw [binarySource]
    split
    · exact .inr rfl
    · exact .inl rfl
  · intro Γ D
    have ok : Sim w (strictOp o true (expr w.slots x true) (expr w.slots y true)) (binarySource o (source x) (source y)) := strictSim (checked := true) a b (fun _ => rfl) l r
    cases o
    · cases x <;> first | contradiction | exact ok
    all_goals first | contradiction | exact ok

end SteleBridge.Elab
