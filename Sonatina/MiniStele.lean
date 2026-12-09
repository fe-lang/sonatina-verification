import Sonatina.Word

/-!
# MiniStele: a source language of contracts on 256-bit words

MiniStele has local variables that hold words, storage slots, storage arrays with a bound, the
value of the call, `require`, conditionals, and `while` loops. Its semantics is defined on the
syntax alone, with no reference to the intermediate representations.

- `evalSExpr` is the value of an expression. It reads the storage and does not change it. The
  value is `none` when the expression reverts: a division or a remainder by `0`, or a read of
  an array at an index that is not below its bound. A conditional expression evaluates only
  the arm that its condition takes.
- `ExecSStmt` is the big-step relation of a statement on the local variables and the storage.
  The result is `none` when the statement reverts: an expression that reverts, a `require` of
  the word `0`, or a write of an array at an index that is not below its bound.
- `runSStmt` is a run of a statement with a bound on the rounds of each loop. Each of its
  results is a result of `ExecSStmt` (`runSStmt_sound`).
- `SFun` is a function: parameters, local variables, a body, and the local variables whose
  values it returns. `SFun.Exec` is the big-step relation of a call, and `SFun.run` is its
  run with a bound on the rounds of each loop.

The arithmetic is modulo `2^256`.
-/

set_option autoImplicit false

namespace Sonatina.MiniStele

/-- The binary operators. -/
inductive SBinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | eq
  | lt
  | gt
  deriving DecidableEq, Repr

/-- The expressions. -/
inductive SExpr where
  /-- A literal word. -/
  | lit (n : Nat)
  /-- The local variable `v`. -/
  | var (v : Nat)
  | bin (op : SBinOp) (lhs rhs : SExpr)
  /-- The value of one arm: the first when the condition is not `0`. -/
  | ite (cond onTrue onFalse : SExpr)
  /-- The value of the call. -/
  | callvalue
  /-- The word of the storage slot `k`. -/
  | sload (k : Nat)
  /-- The word at an index of the array of `len` slots from `base`. -/
  | aload (base len : Nat) (idx : SExpr)
  deriving DecidableEq, Repr

/-- The statements. -/
inductive SStmt where
  | skip
  | assign (v : Nat) (e : SExpr)
  | sstore (k : Nat) (e : SExpr)
  | astore (base len : Nat) (idx e : SExpr)
  | require (cond : SExpr)
  | seq (s₁ s₂ : SStmt)
  | ifElse (cond : SExpr) (onTrue onFalse : SStmt)
  | whileLoop (cond : SExpr) (body : SStmt)
  deriving DecidableEq, Repr

/-- The storage of a contract: the word of each slot, and the words of each array by index. -/
structure Store where
  slot : Nat → Nat
  arr : Nat → Nat → Nat → Nat

/-- The storage with the word `v` at the slot `k`. -/
def Store.setSlot (σ : Store) (k v : Nat) : Store :=
  { σ with slot := fun j => if j = k then v else σ.slot j }

/-- The storage with the word `v` at the index `i` of the array of `len` slots from `base`. -/
def Store.setArr (σ : Store) (base len i v : Nat) : Store :=
  { σ with
    arr := fun b n =>
      if b = base ∧ n = len then fun j => if j = i then v else σ.arr base len j
      else σ.arr b n }

/-- The element `i` of a list, or `0`. -/
def lookup : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => lookup xs i

/-- A list with `v` at the place `i`, when the list has the place. -/
def update {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: update xs i v

/-- The value of a binary operator; `none` is a division or a remainder by `0`. -/
def evalSBinOp (op : SBinOp) (a b : Nat) : Option Nat :=
  match op with
  | .add => some (wrap256 (a + b))
  | .sub => some (wrap256 (a + wordMod - b))
  | .mul => some (wrap256 (a * b))
  | .div => if b = 0 then none else some (a / b)
  | .mod => if b = 0 then none else some (a % b)
  | .eq => some (if a = b then 1 else 0)
  | .lt => some (if a < b then 1 else 0)
  | .gt => some (if b < a then 1 else 0)

/-- The value of an expression in a call with the value `cv`, on the storage `σ` and the local
variables `env`; `none` when the expression reverts. -/
def evalSExpr (cv : Nat) (σ : Store) (env : List Nat) : SExpr → Option Nat
  | .lit n => some (wrap256 n)
  | .var v => some (lookup env v)
  | .bin op l r =>
      match evalSExpr cv σ env l with
      | none => none
      | some a =>
          match evalSExpr cv σ env r with
          | none => none
          | some b => evalSBinOp op a b
  | .ite c t f =>
      match evalSExpr cv σ env c with
      | none => none
      | some x => if x = 0 then evalSExpr cv σ env f else evalSExpr cv σ env t
  | .callvalue => some (wrap256 cv)
  | .sload k => some (σ.slot k)
  | .aload base len idx =>
      match evalSExpr cv σ env idx with
      | none => none
      | some i => if i < len then some (σ.arr base len i) else none

/-- The big-step relation of a statement in a call with the value `cv`; the result `none` is a
revert. -/
inductive ExecSStmt (cv : Nat) : SStmt → List Nat → Store → Option (List Nat × Store) → Prop where
  | skip {env σ} : ExecSStmt cv .skip env σ (some (env, σ))
  | assign_ok {v e env σ x} :
      evalSExpr cv σ env e = some x →
      ExecSStmt cv (.assign v e) env σ (some (update env v x, σ))
  | assign_revert {v e env σ} :
      evalSExpr cv σ env e = none →
      ExecSStmt cv (.assign v e) env σ none
  | sstore_ok {k e env σ x} :
      evalSExpr cv σ env e = some x →
      ExecSStmt cv (.sstore k e) env σ (some (env, σ.setSlot k x))
  | sstore_revert {k e env σ} :
      evalSExpr cv σ env e = none →
      ExecSStmt cv (.sstore k e) env σ none
  | astore_ok {base len idx e env σ i x} :
      evalSExpr cv σ env idx = some i →
      evalSExpr cv σ env e = some x →
      i < len →
      ExecSStmt cv (.astore base len idx e) env σ (some (env, σ.setArr base len i x))
  | astore_revert_idx {base len idx e env σ} :
      evalSExpr cv σ env idx = none →
      ExecSStmt cv (.astore base len idx e) env σ none
  | astore_revert_val {base len idx e env σ i} :
      evalSExpr cv σ env idx = some i →
      evalSExpr cv σ env e = none →
      ExecSStmt cv (.astore base len idx e) env σ none
  | astore_revert_bound {base len idx e env σ i x} :
      evalSExpr cv σ env idx = some i →
      evalSExpr cv σ env e = some x →
      ¬ i < len →
      ExecSStmt cv (.astore base len idx e) env σ none
  | require_ok {c env σ x} :
      evalSExpr cv σ env c = some x →
      x ≠ 0 →
      ExecSStmt cv (.require c) env σ (some (env, σ))
  | require_revert_expr {c env σ} :
      evalSExpr cv σ env c = none →
      ExecSStmt cv (.require c) env σ none
  | require_revert_zero {c env σ} :
      evalSExpr cv σ env c = some 0 →
      ExecSStmt cv (.require c) env σ none
  | seq_ok {s₁ s₂ env σ env₁ σ₁ res} :
      ExecSStmt cv s₁ env σ (some (env₁, σ₁)) →
      ExecSStmt cv s₂ env₁ σ₁ res →
      ExecSStmt cv (.seq s₁ s₂) env σ res
  | seq_revert {s₁ s₂ env σ} :
      ExecSStmt cv s₁ env σ none →
      ExecSStmt cv (.seq s₁ s₂) env σ none
  | if_true {c t f env σ x res} :
      evalSExpr cv σ env c = some x →
      x ≠ 0 →
      ExecSStmt cv t env σ res →
      ExecSStmt cv (.ifElse c t f) env σ res
  | if_false {c t f env σ res} :
      evalSExpr cv σ env c = some 0 →
      ExecSStmt cv f env σ res →
      ExecSStmt cv (.ifElse c t f) env σ res
  | if_revert {c t f env σ} :
      evalSExpr cv σ env c = none →
      ExecSStmt cv (.ifElse c t f) env σ none
  | while_false {c body env σ} :
      evalSExpr cv σ env c = some 0 →
      ExecSStmt cv (.whileLoop c body) env σ (some (env, σ))
  | while_revert_cond {c body env σ} :
      evalSExpr cv σ env c = none →
      ExecSStmt cv (.whileLoop c body) env σ none
  | while_step_ok {c body env σ x env₁ σ₁ res} :
      evalSExpr cv σ env c = some x →
      x ≠ 0 →
      ExecSStmt cv body env σ (some (env₁, σ₁)) →
      ExecSStmt cv (.whileLoop c body) env₁ σ₁ res →
      ExecSStmt cv (.whileLoop c body) env σ res
  | while_step_revert {c body env σ x} :
      evalSExpr cv σ env c = some x →
      x ≠ 0 →
      ExecSStmt cv body env σ none →
      ExecSStmt cv (.whileLoop c body) env σ none

theorem length_update {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    (update xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => congrArg Nat.succ (length_update xs i v)

/-- A statement keeps the number of the local variables. -/
theorem ExecSStmt.length_eq {cv : Nat} {s : SStmt} {env : List Nat} {σ : Store}
    {res : Option (List Nat × Store)} (h : ExecSStmt cv s env σ res) :
    ∀ {env' : List Nat} {σ' : Store}, res = some (env', σ') → env'.length = env.length := by
  induction h with
  | skip => intro _ _ hres; cases hres; rfl
  | assign_ok _ => intro _ _ hres; cases hres; exact length_update ..
  | assign_revert _ => intro _ _ hres; cases hres
  | sstore_ok _ => intro _ _ hres; cases hres; rfl
  | sstore_revert _ => intro _ _ hres; cases hres
  | astore_ok _ _ _ => intro _ _ hres; cases hres; rfl
  | astore_revert_idx _ => intro _ _ hres; cases hres
  | astore_revert_val _ _ => intro _ _ hres; cases hres
  | astore_revert_bound _ _ _ => intro _ _ hres; cases hres
  | require_ok _ _ => intro _ _ hres; cases hres; rfl
  | require_revert_expr _ => intro _ _ hres; cases hres
  | require_revert_zero _ => intro _ _ hres; cases hres
  | seq_ok _ _ ih₁ ih₂ => intro _ _ hres; exact (ih₂ hres).trans (ih₁ rfl)
  | seq_revert _ _ => intro _ _ hres; cases hres
  | if_true _ _ _ ih => intro _ _ hres; exact ih hres
  | if_false _ _ ih => intro _ _ hres; exact ih hres
  | if_revert _ => intro _ _ hres; cases hres
  | while_false _ => intro _ _ hres; cases hres; rfl
  | while_revert_cond _ => intro _ _ hres; cases hres
  | while_step_ok _ _ _ _ ih₁ ih₂ => intro _ _ hres; exact (ih₂ hres).trans (ih₁ rfl)
  | while_step_revert _ _ _ _ => intro _ _ hres; cases hres

/-- A loop whose condition is `0` gives its state. -/
theorem ExecSStmt.while_zero {cv : Nat} {c : SExpr} {body : SStmt} {env : List Nat} {σ : Store}
    {res : Option (List Nat × Store)} (h : ExecSStmt cv (.whileLoop c body) env σ res)
    (hc : evalSExpr cv σ env c = some 0) : res = some (env, σ) := by
  cases h with
  | while_false _ => rfl
  | while_revert_cond hc' => rw [hc] at hc'; cases hc'
  | while_step_ok hc' hx _ _ => rw [hc] at hc'; cases hc'; exact absurd rfl hx
  | while_step_revert hc' hx _ => rw [hc] at hc'; cases hc'; exact absurd rfl hx

/-- A loop whose condition reverts gives a revert. -/
theorem ExecSStmt.while_none {cv : Nat} {c : SExpr} {body : SStmt} {env : List Nat} {σ : Store}
    {res : Option (List Nat × Store)} (h : ExecSStmt cv (.whileLoop c body) env σ res)
    (hc : evalSExpr cv σ env c = none) : res = none := by
  cases h with
  | while_false hc' => rw [hc] at hc'; cases hc'
  | while_revert_cond _ => rfl
  | while_step_ok hc' _ _ _ => rw [hc] at hc'; cases hc'
  | while_step_revert _ _ _ => rfl

/-! ### An executable run -/

/-- A loop with at most `n` rounds, from the value of its condition and the run of its body.
The result is `none` when the condition is not `0` after `n` rounds. -/
def runLoop (cond : List Nat → Store → Option Nat)
    (body : List Nat → Store → Option (Option (List Nat × Store))) :
    Nat → List Nat → Store → Option (Option (List Nat × Store))
  | 0, env, σ =>
      match cond env σ with
      | none => some none
      | some x => if x = 0 then some (some (env, σ)) else none
  | n + 1, env, σ =>
      match cond env σ with
      | none => some none
      | some x =>
          if x = 0 then some (some (env, σ))
          else
            match body env σ with
            | none => none
            | some none => some none
            | some (some p) => runLoop cond body n p.1 p.2

/-- A run of a statement with at most `n` rounds of each loop. The result is `none` when a loop
has more rounds, and a result of `ExecSStmt` in each other case. -/
def runSStmt (cv n : Nat) : SStmt → List Nat → Store → Option (Option (List Nat × Store))
  | .skip, env, σ => some (some (env, σ))
  | .assign v e, env, σ =>
      match evalSExpr cv σ env e with
      | none => some none
      | some x => some (some (update env v x, σ))
  | .sstore k e, env, σ =>
      match evalSExpr cv σ env e with
      | none => some none
      | some x => some (some (env, σ.setSlot k x))
  | .astore base len idx e, env, σ =>
      match evalSExpr cv σ env idx with
      | none => some none
      | some i =>
          match evalSExpr cv σ env e with
          | none => some none
          | some x => if i < len then some (some (env, σ.setArr base len i x)) else some none
  | .require c, env, σ =>
      match evalSExpr cv σ env c with
      | none => some none
      | some x => if x = 0 then some none else some (some (env, σ))
  | .seq s₁ s₂, env, σ =>
      match runSStmt cv n s₁ env σ with
      | none => none
      | some none => some none
      | some (some p) => runSStmt cv n s₂ p.1 p.2
  | .ifElse c t f, env, σ =>
      match evalSExpr cv σ env c with
      | none => some none
      | some x => if x = 0 then runSStmt cv n f env σ else runSStmt cv n t env σ
  | .whileLoop c body, env, σ =>
      runLoop (fun env σ => evalSExpr cv σ env c) (runSStmt cv n body) n env σ

/-- A result of a loop with a bound on its rounds is a result of the loop. -/
theorem runLoop_sound {cv : Nat} {c : SExpr} {body : SStmt}
    {run : List Nat → Store → Option (Option (List Nat × Store))}
    (hrun : ∀ env σ r, run env σ = some r → ExecSStmt cv body env σ r) :
    ∀ (n : Nat) (env : List Nat) (σ : Store) (r : Option (List Nat × Store)),
      runLoop (fun env σ => evalSExpr cv σ env c) run n env σ = some r →
        ExecSStmt cv (.whileLoop c body) env σ r := by
  intro n
  induction n with
  | zero =>
    intro env σ r h
    unfold runLoop at h
    cases hc : evalSExpr cv σ env c with
    | none =>
      simp only [hc] at h
      cases h
      exact .while_revert_cond hc
    | some x =>
      simp only [hc] at h
      by_cases hx : x = 0
      · subst hx
        rw [if_pos rfl] at h
        cases h
        exact .while_false hc
      · rw [if_neg hx] at h
        cases h
  | succ n ih =>
    intro env σ r h
    unfold runLoop at h
    cases hc : evalSExpr cv σ env c with
    | none =>
      simp only [hc] at h
      cases h
      exact .while_revert_cond hc
    | some x =>
      simp only [hc] at h
      by_cases hx : x = 0
      · subst hx
        rw [if_pos rfl] at h
        cases h
        exact .while_false hc
      · rw [if_neg hx] at h
        cases hb : run env σ with
        | none =>
          simp only [hb] at h
          cases h
        | some rb =>
          cases rb with
          | none =>
            simp only [hb] at h
            cases h
            exact .while_step_revert hc hx (hrun _ _ _ hb)
          | some p =>
            simp only [hb] at h
            exact .while_step_ok hc hx (hrun _ _ _ hb) (ih _ _ _ h)

/-- A result of the run of a statement is a result of the statement. -/
theorem runSStmt_sound {cv n : Nat} : ∀ (s : SStmt) (env : List Nat) (σ : Store)
    (r : Option (List Nat × Store)), runSStmt cv n s env σ = some r → ExecSStmt cv s env σ r := by
  intro s
  induction s with
  | skip =>
    intro env σ r h
    cases h
    exact .skip
  | assign v e =>
    intro env σ r h
    unfold runSStmt at h
    cases he : evalSExpr cv σ env e with
    | none => simp only [he] at h; cases h; exact .assign_revert he
    | some x => simp only [he] at h; cases h; exact .assign_ok he
  | sstore k e =>
    intro env σ r h
    unfold runSStmt at h
    cases he : evalSExpr cv σ env e with
    | none => simp only [he] at h; cases h; exact .sstore_revert he
    | some x => simp only [he] at h; cases h; exact .sstore_ok he
  | astore base len idx e =>
    intro env σ r h
    unfold runSStmt at h
    cases hi : evalSExpr cv σ env idx with
    | none => simp only [hi] at h; cases h; exact .astore_revert_idx hi
    | some i =>
      simp only [hi] at h
      cases he : evalSExpr cv σ env e with
      | none => simp only [he] at h; cases h; exact .astore_revert_val hi he
      | some x =>
        simp only [he] at h
        by_cases hlt : i < len
        · rw [if_pos hlt] at h
          cases h
          exact .astore_ok hi he hlt
        · rw [if_neg hlt] at h
          cases h
          exact .astore_revert_bound hi he hlt
  | require c =>
    intro env σ r h
    unfold runSStmt at h
    cases hc : evalSExpr cv σ env c with
    | none => simp only [hc] at h; cases h; exact .require_revert_expr hc
    | some x =>
      simp only [hc] at h
      by_cases hx : x = 0
      · subst hx
        rw [if_pos rfl] at h
        cases h
        exact .require_revert_zero hc
      · rw [if_neg hx] at h
        cases h
        exact .require_ok hc hx
  | seq s₁ s₂ ih₁ ih₂ =>
    intro env σ r h
    unfold runSStmt at h
    cases h₁ : runSStmt cv n s₁ env σ with
    | none => simp only [h₁] at h; cases h
    | some r₁ =>
      cases r₁ with
      | none => simp only [h₁] at h; cases h; exact .seq_revert (ih₁ _ _ _ h₁)
      | some p => simp only [h₁] at h; exact .seq_ok (ih₁ _ _ _ h₁) (ih₂ _ _ _ h)
  | ifElse c t f iht ihf =>
    intro env σ r h
    unfold runSStmt at h
    cases hc : evalSExpr cv σ env c with
    | none => simp only [hc] at h; cases h; exact .if_revert hc
    | some x =>
      simp only [hc] at h
      by_cases hx : x = 0
      · subst hx
        rw [if_pos rfl] at h
        exact .if_false hc (ihf _ _ _ h)
      · rw [if_neg hx] at h
        exact .if_true hc hx (iht _ _ _ h)
  | whileLoop c body ih =>
    intro env σ r h
    unfold runSStmt at h
    exact runLoop_sound ih n env σ r h

/-! ### Functions -/

/-- A function. Its parameters are the first `params` local variables, the `locals` local
variables after them hold the word `0` at the entry, and the returned words are the values of
the local variables `rets` after the body. -/
structure SFun where
  params : Nat
  locals : Nat
  body : SStmt
  rets : List Nat
  deriving DecidableEq

/-- The number of the local variables of a function. -/
def SFun.vars (f : SFun) : Nat := f.params + f.locals

/-- The local variables at the entry of a call with the arguments `args`. -/
def SFun.entry (f : SFun) (args : List Nat) : List Nat := args ++ List.replicate f.locals 0

/-- The returned words of a call that ends with the local variables `env`. -/
def SFun.returned (f : SFun) (env : List Nat) : List Nat := f.rets.map (lookup env)

/-- The big-step relation of a call of a function with the value `cv`: the result has the
returned words and the storage, and `none` is a revert. -/
def SFun.Exec (cv : Nat) (f : SFun) (args : List Nat) (σ : Store)
    (res : Option (List Nat × Store)) : Prop :=
  ∃ r, ExecSStmt cv f.body (f.entry args) σ r ∧ res = r.map fun p => (f.returned p.1, p.2)

/-- A run of a call with at most `n` rounds of each loop. -/
def SFun.run (cv n : Nat) (f : SFun) (args : List Nat) (σ : Store) :
    Option (Option (List Nat × Store)) :=
  (runSStmt cv n f.body (f.entry args) σ).map fun r => r.map fun p => (f.returned p.1, p.2)

/-- A result of the run of a call is a result of the call. -/
theorem SFun.run_sound {cv n : Nat} {f : SFun} {args : List Nat} {σ : Store}
    {res : Option (List Nat × Store)} (h : f.run cv n args σ = some res) :
    f.Exec cv args σ res := by
  unfold SFun.run at h
  cases hr : runSStmt cv n f.body (f.entry args) σ with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases h
    exact ⟨r, runSStmt_sound _ _ _ _ hr, rfl⟩

theorem SFun.length_entry (f : SFun) {args : List Nat} (h : args.length = f.params) :
    (f.entry args).length = f.vars := by
  rw [SFun.entry, List.length_append, List.length_replicate, h, SFun.vars]

end Sonatina.MiniStele
