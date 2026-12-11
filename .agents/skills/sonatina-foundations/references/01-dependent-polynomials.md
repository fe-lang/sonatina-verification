# Dependent Polynomials, Coinductive Semantics & Separation Framing

Primary reference for **Aberlé (2026)** (*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*, arXiv:2604.01303), polynomial comonoid lenses (Ahman–Uustalu; Niu–Spivak 2024), and the mathematical synthesis that upgrades Aberlé's polynomial Hoare triples into a dependent separation logic.

---

## 1. Interfaces, Free Monads, & Wiring Diagrams (Aberlé §2–3)

### 1.1 Polynomial Functors (`Poly`) and Lenses (`_⇒_`)

A polynomial functor $P(y) = \sum_{a : A} y^{B(a)}$ represents the interface of a dependent procedure `(a : A) → B(a)`:
- `Poly : Set₁ := Σ Set (λ A → A → Set)`: pairs `(A, B)` of **positions** `A` (inputs / queries) and **directions** `B : A → Set` (outputs / responses).
- Action on types: `(A, B) ⊙ Y := Σ A (λ x → B x → Y)` (shape together with a continuation consuming responses).
- Morphism to functor `F`: `(A, B) ⇒ F := (x : A) → F (B x)`.
- **Lens (`p ⇒ q`):** Setting `F = q ⊙ -`, a map `(A, B) ⇒ (C, D)` consists of:
  - forward map $f_0 : A \to C$ on positions;
  - backward map $f_1 : (a : A) \to D(f_0(a)) \to B(a)$ on directions.
  Interpreted as assume-guarantee reasoning: assuming one call to $h : (c : C) \to D(c)$, implement $g : (a : A) \to B(a)$.
- **Sums & Closed Modules (§2.3):**
  - `sum U P := (Σ (u : U), P u .fst, λ (u, x) → P u .snd x)` is the coproduct in `Poly`.
  - Binary sum `p ⊕ q` and nullary unit `zeroPoly := (⊥, λ ())`.
  - A closed module `p ⇒ Free zeroPoly` is isomorphic to a pure dependent function `(a : A) → B(a)`.

### 1.2 Free Monads & Wiring Composition (§2.2, §3)

Because a module may call its dependencies $0, 1,$ or many times adaptively, implementations target the free monad on `q`:

```agda
data Free (p : Poly) (C : Set) : Set where
  return : C → Free p C
  bind   : (x : p .fst) → (p .snd x → Free p C) → Free p C
```

- **Module implementation (Def. 2.1):** an implementation of `p` assuming `q` is a Kleisli morphism `p ⇒ Free q`.
- **Sequential Kleisli substitution (§3.2):**
  - `Free⇒ : Free p E → (p ⇒ Free q) → Free q E` recursively splices `g a >>= λ b → Free⇒ (k b) g`.
  - `_◦_ : (p ⇒ Free q) → (q ⇒ Free r) → (p ⇒ Free r)` defines composition in the Kleisli category `Int`.
  - `comp : (p ⇒ Free (sum U q)) → ((u : U) → q u ⇒ Free r) → p ⇒ Free r`.
- **Wiring diagrams (`WD`, §3.3, Theorem 3.1):**
  Given `Boxes`, `Arity : Boxes → Set`, `Dom`, `Cod`, and external `Inputs` / `inputs`:
  ```agda
  data Wiring : (output : Poly) → Set₁ where
    wire : (i : Inputs) → Wiring (inputs i)
    box  : (b : Boxes) → ((a : Arity b) → Wiring (Dom b a)) → Wiring (Cod b)
  ```
  `compose : Wiring ... output → ((b : Boxes) → Cod b ⇒ Free (sum (Arity b) (Dom b))) → output ⇒ Free (sum Inputs inputs)` folds by structural induction via `comp`.

---

## 2. Dependent Polynomials & Assume-Guarantee Proofs (Aberlé §5)

Aberlé §5 introduces **dependent polynomials** over an interface polynomial `p` as the polynomial analogue of **Hoare triples** $\{C(a)\}\, f(a)\, \{D(a, -, -)\}$:

```agda
DepPoly : Poly → Set₁
DepPoly (A, B) = Σ (A → Set) (λ C → (x : A) → C x → B x → Set)
```

Categorically, `DepPoly p` is a polynomial functor on the arrow category `Type→` lying over `p` via the codomain functor `cod : Type→ → Type`. Crucially, the postcondition `D a c b` **depends directly on both the input shape `a : A` and the precondition evidence `c : C a`** (rather than threading existential witnesses across the continuation).

- **Dependent morphisms (`⇒Dep`):** Given dependent endofunctor `G : (X : Set) → (X → Set) → F X → Set`:
  `⇒Dep (A, B) (C, D) G f := (a : A) (c : C a) → G (B a) (D a c) (f a)`
- **Dependent free monad (`FreeDep`):**
  ```agda
  data FreeDep (p : Poly) (r : DepPoly p) (E : Set) (F : E → Set) : Free p E → Set where
    returnD : {e : E} → F e → FreeDep p r E F (return e)
    bindD   : {a : p .fst} (c : r .fst a)
            → {k : p .snd a → Free p E}
            → ((b : p .snd a) → r .snd a c b → FreeDep p r E F (k b))
            → FreeDep p r E F (bind a k)
  ```
  - An inhabitant of `FreeDep p r E F e` witnesses assume-guarantee reasoning along the decision tree `e`: supplying `r.fst a` at each call, receiving `r.snd a c b` at each branch, and guaranteeing `F` at every `return`.
- **Verified implementation (Def. 5.2):** pair `(f : p ⇒ Free q, ff : ⇒Dep p r (FreeDep q s) f)`.
- **Compositionality (Theorem 5.3):** `>>=Dep`, `FreeDep⇒`, `◦Dep`, `sumDep`, `depPoly⊕`, `depPolyzero`, and `compDep` compose verifications along **exact** structural mirrors of `compose` on `WD`. In type theories without axiom K (`--without-K` or manual eliminators), inspecting indexed `FreeDep` values without generating unwanted equality transports can require explicit-motive elimination helpers.

---

## 3. Coalgebraic Operational Semantics: `Mealy`, `DepMealy`, & Abstract Framework (Aberlé §4, §6, §7, App. A–B)

### 3.1 Coinductive `Mealy` and `DepMealy` (§4.1, §6.1)

In Aberlé's Agda development, operational semantics uses coinductive final coalgebras hiding their internal state carrier:

```agda
record Mealy (p : Poly) : Set where
  coinductive
  field app : (x : p .fst) → p .snd x × Mealy p

record DepMealy (p : Poly) (r : DepPoly p) (m : Mealy p) : Set where
  coinductive
  field appD : (x : p .fst) (y : r .fst x) → r .snd x y (m .app x .fst) × DepMealy p r (m .app x .snd)
```

- **Execution & compilation (§4.1, §6.1):** `run-mealy : Free p C → Mealy p → C × Mealy p` and `prog→mealy : (p ⇒ Free q) → Mealy q → Mealy p`; dependent counterparts `run-mealyD` and `prog→mealyD` (Prop. 6.2) thread precondition/postcondition evidence alongside machine states.
- **Coproduct closure:** `_mealy⊕_ : Mealy p → Mealy q → Mealy (p ⊕ q)` and `_depMealy⊕_ : DepMealy p r m₁ → DepMealy q s m₂ → DepMealy (p ⊕ q) (depPoly⊕ r s) (m₁ mealy⊕ m₂)` (Prop. 6.3) compose **independent hidden-state** machines without unifying their state types.
- **State runners & invariant specs (§4.2, §6.2; Ahman–Bauer 2020):**
  - `State S := (get | put s, λ { get => S; put _ => ⊤ })` with `state-mealy : S → Mealy (State S)`.
  - `Invariant S T : DepPoly (State S)` sets `Pre get = ⊤`, `Pre (put s) = T s`, `Post get _ s = T s`, `Post (put s) t _ = ⊤`, verified by `invariant : (s : S) → T s → DepMealy (State S) (Invariant S T) (state-mealy s)`.
- **"Pattern Runs on Matter" connection (App. B; Libkind–Spivak 2025):** `Free p C` corresponds to free monad $m_p$; `Mealy q` corresponds to cofree comonad $c_{[q, y]}$ over internal hom $[q, y]$ wrt Dirichlet `⊗`; `prog→mealy` factors via module map $m_q \otimes c_{[q,y]} \to m_{q \otimes [q,y]} \to m_y \to y$.

### 3.2 Abstract Categorical Framework & Parallel Sum (§7, App. A)

- **Definition 7.1 (Compositional Verification Framework):**
  1. Monoidal category `(Int, ⊕, 0)` (here Kleisli of `Free` over `Poly`) with lax monoidal presheaf `Sys : Intᵒᵖ → Set` (`Mealy` via `prog→mealy`, `_mealy⊕_`, `mealyzero`).
  2. Monoidal category `(Spec, ⊕, 0)` (objects `(p, r)`, morphisms `(f, ff)`) with strict monoidal forgetful `π : Spec → Int` and lax monoidal presheaf `Verif : Specᵒᵖ → Set` (`DepMealy`).
  3. Monoidal natural transformation `Verif ⇒ Sys ∘ π`.
- **Parallel Sum & Relational Verification (App. A):**
  Using conjunctive sum $A \vee B := A + B + (A \times B)$ (`left | right | both`), define:
  - `(A, B) ∥ (C, D) := (A ∨ C, λ { left a => B a; right c => D c; both a c => B a × D c })`
  - `DepPoly` lifting `_||Dep_`, program lifts `leftProg`/`rightProg`/`bothProg`/`_||Prog_`, dependent lifts `leftDep`/`rightDep`/`bothDep`/`_||DepProg_`, and machine combinators `_mealy||_`, `_depMealy||_`.
  - **Affine vs. cocartesian (App. A.1):** `⊕` is cocartesian (has codiagonal `p ⊕ p → p`), whereas `∥` is **affine symmetric monoidal** (weakening only, no contraction) — forbidding two concurrent branches from accessing the same effect simultaneously (**race-freedom by typing**).
  - **Relational specs (App. A.2):** $p \parallel q \cong p \oplus q \oplus (p \otimes q)$ where `(A, B) ⊗ (C, D) := (A × C, λ (a, c) → B a × D c)` is the **Dirichlet product**, allowing a single `DepPoly (p ∥ q)` to combine unary specs for `p` and `q` with a relational invariant (noninterference, monotonicity) on `p ⊗ q`.

---

## 4. Comonoid Lenses & Synthesis: Upgrading Aberlé into Dependent Separation Logic

### 4.1 Polynomial Comonoids & Lawful Lenses (Ahman–Uustalu; Niu–Spivak 2024 Ch. 4)

A state carrier $R$ induces a polynomial `state R := (R, λ _ → R)` carrying a canonical comonoid for polynomial composition `◁` (`counit : shape ↦ ()`, `comult : shape a ↦ (a, id)`). A `Poly`-lens `ℓ : state R ⇒ state A` (`shape := get : R → A`, `position := put : R → A → R`) is a **comonoid homomorphism** iff it satisfies the three classic lens laws (`put s (get s) = s`, `get (put s a) = a`, `put (put s a) b = put s b`).

### 4.2 Design Trade-off: Coinductive `Mealy` vs. Explicit Runtime + `PRSA` Framing

Because Aberlé's `Mealy` quantifies existentially over its internal state carrier, two distinct adaptations arise when moving from global `DepPoly` Hoare triples to **separation logic framing** (O'Hearn–Reynolds–Yang 2001; Calcagno–O'Hearn–Yang 2007):

1. **Exposing state carrier `R` on an interface (`P ↦ P_{R,E}`):** Lifting `(A, B)` to shapes `A × R` and directions `E ⊕ (B(a) × R)` (with optional early-stop/abort channel `E`) exposes the runtime `R` directly in `DepPoly`. When `(R, •, ≈, 𝜖)` is a `PRSA`, framing a predicate `F : R → Set` gives:
   - **Precondition:** `Σ s₁ s₂, (s₁ • s₂ ≃ s) × Pre(a, s₁) × F(s₂)`
   - **Postcondition (`∗ F`):** Because Aberlé's `Post(a, s, c, res)` depends directly on the **precondition witness** `c = (s₁, s₂, σ, px, fx)`, it fixes `s₂` inside the postcondition without restating `F` or threading frame tokens through code: on normal exit `(v, s')`, it asks for `Σ s₁', (s₁' • s₂ ≃ s') × Post(a, s₁, px, (v, s₁'))`, immediately recombining with `fx : F(s₂)`; on stop `e : E`, partial state `s₂` can be dropped to match abort/revert semantics.
   - *Framing rules:* Computation-tree framing (`FreeDep`) requires **no machine locality** (calls assume the callee contract); closed-provider framing requires **Calcagno–O'Hearn–Yang locality** (composition `s₁ • s₂ ≃ s` lifts successful steps and isolates missing-resource small-footprint faults disjoint from verified stops).
2. **Trade-off to weigh when mechanizing:** Exposing `R` makes state total (requiring no coinductive records) and unlocks `PRSA` framing, **but** it forfeits Aberlé's automatic hidden-state coproduct `_mealy⊕_` and App. A `_mealy||_` unless distinct state carriers are explicitly lifted along comonoid lenses or disjointly separated inside `R`. Likewise, whether postconditions and `FreeDep`/`⇒Dep` witnesses inhabit `Type` (uniformly proof-relevant) or `Prop` determines whether proofs are automatically erased or must stay off runtime code paths.
