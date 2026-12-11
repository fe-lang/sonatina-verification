# Proof-Relevant Separation Algebras & Co-Contextual Bytecode

Primary reference for **Rouvoet et al.**:
- **CPP 2020:** A. Rouvoet, C. B. Poulsen, R. Krebbers, E. Visser, *Intrinsically-Typed Definitional Interpreters for Linear, Session-Typed Languages* (origin of `PRSA`, PRSL, `Market`, `Conj`, strong monad idioms).
- **POPL 2021:** A. Rouvoet, R. Krebbers, E. Visser, *Intrinsically Typed Compilation with Nameless Labels*, PACMPL 5(POPL), Art. 22 (`Intf`, `_•_≃_`, `Export`/`Import`, `Star`/`IStar`, `Bytecode`, `Writer` + strength).
- **TU Delft PhD Thesis (Oct. 2021):** A. J. Rouvoet, *Correct by Construction Language Implementations*, Ch. 4–5 & §7.1 (`BagSplit`, generic `Intf R` associativity proof, §7.1 runtime proof-relevance).

---

## 1. Proof-Relevant Separation Algebras (`PRSA`)

### 1.1 Definition and Five Mandatory Laws (Thesis §4.4, pp. 78–79)

A **PRSA** is a quadruple $(R,\; \mathbin{\_ \bullet \_ \simeq \_},\; \mathbin{\_ \approx \_},\; e)$ where `R : Set`, `≈` is a proof-relevant equivalence relation (`refl`, `symm`, `trans`), `e : R` is the unit, and `_•_≃_ : R → R → R → Set` is a **ternary proof-relevant separation relation** whose inhabitants witness *specific ways* to combine two resources. Laws:

1. **`•-idˡ`:** `e • a ≃ a` (right identity `•-idʳ` derives via `•-comm`).
2. **`•-id⁻ˡ`:** `(e • a ≃ b) → a ≈ b` (critical to rule out junk unit decompositions like `𝜖 • ([ψ] ⥮ []) ≃ 𝜖`).
3. **`•-comm`:** `(a • b ≃ c) → (b • a ≃ c)`.
4. **`•-assoc`:** `(a • b ≃ ab) → (ab • c ≃ abc) → Σ bc, (a • bc ≃ abc) × (b • c ≃ bc)` (`•-assocˡ` derives via `•-comm`).
5. **`•-respects-≈`:** `_•_≃_` respects `≈` in all three arguments.

### 1.2 Laws Deliberately Omitted (Thesis §4.4, §4.10)

Unlike standard separation algebras (Calcagno–O'Hearn–Yang 2007; Dockins–Hobor–Appel 2009) or Iris cameras (Jung et al. 2018):
1. **No functionality (`⊘ •-func`):** `(a • b ≃ c) → (a • b ≃ d) → c ≈ d` is **omitted**, because interleavings (`a ⊔ b ≃ c`) and nameless interfaces (`Intf`) combine the same parts into inequivalent wholes and with multiple distinct proofs. Where `func` *is* needed (e.g., splitting an already-merged `F₁ ∗ F₂` frame back apart), it must be supplied explicitly as a hypothesis.
2. **No cancellativity (`⊘ -cancel`):** `(a₁ • b ≃ c) → (a₂ • b ≃ c) → a₁ ≈ a₂` is **omitted**, because overlapping merge (`∪`) and hidden labels in `Intf` cancel or duplicate elements.
3. **No general positivity:** `(a • b ≃ e) → a ≈ e × b ≈ e` is **omitted** in general because dual label resources cancel in `Intf` (`(E ⥮ []) • ([] ⥮ E) ≃ 𝜖`), though positivity *does* re-enter as a premise on the underlying `⊔`/`∪` bag algebras (Thesis §5.5).
4. **No higher coherence:** Round-trip laws like `comm (comm σ) ≡ σ` or associativity pentagons are omitted. As Thesis §4.10 notes, this blocks a generic `Auth A` lifting for arbitrary PRSAs (leading directly to `Market R` below).

---

## 2. Proof-Relevant Separation Logic (`PRSL`, Thesis §4.4; POPL §4.2–4.3)

Over any PRSA `(R, •, ≈, e)` with predicates `Pred R := R → Set`:

- **Separating conjunction (`∗`) & dependent version (`Conj`, Thesis §4.8 Fig. 4.8):**
  ```agda
  record _∗_ (P Q : Pred R) (r : R) : Set where
    constructor _•⟨_⟩_
    field {r₁ r₂} : R; px : P r₁; sep : r₁ • r₂ ≃ r; qx : Q r₂

  record Conj (P : Pred R) (Q : ∀ {r} → P r → Pred R) (r : R) : Set where ...
  ```
- **Ownership & unit:** `Own r₁ r₂ := (r₁ ≡ r₂)` and `Emp := Own e` (Thesis §4.4 p. 80; POPL §4.2 p. 22:16). Note that proving `Emp ∗ P ⇒ P` (`∗-id⁻ˡ`) and `P ∗ Emp ⇒ P` (`∗-id⁻ʳ`) requires `P` to respect `(≈)`.
- **Magic wand (`−∗`):** `record _−∗_ (P Q : Pred R) (r₁ : R) := field app : ∀ {r₂ r} → r₁ • r₂ ≃ r → P r₂ → Q r`. Wrapping `−∗` in a record enables type inference and copattern matching using **`q ⟨σ⟩ p`** (`_⟨_⟩_`, Thesis p. 79; reserve `q &⟨σ⟩ m` strictly for tensorial strength `str` below).
- **Closures & idiomatic signatures (POPL §4.2–4.3 fn. 4; Thesis Fig. 4.5):**
  - `P ⇒ Q := λ r → P r → Q r`, `∀[ P ] := ∀ {r} → P r`, `e[ P ] := P e`.
  - **Key equivalences:** `∀[ P ⇒ Q ] ⇔ e[ P −∗ Q ]` (when `Q` respects `≈` or `≈` is `≡`) and `∀[ Emp ⇒ P ] ⇔ e[ P ]`.
  - **Style rules:** Always prefer `e[ P ]` at top level (avoids a dummy `Emp` witness) and `∀[ P ⇒ Q ]` over `e[ P −∗ Q ]`. Reserve `−∗` for curried multi-resource morphisms `∀[ P ⇒ Q −∗ R ]` and resource-owning closures — **never write `e[ W i₁ i₂ ⇒ W i₂ i₃ ⇒ W i₁ i₃ ]`**, which forces every index's resource to be `e`!

---

## 3. Domain-Neutral PRSA Constructions (Thesis Ch. 4–5)

### 3.1 Generalized List Separation `_•_l_≃_` & `BagSplit`

- **Generalized list PRSA (Thesis §4.8 Fig. 4.7, p. 94):** Given an element partial semigroup `(A, ∙_≃)` (no unit required):
  ```agda
  data _•_l_≃_ : (xs ys zs : List A) → Set where
    nil    : [] •_l [] ≃ []
    consl  : xs •_l ys ≃ zs → (z :: xs) •_l ys ≃ (z :: zs)
    consr  : xs •_l ys ≃ zs → xs •_l (z :: ys) ≃ (z :: zs)
    divide : r₁ ∙ r₂ ≃ r → xs •_l ys ≃ zs → (r₁ :: xs) •_l (r₂ :: ys) ≃ (r :: zs)
  ```
  1. Empty element relation (`⊥`) yields **disjoint interleaving** (`⊔` / `⋈`).
  2. Contraction relation (`Dup : r ∙ r ≃ r`) yields **overlapping interleaving** (`∪`).
  3. Session-endpoint relation (`Ends : lr/rl`) yields linear session channel splitting.
- **Bag separation `BagSplit` (Thesis §5.4 Fig. 5.9, p. 131):**
  Superimposes three proof-relevant list permutations `ρx : xs' ↭ xs`, `ρy : ys' ↭ ys`, `ρz : zs' ↭ zs` around `sep : xs' •_l ys' ≃ zs'`, with `Eqv := (_ ↭ _)`. Instantiated with `⊥` for linear label exports (`_⊔_≃_`) and `Dup` for relevant label imports (`_∪_≃_`).
  - *Implementation note:* In proof assistants where existential `xs', ys', zs'` in `BagSplit` complicate structural recursion, an equivalent index-driven insertion encoding (`Ins x xs ys`) can witness bags up to permutation without hidden existentials.

### 3.2 `Market R` Transformer & `LeftOver` (Thesis §4.6, pp. 88–89)

To balance at most one authoritative **supplier** against arbitrarily many **consumers** (without needing higher coherence like Iris `Auth`):
- Carrier: `data Market R := supply (s : R) | demand (d : R)`, unit `demand e`.
- Constructors:
  - `demands : d₁ • d₂ ≃ d → demand d₁ •ₘ demand d₂ ≃ demand d`
  - `supplyl : s₂ • r ≃ s₁ → supply s₁ •ₘ demand r ≃ supply s₂` (and symmetric `supplyr`).
  - **No `supply`/`supply` constructor** ensures unique global ownership of the store/pool.
- Modalities: `↑P (supply s) := P s` (supplier) and `↓P (demand d) := P d` (consumer); leftover supply predicate `LeftOver P s₁ := Σ s₂ d, P s₂ d × (d • s₂ ≃ s₁)` guarantees via positivity that demand never exceeds supply (memory safety / no dangling references).

---

## 4. Co-Contextual Nameless Labels & `Bytecode` (POPL 2021; Thesis Ch. 5)

### 4.1 Bilateral Interfaces `Intf R` and `Binds`

Instead of a global label context (which breaks anti-compositionally under sequence splitting and forward jumps), **each fragment owns a co-contextual interface** `E ⥮ I` (exported binders `E` and imported jump targets `I`, both over bag PRSA `R` / `LabelCtx = List StackTy`), unit `𝜖 := e ⥮ e`:

```agda
data Binds (E I E' I' : R) : Set where
  binds : (I' ⊔ ∆ ≃ I) → (E' ∪ ∆ ≃ E) → Binds E I E' I'

data _•_≃_ : Intf R → Intf R → Intf R → Set where
  comp : Binds E₁ I₂ E₁' I₂' → Binds E₂ I₁ E₂' I₁'
       → (E₁' ⊔ E₂' ≃ E) → (I₁' ∪ I₂' ≃ I)
       → (E₁ ⥮ I₁) • (E₂ ⥮ I₂) ≃ (E ⥮ I)
```

Key substructural invariants:
1. **Both forward and backward jumps work uniformly:** `Binds E₁ I₂` binds left exports to right imports (backward loops); `Binds E₂ I₁` binds right exports to left imports (forward branches).
2. **Exports are linear (`⊔`):** two fragments cannot export distinct binders claiming the same position (`([ψ] ⥮ []) • ([ψ] ⥮ []) ≃ ([ψ] ⥮ [])` is impossible).
3. **Exports can be hidden OR re-exported (`E' ∪ ∆ ≃ E`) ONLY if bound:** unreferenced exports cannot be dropped (`𝜖 • ([ψ] ⥮ []) ≃ 𝜖` is uninhabited — **zero dead binders!**).
4. **Imports contract freely (`∪`):** multiple jumps can target the same label binder (`([] ⥮ [ψ]) • ([] ⥮ [ψ]) ≃ ([] ⥮ [ψ])`).

### 4.2 Associativity Axioms (`CrossSplit`, Thesis §5.5 Figs. 5.11–5.14)

Abstracting `Intf R` over arbitrary `(R, ⊔, ∪)`, `Intf R` is a PRSA whenever `(R, ⊔, ∪)` satisfies **four axioms**:
1. **Generalized `cross-split`:** `(a ∪ b ≃ z) → (c ⊔ d ≃ z) → Σ ac ad bc bd, (ac ⊔ ad ≃ a) × (bc ⊔ bd ≃ b) × (ac ∪ bc ≃ c) × (ad ∪ bd ≃ d)`.
2. **Inverse `cross-split`:** `(ac ⊔ ad ≃ a) → (bc ⊔ bd ≃ b) → (ac ∪ bc ≃ c) → (ad ∪ bd ≃ d) → Σ z, (a ∪ b ≃ z) × (c ⊔ d ≃ z)` *(holds on unordered bags, **FAILS** on ordered lists and named identifier maps because re-association can extrude scope over a clashing name!)*.
3. **`⊔-isPositive`** and **`∪-isPositive`:** splitting `e` forces both components equivalent to `e`.

### 4.3 Modalities, Closures, `Bytecode`, and Strong Monads (POPL §4.4, §5, §6; Thesis §5.6–5.9)

- **Relative modalities:** `Export P (E ⥮ [])` lifts `(⊔)` predicates and `Import P ([] ⥮ I)` lifts `(∪)` predicates, with monotone `mapExport`/`mapImport` and lax monoidal `zipExport`/`zipImport`.
- **Matter/antimatter label generation:** `Binder ψ := Export (Own [ψ])`, `Reference ψ := Import (Own [ψ])`, and **`freshLabels : e[ Export (Own E) ∗ Import (Own E) ]`** (since `(E ⥮ []) • ([] ⥮ E) ≃ 𝜖`).
- **Generic closures:**
  - `Star P` (`nil : e[ Star P ]`, `cons : ∀[ P ∗ Star P ⇒ Star P ]`), `Plus P := P ∗ Star P`.
  - **`IStar (R : I → I → Pred A) : I → I → Pred A`** (`inil : e[ IStar R i i ]`, `icons : ∀[ R i₁ i₂ ∗ IStar R i₂ i₃ ⇒ IStar R i₁ i₃ ]`) forms an indexed monoid (`mempty`, `mappend`) over any PRSA.
- **Two-constructor `Code` (POPL §5 Fig. 5; Thesis §5.7 p. 139):** Plain instructions `Instr Γ ψ₁ ψ₂ : Pred LabelCtx` only own `Import` references (jumps `goto`/`iftrue` own `Own [ψ]`). Separating `Code` into **`labeled : ∀[ Export (Labeling ψ₁) ∗ Import (Instr Γ ψ₁ ψ₂) ⇒ Code Γ ψ₁ ψ₂ ]`** and **`plain : ∀[ Import (Instr Γ ψ₁ ψ₂) ⇒ Code Γ ψ₁ ψ₂ ]`** (rather than `Export (Star ... ) ∗ ...`) avoids trivial `Emp` identity clutter on every unlabeled instruction. `Bytecode Γ ψ₁ ψ₂ := IStar (Code Γ) ψ₁ ψ₂`.
- **External bind + tensorial strength (POPL §4.3, §6.2–6.3; Thesis §4.5, §5.8):**
  Over `Writer W i₁ i₂ P := W i₁ i₂ ∗ P` (`Compiler Γ ψ₁ ψ₂ := Writer (Bytecode Γ) ψ₁ ψ₂`, with `tell` → `code` and `censor` → `attach`/`attachTo`):
  - Internal bind takes `(P −∗ Writer ...)`, forcing every continuation to thread raw `Sep` proofs and breaking `do`-notation.
  - Because a strong monad is equivalent to an internal monad (Kock 1972; Moggi 1991), program with **external bind** `_=<<_ : ∀[ P ⇒ Writer W i₂ i₃ Q ] → ∀[ Writer W i₁ i₂ P ⇒ Writer W i₁ i₃ Q ]` paired with **tensorial strength** `str : ∀[ Q ∗ Writer W i₁ i₂ P ⇒ Writer W i₁ i₂ (Q ∗ P) ]` (`q &⟨σ⟩ m`), reordering linear resources cleanly via `∗-swap`, `∗-assocr`, `∗-rotatel`, `∗-id⁻ˡ`.

### 4.4 Backend `Assemble`, Runtime Proof Relevance, Printed Errata & Agda Caveats (POPL §7; Thesis §5.9, §7.1)

- **Why `_•_≃_` is runtime-relevant in Rouvoet:** In pure nameless `Bytecode`, `goto` carries no identifier string or integer index. Stage 5 (`Assemble`) translates `Bytecode` to absolute addresses by computing an address environment and **splitting/recombining it directly along the `_•_≃_` proof witnesses** at every node (POPL §3.3, §7; Thesis §5.4 p. 133, §5.9 p. 147, §7.1 p. 208).
- **Open performance & erasure tension (Thesis §7.1 p. 208):** Rouvoet notes explicitly that integrating proofs so deeply that proofs become computationally relevant leaves open whether compiler erasure still applies and what performance characteristics / collection data structures are needed for realistic compilers.
- **Printed errata in Rouvoet's texts (do not copy literally):**
  1. POPL 2021 p. 22:14 prints `Binds E₁ I₂ E₂⁻ I₂⁻ → Binds E₂ I₁ E₁⁻ I₁⁻` (swapped `E₁⁻`/`E₂⁻`; fixed in Thesis Fig. 5.10 p. 132).
  2. POPL 2021 pp. 22:14, 22:18 and Thesis pp. 132, 137 prose temporarily swaps `"imports"`/`"exports"` beside the formal rules (`E₁' ⊔ E₂' ≃ E`, `I₁' ∪ I₂' ≃ I`).
  3. POPL 2021 p. 22:16 prints `∗-idˡ : ∀[ P ⇒ P ∗ Emp ]` (`Emp` on right; fixed in Thesis p. 81).
- **Agda artifact limitations (POPL §7; Thesis §5.9):** `Hoist` and `Contextualize` in Rouvoet's artifact did not pass termination checking, and `Assemble` used Agda `--rewriting` (Cockx 2020) to re-associate list concatenations. In constructive type theory without rewrite rules, use structural recursion and explicit equality transport.
