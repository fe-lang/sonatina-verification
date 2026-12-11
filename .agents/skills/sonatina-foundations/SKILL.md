---
name: sonatina-foundations
description: >-
  Primary-literature mathematical reference for dependent polynomials and compositional
  verification (Aberlé 2026: Poly, Free, WD, Mealy/DepMealy, DepPoly/FreeDep/⇒Dep, §7,
  parallel sum ∥), proof-relevant separation algebras & co-contextual nameless labels
  (Rouvoet et al. CPP 2020 / POPL 2021 / Thesis 2021: PRSA, BagSplit, Market, Intf, IStar,
  Bytecode, strong monads), VSDG/RVSDG optimization & sharing (Lawrence 2007; Reissmann
  et al. 2020), polynomial control wiring (Kondyrev–Spivak 2025/2026: Int(Poly_★) + Para_×),
  and premonoidal global state (Román–Sobociński 2025). Use when designing, auditing, or
  formalizing IRs, separation logics, wiring diagrams, or verified compiler passes from first
  principles.
---

# Compiler & Dependent Separation Logic Foundations

Technical reference distilled directly from the primary literature. It intentionally avoids prescribing repository-specific encodings so design decisions and audits can test implementations against the original theorems and invariants.

## Literature Pillars & Conceptual Synthesis

**Core synthesis idea:** **Aberlé (2026)** formalizes polynomial Hoare triples (`DepPoly`, `FreeDep`, `⇒Dep`) without separation logic; combining Aberlé's precondition-indexed postconditions with **Rouvoet et al.**'s proof-relevant separation algebras (`PRSA`) and O'Hearn–Reynolds–Yang / Calcagno–O'Hearn–Yang local actions yields a **dependent separation logic** over state and control resources.

| Primary Source | Core Mathematical Contribution | Key Design Tension When Mechanizing |
| --- | --- | --- |
| **Aberlé (2026)** *arXiv:2604.01303* | `Poly = (A, B)`, lenses `⇒`, `Free`, `WD` wiring (§3), coinductive `Mealy` / `DepMealy`, `DepPoly` (`{C(a)} f(a) {D(a,-,-)}`), `FreeDep`, `⇒Dep`, §7 `Spec → Int` framework, App. A `∥` & `⊗` | Exposing an explicit state carrier for `PRSA` splitting enables a frame rule, whereas coinductive `Mealy` hides state to give easy `_mealy⊕_` / `_mealy||_` composition |
| **Rouvoet et al.** (CPP 2020, POPL 2021, TU Delft PhD Thesis 2021) | `PRSA` + PRSL (`∗`, `−∗`, `Conj`), generalized list sep / `BagSplit`, `Market`, co-contextual `Intf` (`E ⥮ I`, `Binds`, `_•_≃_`), `Export`/`Import`, `Star`/`IStar`, `Bytecode`, external bind + tensorial strength | Nameless `_•_≃_` proof terms are **computationally relevant** in Rouvoet's `Assemble` (§7 / Thesis §5.9, §7.1), competing with `Prop` proof erasure (`◾`) and fast `O(N)` emission |
| **Lawrence (2007)** & **Reissmann et al. (2020)** | Lawrence §2.6 flat VSDG (`γ`, `μ`), §5.5 PDG-equivalent RVSDG (`γ`-nets, `iter`, `H`, `MOV`s), u-VSDG reuse/tail sharing & loop cuts (Ch. 5), App. B.4–B.7; Reissmann structured `γ`/`θ`/`λ` RVSDG | Chunked/split state (`App. B.6`) breaks single-state-edge VSDG arity assumptions unless backed by aliasing/separation footprints; unregionalized `γ` guards (`App. B.7`) do not block speculating exceptions |
| **Kondyrev & Spivak (2025/2026)** *arXiv:2509.05462v2* | `Poly`, `Set[L]`, `Poly_★ ≃ Kl(- + 1)`, compact closed `Int(Poly_★)`, operad `W`, `W`-algebra commutative-monoid branch merge `∇_a`, bypassing `W' := Para_×(Int(Poly_★))`, Plotkin trajectory adequacy | Wiring maps in `Int(Poly_★)` and `Para_×` carry `(0, +)` control choice and `(1, ×)` parallel wires; finite discrete position routing must not branch on runtime data values |
| **Román & Sobociński (2025)** *LMCS 21(2)* | Premonoidal/effectful categories (`V → C`), centre `Z(C)`, explicit braided runtime wire `R` (`Theorem 3.14`), single-location semi-Frobenius global state (`§4`) | Algebraic global-state laws cover one shared cell; multi-location reordering requires an orthogonal aliasing or separation layer |

---

## Reference Guides

- [01-dependent-polynomials.md](./references/01-dependent-polynomials.md) — Aberlé (2026) (`Poly`, `Free`, `WD`, `Mealy`, `DepPoly`, `FreeDep`, `⇒Dep`, `DepMealy`, §7 categorical characterization, App. A `∥` & `⊗`), Ahman–Uustalu comonoid lenses, and the dependent-separation-logic frame synthesis.
- [02-prsa-and-co-contextual.md](./references/02-prsa-and-co-contextual.md) — Rouvoet et al. (CPP 2020 / POPL 2021 / Thesis 2021): `PRSA` axioms & non-laws, PRSL (`∗`, `−∗`, `Conj`, `e[_]`, `∀[_]`), generalized list/`BagSplit`/`Market`, co-contextual `Intf`, `Export`/`Import`, `Star`/`IStar`, `Writer` + external bind + tensorial strength, `Assemble`, and printed errata.
- [03-rvsdg-and-wiring.md](./references/03-rvsdg-and-wiring.md) — Lawrence (2007) VSDG & RVSDG, Reissmann et al. (2020) RVSDG, Kondyrev–Spivak `Int(Poly_★)` + `Para_×` + `∇_a` + double-categorical adequacy, and Román–Sobociński (2025) premonoidal effectful categories + global state.

---

## Cross-Paper Notation Collisions & Pitfalls

1. **Binary `∗` vs. Kleene `Star`:** Rouvoet POPL 2021 writes `_∗_` for binary separating conjunction and `Star` for unary Kleene closure over a single `PRSA` index; Thesis §4.5/§5.7 also defines list-indexed `IStar P xs` (`A → Pred R`) alongside two-index path closure `IStar R i₁ i₂` (`I → I → Pred R`, POPL §5).
2. **Polynomial `×` vs. `⊗` vs. `∥`:** Kondyrev–Spivak pairs parallel live wires via the **Cartesian product** $y^A \times y^B \cong y^{A+B}$ (and acts on `Int(Poly_★)` via `Para_×`). Aberlé App. A uses **Dirichlet product** $(A, B) \otimes (C, D) := (A \times C, \lambda (a, c) \mapsto B(a) \times D(c))$ ($y^A \otimes y^B = y^{A \times B}$) inside **parallel sum** $p \parallel q \cong p \oplus q \oplus (p \otimes q)$ and connects `Free` to `Mealy` via `Libkind–Spivak 2025` $p \otimes c_{[q, y]} \to y$.
3. **Two different meanings of `RVSDG`:** Lawrence §5.5 coins *RVSDG* for an imperative PDG-equivalent Petri-net with binary `γ`-nets, `iter` tail-call nodes, coalescing/tail-sharing partition `H`, and explicit `MOV`s; Reissmann et al. (2020) uses *RVSDG* for hierarchical structured region DAGs (`γ`, `θ`, `λ`).
4. **Strict `Own 𝜖` vs. equivalence-based `Emp`:** Rouvoet defines `Emp := Own e` strictly by identity (`e ≡ r`), making `∗-idˡ` hold on `Own` and `∗-id⁻ˡ` depend on `≈-respects`; defining `Emp` up to `(≈)` builds equivalence invariance into `Emp` while keeping the `≈-respects` side condition on `∗-id⁻ˡ`.
5. **Non-determinism & missing higher coherence in `PRSA`s:** A minimal `PRSA` omits functionality, cancellativity, positivity, and pentagon/involution coherence. Every re-association of `Intf` (`CrossSplit`) and generic authoritative resource (`Market` vs. Iris `Auth`) is shaped by which axioms actually hold.
6. **Three printed errata in Rouvoet's texts:** Never copy POPL 2021 p. 22:14 `Binds E₁ I₂ E₂⁻ I₂⁻` (swapped `E₁⁻`/`E₂⁻`; fixed in Thesis Fig. 5.10 p. 132), the temporarily swapped `"imports"`/`"exports"` prose beside the formal rules (POPL pp. 22:14, 22:18; Thesis pp. 132, 137), or POPL p. 22:16 `∗-idˡ : ∀[ P ⇒ P ∗ Emp ]` (fixed in Thesis p. 81).
