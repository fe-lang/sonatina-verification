# VSDG / RVSDG, `Int(Poly_★)` + `Para_×` Wiring, and Premonoidal State

Primary reference for **Lawrence (2007)** (UCAM-CL-TR-705), **Reissmann et al. (2020)** (*RVSDG: An Intermediate Representation for Optimizing Compilers*, ACM TACO 17(1)), **Kondyrev & Spivak (2025/2026)** (`arXiv:2509.05462v2`), and **Román & Sobociński (LMCS 2025)** (`DOI:10.46298/LMCS-21(2:9)2025`).

---

## 1. Lawrence (2007) VSDG & RVSDG vs. Reissmann et al. (2020)

A common conflation: **Lawrence (2007)** defines *both* the flat VSDG (§2.6) and the original PDG-equivalent RVSDG (§5.5), whereas **Reissmann et al. (2020)** uses *RVSDG* for structured hierarchical region DAGs.

| Dimension | Lawrence VSDG (§2.6) | Lawrence RVSDG (§5.5) | Reissmann et al. RVSDG (2020) |
| --- | --- | --- | --- |
| **Role** | Unordered functional IR | Imperative midpoint `≈ PDG` | Structured optimization IR |
| **Graph form** | Bipartite hierarchical Petri-net `(S, T, E)` | Hierarchical Petri-net `(S, T, E, H)` with sharing partition `H` | Acyclic structured region graphs (`op`, `γ`, `θ`, `λ`) |
| **Conditionals** | Flat non-strict `γ` multiplexers | Binary `γ`-nets `{g, t^true, t^false}` | Structured multi-region `γ` nodes |
| **Loops** | Infinite regular `μ`-fixpoints (§2.6.6) | Finite `iter` tail-call nodes (§5.5.2) | Structured tail-controlled `θ` regions |
| **State / Effects** | Single linear state token (§2.6.7) | Single linear state token | Multiple state edges for disjoint chains |
| **Ordering & sharing** | Reuse-sharing via hash-consing; unordered | Red tail-sharing + green coalescing (`H`) + explicit `MOV`s + Ch. 6 serializing edges | Unordered within atomic regions; structured boundaries |

### 1.1 Lawrence VSDG Semantics, Fairness & State Linearity (§2.6–2.7, App. B)

- **Formal net (§2.6):** Directed labelled hierarchical Petri-net $G = (S, T, E, S_{\text{in}}, S_{\text{out}})$, $S \cap T = \emptyset$, places $S$ split into value and state places, each non-input place has unique producer ${}^\circ s$. Hierarchy flattens purely syntactically (§2.6.5) and adds no semantics on its own (§2.7.2).
- **Trace vs. observable semantics (§2.7.1):** Proceduralization / sequentialization is **semantic refinement**: narrowing nondeterministic execution traces (`VSDG ⊇ PDG/RVSDG ⊇ CFG`) while preserving the deterministic observable image (returned values, side-effect sequences, and termination behavior).
- **Lazy/fair evaluation (§2.7.2):** Only paths to $S_{\text{out}}$ not blocked by an already-evaluated `γ` are redexes (discarded pure nodes never evaluate). Infinite `μ`-loops take domain semantics $\mathcal{D} = \mathcal{V}_\bot$ under **finite-speculation fairness** (finite speculation allowed; non-terminating speculation disallowed).
- **State-edge linearity (App. B.4–B.7):**
  - Every non-`γ` transition has `(0,0)` or `(1,1)` state ports; state `γ`-nodes take 2 state inputs and 1 output.
  - App. B.4 proves even the state monad is too expressive: `let a = OPER 'a' in let b = OPER 'b' in if (P) then b else a >> b` is **illegal** in VSDG because a single static transition `b` cannot receive two distinct incoming states without first merging them via a `γ`.
  - App. B.5 requires every transition $t$ to have a unique earliest state dominator ($|V^0(t)| = 1$) and every `γ` predicate to be computable before state branches diverge.
  - **App. B.6 (p. 174)** sketches *derestricting state into disjoint chunks* to allow non-aliasing reordering, warning that splitting/merging chunks breaks simple port-arity invariants unless backed by an explicit aliasing or separation discipline.
  - **App. B.7 (pp. 174–175)** prefers explicit zero-divisor `γ`-guards over stateful Potentially-Excepting Operations (PEOs), warning explicitly that *unregionalized* `γ`-guards do not prevent speculating divisions ahead of the branch test (whereas structured `γ` regions forbid moving effects/faults across region boundaries without explicit speculation).

### 1.2 Lawrence u-VSDG Sharing Theory, Exact Ch. 5 Counts, & RVSDG (§5.2–5.5)

- **u-VSDG (§5.2–5.3):** Maximally cloned tree-like VSDG (infinite for unfolded loops) annotated with two disjoint commuting equivalence partitions:
  - **Reuse-sharing (`⇝ʳ`, blue):** Same operands/past ($s_1 \stackrel{r}{\leadsto} s_2 \Rightarrow {}^\circ s_1 \stackrel{r}{\leadsto} {}^\circ s_2$). Compiles to **1 CDG parent** (computed early; may speculate).
  - **Tail-sharing (`⇝ᵗ`, red):** Same continuation/future ($\gamma$-components $s^{\text{true}} \stackrel{t}{\leadsto} s^{\text{false}} \stackrel{t}{\leadsto} s^{\text{res}}$; $s_1 \stackrel{t}{\leadsto} s_2 \Rightarrow s_1^\bullet \stackrel{t}{\leadsto} s_2^\bullet$). Compiles to **multiple CDG parents** (computed late; may duplicate in df-PDG).
  - **Same-dependants rule (§5.3, p. 102):** Governs **CDG parent placement when `γ`-nodes themselves are tail-shared**: if $[g_k]^r \stackrel{t}{\leadsto} [g_i]^r$ and $t$ reaches $g_i$ on true/false, $t$ must be tail-shared across every $[g_k]^r$ reaching them the same way — otherwise $N(t)$ is hoisted/speculated to a common ancestor of $N(g_i) = N(g_k)$ (requiring disjoint speculative target registers, §5.3 p. 103). Merging simple consumers `f` after one `γ` (Fig. 5.6) instead uses the §5.2 place tail-sharing rule (`s₁ ⇝ᵗ s₂ ⇒ s₁• ⇝ᵗ s₂•`).
  - **Benchmark figures in Ch. 5:**
    - Fig. 5.6 (`p. 100`): `if (P) then f(g(h(x))) else f(g'(h(x)))` reduces 6 assignment/op transitions → 4 ops (or 7 → 5 boxes counting `γ`/`P?`).
    - Fig. 5.7 (`§5.3.1, p. 104`, counting assignments/`MOV`s along the 3 branches of `if (P1) (A,X) else if (P2) (B,X) else (A,Y)`): **5.7(a)** tail-sharing: 5 static / `2-2-2` dynamic (duplicates `r1=A` or `r2=X`); **5.7(b)** reuse-sharing: 4 static / `2-3-3` dynamic (speculates `A` and `X`); **5.7(c)** hybrid with explicit `MOV`s: 6 static / `3-3-3` dynamic (speculates `rA=A`).
- **Loop optimizations as cuts (§5.4, Figs. 5.8–5.10):**
  All classic loop transformations arise as sharing partitions / **two isomorphic cuts** on the infinite u-VSDG loop tree:
  - **Fig. 5.8:** Baseline rolled loop (distance-1 tail sharing).
  - **Unpeeling (§5.4):** `while (P) do C → if (P) { C; while (P) do C }` (first iteration left unshared from remaining rows).
  - **Fig. 5.9(b):** Loop unrolling (distance-`k` tail sharing, shown for `k = 2`).
  - **Fig. 5.9(a):** Software pipelining (partial unpeeling + same-dependants speculation; isomorphic cuts).
  - **Fig. 5.10:** Loop-invariant code motion (`5.10(a)` reuse-shared = hoisted; `5.10(b)` tail-shared = inside loop).
- **Lawrence §5.5 RVSDG:** Enforces **strict nets** vs. **binary `γ`-nets**, **`iter` nodes**, **green coalescing edges (`!`)** vs. **red tail-sharing edges (`!ᵗ`)** (`H`), explicit calling-convention **`MOV`s**, and **operand-group duplication-freedom** ($\forall \theta \in \Theta, \forall t_1, t_2 \in {}^\bullet\theta.\; O(t_1) \subseteq O(t_2) \lor O(t_2) \subseteq O(t_1)$). Ch. 6 adds acyclic serializing edges for intra-region scheduling.

---

## 2. Kondyrev & Spivak (2025/2026): `Int(Poly_★)` + `Para_×` Control Wiring

### 2.1 `Poly`, Typed `Set[L]`, and Pointed `Poly_★` (§1–§2)

- **Polynomial functors:** $p = \sum_{i : p(1)} y^{p[i]}$ where positions $p(1)$ are **control regions** and directions $p[i]$ are **data slots**. For typed wires over category $L$, **`L-Set := Fun(L, Set)`** is the category of $L$-copresheaves (`L → Set`), and **`Set[L]`** has objects given by formal sums of representables $\sum_{i:I} y^{A_i}$ with exponents $A_i \in L\text{-Set}$ (`Set[{y}] ≃ Poly`, Eq. (7)).
- **Naturality separates control from data:**
  $$\text{Poly}(p, p') \cong \sum_{\varphi_1 : p(1) \to p'(1)} \prod_{i : p(1)} \text{Set}(p'[\varphi_1(i)],\, p[i])$$
  A `Poly` morphism routes control regions forward ($\varphi_1$) and pulls/copies/permutes data slots backward (`Set(p'[φ₁(i)], p[i])`). By naturality, wiring diagrams **never inspect or branch on runtime data values** (Remark 3.5); only box *fillers* in an algebra (`⟦−⟧_X`) test values.
- **Exact operators in Kondyrev–Spivak (warning against `⊗`/`◁` confusion):**
  - **Coproduct `(0, +)`:** Sums control positions ($(p + q)(1) = p(1) + q(1)$) — mutually exclusive branches.
  - **Cartesian product `(1, ×)`:** $(p \times q) \cong \sum_{(i,j)} y^{p[i] + q[j]}$ ($y^A \times y^B \cong y^{A + B}$) — **pairs discrete control tags AND places data wires in parallel**. Neither Dirichlet `⊗` ($y^A \otimes y^B = y^{A \times B}$) nor substitution `◁` appears in KS.
- **Pointed / Partial Polynomials `Poly_★`:** For any lextensive `C` (Prop. 2.8 proves `Set[L]` is lextensive with all points isolated, connected objects = representables $y^A$), decidably partial maps `c ⇀ d` form a category **isomorphic to the Kleisli category** of `(- + 1)` (`Poly_★(a, b) = Poly(a, b + 1)`, Lemma 2.7), with orthogonal **(R, C)** factorization (`restriction ; total`, Lemma 2.9). `(Poly_★, 0, +)` is cocartesian and **uniform traced** (Hasegawa uniformity, Lemma 2.26, Cor. 2.27), computed elementwise by terminal coalgebra iteration over `(ℕ × B) + 1` (Prop. 2.11).

### 2.2 Compact Closed `Int(Poly_★)`, Operad `W`, `∇_a`, and `Para_×` (§3)

- **Objects (boxes):** Pairs $P = (P^-, P^+)$ of entrance and exit polynomials.
- **Morphisms in `Int(Poly_★)`:** $\phi : (P^-, P^+) \leadsto (Q^-, Q^+)$ is a Kleisli map $Q^- + P^+ \to Q^+ + P^- + 1$ in `Poly_★` (`+ 1` = undefined / dropped control region `★`, Remark 3.6).
- **Monoidal product `(0, +)`:** Componentwise $(P_1^- + P_2^-, P_1^+ + P_2^+)$, dual $(P^-, P^+)^* = (P^+, P^-)$, unit $(0, 0)$. **Warning 3.2:** `Int(Poly_★)` is **NOT cocartesian** even though `Poly_★` is!
- **Operad `W` & traced nesting `◦ₙ`:** `W(P₁, …, P_N; Q) := Int(Poly_★)(P₁ + ··· + P_N, Q)` (Eq. (21)); composition $\psi \circ_n \phi$ routes loop-back wires through $\text{Tr}^{Q_n^+}$ (Eq. (26)).
- **`W`-algebras & Branch Merging `∇_a` (§3.3):** By Theorem 3.8 ([SSR17]), `W`-algebras correspond to bijective-on-objects traced functors `Poly_★ → C`. By Prop. 3.10 & Remark 3.11, every `a : Ob Poly` in `C` acquires a **commutative-monoid supply** $(\nabla_a : a + a \to a,\; !_a : 0 \to a)$ merging two control branches into one with data wires carried through unchanged (`C` is traced, not necessarily cocartesian). Example algebra `⟦(p⁻, p⁺)⟧_X := Set_★(p⁻(X), p⁺(X))` (Eq. (27)).
- **Bypassing via `W' := Para_×(Int(Poly_★))` (§3.4 Def. 3.12, Lemma 3.13, Eq. (29)):**
  - Multiplication gives a distributive algebroidal actegory `(×) : Poly^≅ × Int(Poly_★) → Int(Poly_★)` sending $m \cdot (p^-, p^+) = (m \times p^-, m \times p^+)$, compatible with `Tr`.
  - A multimorphism $P_1, \dots, P_N \to Q$ in `W'` picks **bypass polynomials** $M_1, \dots, M_N \in \text{Ob}(\text{Poly})$ and a total `Poly` map:
    $$Q^- + \sum_i (M_i \times P_i^+) \longrightarrow Q^+ + \sum_i (M_i \times P_i^-) + 1$$
  - Each bypass $M_i = \sum_{j : J} y^{B_{i,j}}$ captures *both* entry-region tag $j : J$ and held-aside live data $B_{i,j}$ past box $P_i$ without retyping $P_i$. Under nesting `◦ₙ`, bypasses multiply as $M_n \times L_j$ by distributivity; under `⟦−⟧_X`, `y × P` runs filler `h` as `N × h` (Example 3.14).

### 2.3 Executable Double Category & Plotkin Adequacy (§4)

When `C` is executable, the double category `Int(C_★)` is operational (**Theorem 4.6**): every enabled cell decomposes via `(R, C)` into one box evaluation plus remainder. Tracking a single connected token $v : r \rightharpoonup X_i^\pm$ through nested boxes (`pre-configuration` $\kappa$, Defs. 4.7–4.8) yields **Plotkin computational adequacy** (**Theorem 4.18**, Cor. 4.21): halting token runs coincide with the operadic denotation $\llbracket \Phi \rrbracket_X(h)(v)$.

---

## 3. Román & Sobociński (LMCS 2025): Premonoidal Effectful Categories

- **Effectful Categories (Defs. 2.1–2.5):** A premonoidal category `(C, ⊗, I)` has associative/unital whiskerings $(A \otimes \bullet)$ and $(\bullet \otimes B)$ without requiring interchange $(f \otimes \text{id}) ; (\text{id} \otimes g) = (\text{id} \otimes g) ; (f \otimes \text{id})$. An **effectful category** is an identity-on-objects strict premonoidal functor $V \to C$ whose image (the **pure** morphisms) lies in the **centre $Z(C)$**.
- **Runtime as a Resource (Theorem 3.14, Cor. 3.15):** For any effectful polygraph $(V, G)$, $\text{EffString}(V, G)(A, B) \cong \text{String}_{\text{Run}}(V, G)(R \otimes A, R \otimes B)$ (formalized via braid cliques $\text{Braid}_R$). Threading an explicit braided **runtime wire `R`** only through effectful generators (not pure ones!) preserves **locality of diagram substitution** (Remark 2.8) and recovers standard monoidal string-diagram isotopy.
- **Global State as a Semi-Frobenius Theory (§4, Def. 4.1, Figs. 14–16, Remark 4.2):** For a **single** shared global cell $X$ accessed by one sequential process, pure `copy`/`discard` comonoid generators plus effectful `get : R → R ⊗ X`, `put : R ⊗ X → R` satisfy five complete axioms:
  1. `get-get` & `get-discard` (runtime comonoid coaction);
  2. `put-put` (left-absorbing semimonoid semiaction: consecutive writes keep only the last);
  3. `get-put` (special axiom: reading then writing back the same value is no-op);
  4. `put-get` (Frobenius axiom: copying before writing equals writing then reading).
  Concurrently interleaving accesses breaks single-process assumptions (**Prop. 4.3**, races), and multiple independent memory/storage locations require an orthogonal separation/aliasing theory.
