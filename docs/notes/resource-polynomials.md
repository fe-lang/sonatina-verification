# Where is the polynomial in Rouvoet’s command rule?

**Result for one interaction.** Expanding the separating connectives gives an indexed polynomial on families of types over resources. Both resource compositions survive the expansion. A specification over that polynomial gives a dependent separating implication about the particular continuation. The [Lean derivation](#lean-derivation) checks these correspondences for arbitrary predicates. [Resource-sensitive lenses](resource-lenses.md) derive one-call substitution and identify when reassociating adapters can change a resumption witness.

## Start with the predicates

In A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, pp. 95–96, Figure 4.8, the command, its possible responses and the result of the computation all live in the logic of session contexts. Abstract the carrier to a proof-relevant separation algebra \(R\). Write \(\mathrm{Pred}(R)\) for \(R\to\mathrm{Type}\).

$$
C:\mathrm{Pred}(R),\qquad
B:\prod_{a:R}C(a)\to\mathrm{Pred}(R),\qquad
X:\mathrm{Pred}(R).
$$

The recursive occurrence in the impure branch of Rouvoet’s command tree occupies the place of \(X\) in

$$
F(X)=\sum^{*}_{c:C}\big(B(c)\mathbin{-\!*}X\big).
$$

Here the sum is dependent separating conjunction. The continuation owns the part left behind when issuing \(c\). It accepts a response together with a witness that its resources combine with that retained part.

## Expand the two connectives

At an initial index \(t\), expand [Conj and Wand](../../Prelude/Separation.lean). Name the command resource \(a\), the retained resource \(f\), the response resource \(b\) and the resumption index \(u\).

$$
\begin{aligned}
S(t) &= \sum_{a,f:R}\sum_{c:C(a)}\mathrm{Sep}(a,f,t),\\
D(a,f,c,e) &= \sum_{b,u:R}\sum_{j:\mathrm{Sep}(f,b,u)} B(c)(b),\\
F(X)(t) &\cong \sum_{s:S(t)}\prod_{d:D(s)} X(\mathrm{next}(d)),
\qquad \mathrm{next}(b,u,j,y)=u.
\end{aligned}
$$

A shape remembers the command and its issue split \(e\). A direction remembers the response and its resumption split \(j\). To translate a continuation \(k\), send \(d\) to \(k(j,y)\). The inverse packages \(j,y\) with their indices. Both round trips hold by reduction. Mapping the results by any family \(X(u)\to Y(u)\) commutes with this translation.

The index \(u\) can differ from \(t\). Omitting it from the extension loses the type at which the continuation resumes. These are ordinary indexed polynomials over the discrete resource indices. Transport along the algebra’s resource equivalence and coherence under reassociation require further laws.

## Specify the same interaction

At each \(t\) the pair \((S(t),D)\) is an ordinary container. Use [DepPoly](../../Prelude/Container/Section.lean) over this container, following C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.1, Definition 5.1 and §5.2. For \(Q(u,x)\) a requirement on the result, the proposed lift over \((s,k)\) is

$$
\sum_{h:\mathrm{Pre}(s)}
\prod_{d:D(s)}
\big(\mathrm{Post}(s,h,d)\to Q(\mathrm{next}(d),k(d))\big).
$$

The continuation receives the actual reply. Its verification additionally receives the postcondition for the chosen admission \(h\). Fixing \(h\), the product is a [dependent separating implication](../../ARCHITECTURE.md#dependent-separation-at-the-hole) at \(f\). The conclusion can refer to the exact \(j\), \(y\) and \(k(j,y)\). In the derivation, `Pending` records the command, issue split, continuation and admission at the retained index. Recording which command was issued grants no second ownership of its resources.

## What a compiler must still establish

For `let y = H(x) in y + z`, the caller can keep the value of `z` and its associated permissions in the continuation. The callee can then have an interface mentioning only `x` and its result. The continuation needs a representation of its captured value as well as an account of what it owns. A resource index alone cannot recover the value.

A concrete failure distinguishes the continuation rule from a rule for linking a provider. Suppose the frame holds an exclusive cell and a provider attempts to return ownership of the same cell. No resumption split exists. The universal condition on the continuation has no case to check for that reply. [Linking a returning provider](resource-lenses.md#linking-a-returning-provider) requires an actual reply with a split. Outcomes that never resume remain open.

Co-contextual label binding has its own [interface algebra](../architecture/binding.md#one-binary-join). Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=20), POPL 2021, §§4.4–5, Figure 5, use predicates on label contexts and interfaces to construct code. The correspondence here concerns a command tree layer. Interpreting label bindings in \(\mathrm{Int}(\mathrm{Poly}_\star)\) and proving agreement under nesting remain distinct obligations.

## Lean derivation

[Poly.Step](../../Prelude/Separation/Polynomial.lean#L34) uses the separating connectives directly. [Poly.expose](../../Prelude/Separation/Polynomial.lean#L58) identifies it with the indexed extension, and [Poly.natural](../../Prelude/Separation/Polynomial.lean#L73) checks the action on continuation results. [Poly.verifyIso](../../Prelude/Separation/Polynomial.lean#L106) identifies the dependent wand with the polynomial verification rule. Both isomorphisms use identity in `Type` and reduce in both directions. [adaptCaller](../../Sonatina/Checks/Universes.lean#L130) uses both directions at independently quantified universe levels.
