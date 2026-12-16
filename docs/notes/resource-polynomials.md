# Where is the polynomial in Rouvoet’s command rule?

**One returning call.** Sonatina uses the same dependent polynomial action twice. Applied to the expanded resource interface, it gives the type of a command paired with a continuation. Applied to a specification of that interface, it gives the type of evidence for that particular continuation. Both applications retain the splits used to issue the command and resume the caller.

This calculation concerns one layer of Rouvoet’s command trees. Sonatina’s [sequent language](../architecture/sequents.md#judgments-and-rules) uses a cut as its command. A [pure cut](../architecture/verification.md#verifying-a-pure-cut) splits syntactic occurrences. How to express a transfer of runtime resources at such a cut remains open.

## Start with the predicates

For an interface \(I=(A,D)\), a [dependent polynomial](../../Prelude/Container/Section.lean#L68) \(S\) gives a family \(S_0(a)\) at each input and a family \(S_1(a,h,d)\) at each witness \(h:S_0(a)\) and reply \(d:D(a)\). Let \(K(d)\) be the goal after that reply. The [dependent action](../../Prelude/Container/Section.lean#L83) is

$$
\mathrm{act}(S,a,K)
= \sum_{h:S_0(a)}\prod_{d:D(a)}\big(S_1(a,h,d)\to K(d)\big).
$$

C. B. Aberlé defines the two families in [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.1, Definition 5.1. Her [`⊙Dep` on p. 25](https://arxiv.org/pdf/2604.01303v1#page=25) takes \(K(d)=F(k(d))\) for a continuation \(k\) and a requirement \(F\) on its result.

For a resource carrier \(R\), Sonatina takes [the base interface](../../Prelude/Separation/Polynomial.lean#L26) \(I_R=(R,\lambda r.\,R)\). A [resource interface](../../Prelude/Separation/Polynomial.lean#L30) \(P=(C,B)\) is a dependent polynomial over \(I_R\). Its two fields describe data. \(C=P.\mathrm{Pre}\) is a command predicate on \(R\). Given a command \(c:C(a)\) sending \(a\), \(B(c)=P.\mathrm{Post}(a,c)\) is a response predicate on \(R\). A response \(y:B(c)(b)\) supplies \(b\). Behavioral requirements enter [separately](#specify-the-same-interaction).

To form a call, give \(R\) a proof-relevant separation algebra. For a result predicate \(X\), the [step](../../Prelude/Separation/Polynomial.lean#L45) has type

$$
\mathrm{Step}_P(X)=\sum^{*}_{c:C}\big(B(c)\mathbin{-\!*}X\big).
$$

A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §4.8, pp. 95–96, Figure 4.8, uses this rule with a recursive command tree in the place of \(X\). The dependent separating conjunction puts the command on one part of the resource. The continuation keeps the other part and must accept every compatible response.

## Expand the two connectives

Expand [conjunction](../../Prelude/Separation.lean#L124) and [implication](../../Prelude/Separation.lean#L239) at an initial index \(t\). Sending \(a\) leaves \(f\) with the caller. A reply supplies \(b\), which combines with \(f\) to resume at \(u\). Sonatina records both compositions in the [expanded interface](../../Prelude/Separation/Polynomial.lean#L62) \(\widehat P\) over \(I_R\).

$$
\begin{aligned}
\widehat P_0(t) &= \sum_{a,f:R}\sum_{c:C(a)}\mathrm{Sep}(a,f,t),\\
\widehat P_1(t,(a,f,c,e),u) &= \sum_{b:R}\sum_{j:\mathrm{Sep}(f,b,u)} B(c)(b),\\
\mathrm{Step}_P(X)(t)
&\cong \mathrm{act}(\widehat P,t,X)
= \sum_{s:\widehat P_0(t)}\prod_{u:R}\big(\widehat P_1(t,s,u)\to X(u)\big).
\end{aligned}
$$

An [issue](../../Prelude/Separation/Polynomial.lean#L48) \(s\) remembers the command and its split \(e\). A [reply](../../Prelude/Separation/Polynomial.lean#L55) remembers the response \(y\) and its split \(j\). To obtain the [polynomial layer](../../Prelude/Separation/Polynomial.lean#L66), take the continuation \(k\) to the function sending \(u,(b,j,y)\) to \(k(j,y)\). The inverse packs \(j,y\) with their indices. The index \(u\) can differ from \(t\). Keeping it determines the type of the result.

## Specify the same interaction

At a fixed input \(t\), [`atIndex`](../../Prelude/Container/Section.lean#L95) turns \(\widehat P\) into an ordinary [container](../../Prelude/Separation/Polynomial.lean#L64). Its shapes are issues \(s\) and its directions are pairs \(d=(u,r)\) in \(D_t(s)=\sum_{u:R}\widehat P_1(t,s,u)\). A [specification](../../Prelude/Separation/Polynomial.lean#L89) gives a dependent polynomial \(S_t\) over this container for every \(t\). This time the two families are a precondition on the issue and a postcondition on the reply, dependent on the chosen admission.

Fix the issue and write \(k(d)\) for its continuation applied to the indexed reply. For a requirement \(Q(u,x)\) on the result, [`Check`](../../Prelude/Separation/Polynomial.lean#L101) is the second application of the action.

$$
\mathrm{act}\big(S_t,s,\lambda d.\,Q(d_1,k(d))\big)
= \sum_{h:\mathrm{Pre}(s)}
\prod_{d:D_t(s)}
\big(\mathrm{Post}(s,h,d)\to Q(d_1,k(d))\big).
$$

The admission \(h\) is chosen before the reply. With \(h\) fixed, [`Verify`](../../Prelude/Separation/Polynomial.lean#L106) expresses the product as a [dependent separating implication](../../Prelude/Separation.lean#L133) at \(f\). The postcondition and the continuation use the same split \(j\) and response \(y\). Referring to the issue grants no second ownership of the resources sent.

## What would be needed at a sequent cut?

For `let y = H(x) in y + z`, the caller can keep the value of `z` and its associated permissions in the continuation. The callee can then have an interface mentioning only `x` and its result. The continuation needs a representation of its captured value as well as an account of what it owns. A resource index alone cannot recover the value.

Suppose the caller holds an exclusive cell and a provider attempts to return ownership of the same cell. No resumption split exists. The universal condition on the continuation has no case to check for that reply. [Linking a returning provider](resource-lenses.md#linking-a-returning-provider) requires an actual reply with a split. Outcomes that never resume remain open.

## Lean derivation

[Poly.expose](../../Prelude/Separation/Polynomial.lean#L69) identifies a step with the first action. [Poly.natural](../../Prelude/Separation/Polynomial.lean#L84) shows that mapping any family \(X(u)\to Y(u)\) commutes with the translation. [Poly.verifyIso](../../Prelude/Separation/Polynomial.lean#L111) identifies the pair of an admission and a dependent wand with the second action. Both isomorphisms use identity in `Type` and reduce in both directions. [adaptCaller](../../Sonatina/Checks/Universes.lean#L65) exercises verification at independent universe levels.

The calculation uses discrete resource indices. Transport along the algebra’s resource equivalence and [coherence under reassociation](resource-lenses.md#why-fusion-needs-a-proof) require further laws.
