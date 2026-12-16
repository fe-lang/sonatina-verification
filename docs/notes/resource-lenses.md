# How does a polynomial lens retain resources across a call?

**Supporting calculation.** This note studies one returning interaction in the separation library. Using its fusion law for a [sequent](../architecture/sequents.md) would require showing that its continuation satisfies the same hypotheses.

An adapter implements one request to \(P\) by issuing one request to \(Q\), decoding the reply and resuming the original caller. Both interfaces use the same proof-relevant separation algebra \(R\). The [one-step polynomial](resource-polynomials.md) describes calls that can change the total resource index. The construction below also accounts for an adapter’s private resources during the call.

The main distinction for an optimizer is between composing two translations in the caller and fusing them before seeing the caller. [Lean checks a case where the two return different witnesses](#why-fusion-needs-a-proof), even though both satisfy the same local contract.

## Derive the local operation

For ordinary polynomials \(P=(C,B)\) and \(Q=(D,E)\) the lens type can be written

$$
\prod_{c:C} Q(B(c)) =
\prod_{c:C}\sum_{d:D}\big(E(d)\to B(c)\big).
$$

The implementation offers \(P\) and needs \(Q\). This orientation follows C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=2), arXiv:2604.01303v1, 2026, §§2.1–2.2. Use the pointwise closure of Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=16), POPL 2021, §§4.1–4.2. Apply the command rule of A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, pp. 95–96, Figure 4.8, with the source response predicate as the result.

This gives the proposed [Local](../../Prelude/Separation/Lens.lean#L139) type directly in the logic

$$
\mathrm{Local}(P,Q) =
\prod_{a:R}\prod_{c:C(a)}
\left(\sum^{*}_{d:D} \big(E(d)\mathbin{-\!*}B(c)\big)\right)(a).
$$

The input is the source command at \(a\). The result consists of a target command \(d:D(b)\), a split \(\alpha:\mathrm{Sep}(b,h,a)\) and a decoder \(k:(E(d)\mathbin{-\!*}B(c))(h)\). The decoder keeps \(h\). Given \(y:E(d)(v)\) and \(i:\mathrm{Sep}(h,v,w)\) it produces \(k(i,y):B(c)(w)\). The caller’s resources are outside the input of this operation. [Ordinary.agrees](../../PreludeTests/ResourceLens.lean#L30) embeds an ordinary container lens at trivial resources and checks its action on every extension.

## Extend across the caller

Write \(p\cdot q\sim r\) for a witness of \(\mathrm{Sep}(p,q,r)\). Here \(r\) is a supplied index. A pair \(p,q\) need not determine \(r\). [Local.extend](../../Prelude/Separation/Lens.lean#L146) uses two applications of the PRSA associativity operation.

| Phase | Supplied witnesses | Constructed witnesses |
| --- | --- | --- |
| Issue | \(b\cdot h\sim a\) and \(a\cdot f\sim t\) | \(b\cdot g\sim t\) and \(h\cdot f\sim g\) |
| Resume | \(f\cdot h\sim g\) and \(g\cdot v\sim u\) | \(f\cdot w\sim u\) and \(h\cdot v\sim w\) |

The first row retains the adapter’s resources \(h\) together with the caller’s \(f\). Commute their split for the second row. Use the inner witness \(h\cdot v\sim w\) for \(k\) and give the outer witness \(f\cdot w\sim u\) to the caller along with the decoded reply. The caller resumes at exactly \(u\), which can differ from \(t\).

These two rows implement the forward and backward parts of an [indexed lens](../../Prelude/Separation/Lens.lean#L26). With \(I_P(t)\) the issues and \(J_P(s,u)\) the replies at \(u\), the types are

$$
\begin{aligned}
\mathrm{send}_t &: I_P(t)\to I_Q(t),\\
\mathrm{back}_{t,s,u} &: J_Q(\mathrm{send}_t(s),u)\to J_P(s,u).
\end{aligned}
$$

An arbitrary indexed lens sees the caller’s split. A local adapter gives a uniform way to construct one without inspecting the caller when choosing the target command. No converse representation theorem is assumed.

[Identity](../../Prelude/Separation/Lens.lean#L32) and [composition](../../Prelude/Separation/Lens.lean#L36) keep the indices fixed. For successive lenses \(l,m\), send through \(l\) then \(m\) and decode through \(m\) then \(l\). [applyTrans](../../Prelude/Separation/Lens.lean#L60) establishes equality of the resulting interactions including their witnesses. [natural](../../Prelude/Separation/Lens.lean#L79) allows any pointwise map on continuation results.

## Verify locally

[Contract](../../Prelude/Separation/Lens.lean#L127) describes a command and its returned resources independently of the caller. Following Aberlé §5.1, given a source admission \(p:S_0(c)\), the [local verification](../../Prelude/Separation/Lens.lean#L162) must supply

$$
\sum_{q:T_0(d)}
\prod_{v,w:R}\prod_{i:\mathrm{Sep}(h,v,w)}\prod_{y:E(d)(v)}
\big(T_1(d,q,v,y)\to S_1(c,p,w,k(i,y))\big).
$$

Here \(S\) and \(T\) denote the source and target contracts. The evidence must concern the actual decoder. [Verified.extend](../../Prelude/Separation/Lens.lean#L173) lifts this proof to every compatible caller by using the same inner split that the decoder receives.

[Lens.Lift](../../Prelude/Separation/Lens.lean#L84) gives a [Hom.Lift](../../Prelude/Container/Action.lean#L30) at each input index. Its [action](../../Prelude/Container/Action.lean#L24) at an admitted issue chooses a target admission and decodes evidence for each reply. These specifications can inspect the issue and resumption splits. [Composition](../../Prelude/Separation/Lens.lean#L95) uses [Action.seq](../../Prelude/Container/Action.lean#L118) at each admitted issue. [checkTrans](../../Prelude/Separation/Lens.lean#L107) proves that composing lifts gives the same verification evidence as applying each in turn.

## Linking a returning provider

A provider supplies a direction at each issue, including a split for the return. [runApply](../../Prelude/Separation/Lens.lean#L65) gives the caller the same result and resource index whether the compiler translates the call or wraps the provider. [Lift.provider](../../Prelude/Separation/Lens.lean#L113) uses [Action.eval](../../Prelude/Container/Action.lean#L52) to verify the wrapped provider. [runCheck](../../Prelude/Separation/Lens.lean#L118) proves the corresponding identity for evidence when the provider satisfies the target specification. The provider is total on issues even where its contract imposes no obligation. Its type rules out an incompatible return. Establishing that a machine supplies such a provider is a separate obligation.

In [Cells](../../PreludeTests/ResourceLens.lean#L35), the caller keeps \(z\). An outer adapter keeps \(a\) and an inner adapter keeps \(b\). The provider receives \(n\) and returns it unchanged. On return, the inner decoder adds \(b\), the outer decoder multiplies by \(a\) and the caller adds \(z\). [returns](../../PreludeTests/ResourceLens.lean#L98) and [verified](../../PreludeTests/ResourceLens.lean#L105) check the result \((n+b)a+z\), the restored index and the contract derivation. [noAlias](../../PreludeTests/ResourceLens.lean#L115) excludes a second owner of the caller’s cell. The Lean closures capture the data explicitly. Their use of values is unrestricted in the host language. The algebra tracks exclusive slots.

## Why fusion needs a proof

Let \(l:P\to Q\) and \(m:Q\to T\) be local adapters. Compare two ways to compile a call.

1. Extend both adapters across their callers, then compose their indexed lenses.
2. [Fuse](../../Prelude/Separation/Lens.lean#L158) by translating the request made inside \(l\) through \(m\). Extend that one adapter across the caller.

[Verified.fuse](../../Prelude/Separation/Lens.lean#L183) proves the second construction satisfies the composite local contract. [Cells.fusedReturns](../../PreludeTests/ResourceLens.lean#L100) gives the same result as the first construction for all inputs of the three-cell client and its echo provider. The equation for arbitrary proof-relevant algebras fails.

**Counterexample.** In [Tagged](../../PreludeTests/ResourceLens.lean#L122) there is one resource index. Each composition witness carries two bits. Reassociation sends the inner and outer witnesses \((i,o)\) to the new outer and inner witnesses \((\mathrm{flip}(o),i)\). The function \(\mathrm{flip}\) toggles the second bit exactly when the first is set. Reverse rotation recovers both witnesses. These choices satisfy the operations required by the current PRSA interface.

All issue witnesses are \((0,0)\), so [the outgoing issues agree](../../PreludeTests/ResourceLens.lean#L173). A constant provider returns \((1,0)\) as the split. The original caller projects the second bit.

| Construction | Caller’s return witness | Observation |
| --- | --- | --- |
| Two extensions | \((1,0)\) after two flips | false |
| Fused extension | \((1,1)\) after one flip | true |

The [staged](../../PreludeTests/ResourceLens.lean#L170) and [fused](../../PreludeTests/ResourceLens.lean#L171) lifts verify a contract on the unit payload. [distinguishes](../../PreludeTests/ResourceLens.lean#L180) and [noAgreement](../../PreludeTests/ResourceLens.lean#L185) refute equality of the two results and agreement of the corresponding polynomial maps. This tests the strength of the abstract laws. It supplies no counterexample for Rouvoet’s concrete label algebra.

**Sufficient check at a call site.** [runAgreement](../../Prelude/Separation/Lens.lean#L70) asks for identity of the translated issue and pointwise identity of the backward direction maps after transporting along that identity. This suffices for equality of the complete result under every total returning provider. A compiler could also prove a weaker [contextual equivalence](../../ARCHITECTURE.md#contextual-equivalence) when an observation policy hides some witness differences.

## What would settle the compiler question?

For a chain of \(n\) staged translations, issuing and then decoding a single call requires one forward and one backward action per layer. Each local extension uses PRSA reassociation on issue and return, with possible recomputation of the retained split. Its cost depends on the algebra. The Lean representation uses functions, so fusion alone promises no speedup. A compiler needs a finite representation of captured data and a cost comparison before selecting the fused adapter.

For [occurrence splits](../../Sonatina/Binding.lean#L131), reassociation preserves each injection. Does that suffice to show that a continuation observes the same reply after fusion? The counterexample above shows why an answer must identify what the continuation can inspect.

The [reindexing study](reindexing.md) compares these same stages under an invertible change of presentation and tests two lifts of the comparison. The present results concern one call, a fixed resource carrier and strict equality of the resumption index across translation. Calls that never return, iteration, translations between resource carriers and agreement with nested \(\mathrm{Int}(\mathrm{Poly}_\star)\) wiring need additional semantics.
