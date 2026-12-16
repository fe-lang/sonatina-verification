# How does a polynomial lens retain resources across a call?

**One returning call.** A local adapter sees the command it implements. An indexed lens can also inspect the caller’s split. The difference is in the source of a single dependent polynomial map.

An adapter implements one request to \(P\) by issuing one request to \(Q\), decoding the reply and resuming the original caller. Both interfaces use the same proof-relevant separation algebra \(R\). The [one-step polynomial](resource-polynomials.md) describes calls that can change the total resource index. The construction below also accounts for an adapter’s private resources during the call.

The main distinction for an optimizer is between composing two translations in the caller and fusing them before seeing the caller. [Lean checks a case where the two return different witnesses](#why-fusion-needs-a-proof), even though both satisfy the same local contract.

## Derive the local operation

For ordinary polynomials \(P=(C,B)\) and \(Q=(D,E)\) the lens type can be written

$$
\prod_{c:C} Q(B(c)) =
\prod_{c:C}\sum_{d:D}\big(E(d)\to B(c)\big).
$$

The implementation offers \(P\) and needs \(Q\). This orientation follows C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=2), arXiv:2604.01303v1, 2026, §§2.1–2.2.

Now let \(P,Q\) be resource interfaces and \(\widehat P,\widehat Q\) their [expansions by issue and resumption splits](resource-polynomials.md#expand-the-two-connectives). Sonatina uses two instances of [DepPoly.Map](../../Prelude/Container/Section.lean#L102).

$$
\begin{aligned}
\mathrm{Local}(P,Q)&=\mathrm{Map}(P,\widehat Q),\\
\mathrm{Lens}(P,Q)&=\mathrm{Map}(\widehat P,\widehat Q).
\end{aligned}
$$

For each source command \(c:C(a)\), the [local map](../../Prelude/Separation/Lens.lean#L117) gives the dependent action of \(\widehat Q\) at \(a\) with goal \(B(c)\). By the [one-step calculation](resource-polynomials.md#expand-the-two-connectives),

$$
\mathrm{Local}(P,Q)\cong
\prod_{a:R}\prod_{c:C(a)}
\left(\sum^{*}_{d:D} \big(E(d)\mathbin{-\!*}B(c)\big)\right)(a).
$$

This uses pointwise closure as in Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=16), POPL 2021, §§4.1–4.2. The result consists of a target command \(d:D(b)\), a split \(\alpha:\mathrm{Sep}(b,h,a)\) and a decoder \(k\) retaining \(h\). Given \(y:E(d)(v)\) and \(i:\mathrm{Sep}(h,v,w)\), the decoder produces \(k(i,y):B(c)(w)\). Choosing the target command requires no access to the caller’s frame.

## Extend across the caller

A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §4.5, p. 85, uses tensorial strength to carry a captured value through a computation. Sonatina’s [Step.under](../../Prelude/Separation/Polynomial.lean#L133) takes a step, a split and a continuation that owns \(f\).

$$
\mathrm{Step}_Q(X)(a)\to
\mathrm{Sep}(a,f,t)\to
(X\mathbin{-\!*}Y)(f)\to
\mathrm{Step}_Q(Y)(t).
$$

For a value \(z:F(f)\), the continuation \((j,x)\mapsto\langle z,j,x\rangle\) gives strength with \(Y=F\ast X\). [retain](../../PreludeTests/ResourceLens.lean#L414) carries both \(z\) and its evidence through the call. [Local.extend](../../Prelude/Separation/Lens.lean#L129) uses \((j,x)\mapsto\langle j,x\rangle\) to make a reply to the original issue. This packages the decoded response with the split that lets the caller resume.

Write \(p\cdot q\sim r\) for a witness of \(\mathrm{Sep}(p,q,r)\). The algebra need not determine \(r\) from \(p,q\). Two applications of associativity construct the necessary splits.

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

[Identity](../../Prelude/Container/Section.lean#L111) and [composition](../../Prelude/Container/Section.lean#L115) keep the indices fixed. For successive lenses \(l,m\), send through \(l\) then \(m\) and decode through \(m\) then \(l\). [applyTrans](../../Prelude/Separation/Lens.lean#L53) establishes equality of the resulting interactions including their witnesses. [natural](../../Prelude/Separation/Lens.lean#L72) allows any pointwise map on continuation results.

## Verify locally

A [contract](../../Prelude/Separation/Polynomial.lean#L37) on \(P\) gives a dependent polynomial over \(P.\mathrm{atIndex}(a)\) for each \(a\). It sees the command and its returned resources. A specification on \(\widehat P\) can also inspect the caller’s splits. [Contract.framed](../../Prelude/Separation/Polynomial.lean#L94) gives a specification from a local contract by ignoring these splits in the precondition and postcondition.

Every [map induces a morphism](../../Prelude/Container/Section.lean#L106) at each input index. Its backward map keeps the reply index fixed. [Map.Lift](../../Prelude/Container/Action.lean#L236) requires a [Hom.Lift](../../Prelude/Container/Action.lean#L29) for each such morphism. [Lens.Lift](../../Prelude/Separation/Lens.lean#L77) uses this rule on the two expanded interfaces. [Local.Verified](../../Prelude/Separation/Lens.lean#L138) uses it with only the target expanded and its contract framed. In the local case, given source and target contracts \(S,T\) and source admission \(p:S_0(c)\), the obligation is

$$
\sum_{q:T_0(d)}
\prod_{v,w:R}\prod_{i:\mathrm{Sep}(h,v,w)}\prod_{y:E(d)(v)}
\big(T_1(d,q,v,y)\to S_1(c,p,w,k(i,y))\big).
$$

[Verify.under](../../Prelude/Separation/Polynomial.lean#L141) extends evidence for a step under a framed contract. The continuation’s obligation is a dependent separating implication at \(f\). For every split \(j:\mathrm{Sep}(f,w,u)\) and \(x:X(w)\), evidence for \(x\) must give evidence for the exact result of the continuation on \(j,x\). [Verified.extend](../../Prelude/Separation/Lens.lean#L147) uses this rule on the local proof. The inner split goes to the decoder. At the outer split, packaging the decoded response preserves its evidence unchanged because the framed contract ignores that split.

[Lens.apply](../../Prelude/Separation/Lens.lean#L47) translates the call and [Lift.check](../../Prelude/Separation/Lens.lean#L92) translates its evidence. Both use [DepPoly.act.comp](../../Prelude/Container/Section.lean#L87). On the call, it decodes the reply before resuming the continuation. On the proof, it decodes the evidence for that same reply before using the continuation’s proof.

For a local adapter \(l\) and a caller \((c,e,k)\), the compiler can plug \(k\) directly into the step for \(c\) using \(e\). It can also extend \(l\) to a lens and apply that lens to the caller. [adaptCallerDirect](../../Sonatina/Checks/Universes.lean#L89) checks that the two computations and their verification witnesses agree by definitional equality. This law concerns a single adapter. [Fusion](#why-fusion-needs-a-proof) changes how multiple adapters associate their splits.

[Composition](../../Prelude/Separation/Lens.lean#L88) sequences the two admissions and decoders. [checkTrans](../../Prelude/Separation/Lens.lean#L97) proves that composing lifts gives the same verification evidence as applying each in turn. When the resource and split types are both unit, [Ordinary.agrees](../../PreludeTests/ResourceLens.lean#L31) recovers the action of an ordinary lens and [Ordinary.liftIso](../../PreludeTests/ResourceLens.lean#L39) recovers the verification in both directions.

## Linking a returning provider

A provider supplies a direction at each issue, including a split for the return. [runApply](../../Prelude/Separation/Lens.lean#L58) gives the caller the same result and resource index whether the compiler translates the call or wraps the provider. [Lift.provider](../../Prelude/Separation/Lens.lean#L103) uses [Action.eval](../../Prelude/Container/Action.lean#L56) to verify the wrapped provider. [runCheck](../../Prelude/Separation/Lens.lean#L108) proves the corresponding identity for evidence when the provider satisfies the target specification. The provider is total on issues even where its contract imposes no obligation. Its type rules out an incompatible return. Establishing that a machine supplies such a provider is a separate obligation.

In [Cells](../../PreludeTests/ResourceLens.lean#L51), the caller keeps \(z\). An outer adapter keeps \(a\) and an inner adapter keeps \(b\). The provider receives \(n\) and returns it unchanged. On return, the inner decoder adds \(b\), the outer decoder multiplies by \(a\) and the caller adds \(z\). [returns](../../PreludeTests/ResourceLens.lean#L114) and [verified](../../PreludeTests/ResourceLens.lean#L121) check the result \((n+b)a+z\), the restored index and the contract derivation. [noAlias](../../PreludeTests/ResourceLens.lean#L131) excludes a second owner of the caller’s cell. The Lean closures capture the data explicitly. Their use of values is unrestricted in the host language. The algebra tracks exclusive slots.

## Why fusion needs a proof

Let \(l:P\to\widehat Q\) and \(m:Q\to\widehat T\) be local adapters. The target of \(l\) includes the frame retained by its decoder. To [fuse](../../Prelude/Separation/Lens.lean#L135) the adapters, first extend \(m\) over that frame. Then compose \(l\) with \(\mathrm{extend}(m)\). A Kleisli extension law would justify replacing two staged extensions with one fused extension for every caller.

$$
\mathrm{extend}\big(\mathrm{extend}(m)\circ l\big)
\;\simeq\;
\mathrm{extend}(m)\circ\mathrm{extend}(l).
$$

On the left the compiler extends one fused adapter across the caller. On the right it extends the two adapters separately. Here \(\simeq\) asks for agreement on outgoing issues and backward reply maps. Associativity of map composition alone gives no agreement between these sequences of resource reassociations.

[Verified.fuse](../../Prelude/Separation/Lens.lean#L156) proves that the fused adapter on the left satisfies the composite local contract before extension. [Cells.fusedReturns](../../PreludeTests/ResourceLens.lean#L116) gives the same result as the staged construction for all inputs of the three-cell client and its echo provider. The extension law for arbitrary proof-relevant algebras fails even when comparing only the caller’s final value.

**Counterexample.** In [Tagged](../../PreludeTests/ResourceLens.lean#L138) there is one resource index. Each composition witness carries two bits. Reassociation sends the inner and outer witnesses \((i,o)\) to the new outer and inner witnesses \((\mathrm{flip}(o),i)\). The function \(\mathrm{flip}\) toggles the second bit exactly when the first is set. Reverse rotation recovers both witnesses. These choices satisfy the operations required by the current PRSA interface.

All issue witnesses are \((0,0)\), so [the outgoing issues agree](../../PreludeTests/ResourceLens.lean#L190). A constant provider returns \((1,0)\) as the split. The original caller projects the second bit.

| Construction | Caller’s return witness | Observation |
| --- | --- | --- |
| Two extensions | \((1,0)\) after two flips | false |
| Fused extension | \((1,1)\) after one flip | true |

The [staged](../../PreludeTests/ResourceLens.lean#L187) and [fused](../../PreludeTests/ResourceLens.lean#L188) lifts verify a contract on the unit payload. [distinguishes](../../PreludeTests/ResourceLens.lean#L197) and [noAgreement](../../PreludeTests/ResourceLens.lean#L202) refute equality of the two results and agreement of the corresponding polynomial maps. This tests the strength of the abstract laws. It supplies no counterexample for Rouvoet’s concrete label algebra.

**Sufficient check at a call site.** [runAgreement](../../Prelude/Separation/Lens.lean#L63) asks for identity of the translated issue and pointwise identity of the backward direction maps after transporting along that identity. This suffices for equality of the complete result under every total returning provider. A compiler could also prove a weaker [contextual equivalence](../../ARCHITECTURE.md#contextual-equivalence) when an observation policy hides some witness differences.

## What would settle the compiler question?

For a chain of \(n\) staged translations, issuing and then decoding a single call requires one forward and one backward action per layer. Each local extension uses PRSA reassociation on issue and return, with possible recomputation of the retained split. Its cost depends on the algebra. The Lean representation uses functions, so fusion alone promises no speedup. A compiler needs a finite representation of captured data and a cost comparison before selecting the fused adapter.

For [occurrence splits](../../Sonatina/Binding.lean#L131), reassociation preserves each injection. Does that suffice to show that a continuation observes the same reply after fusion? The counterexample above shows why an answer must identify what the continuation can inspect.

The [reindexing study](reindexing.md) compares these same stages under an invertible change of presentation and tests two lifts of the comparison. The present results concern one call, a fixed resource carrier and strict equality of the resumption index across translation. [Sequencing returning calls](resource-polynomials.md#sequencing-returning-calls) preserves verification at successive indices. Substitution of an entire verified computation for a single call, calls that never return, translations between resource carriers and agreement with nested \(\mathrm{Int}(\mathrm{Poly}_\star)\) wiring need additional semantics.
