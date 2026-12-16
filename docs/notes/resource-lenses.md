# How does a polynomial lens retain resources across a call?

A local adapter sees the command it implements. An indexed lens can also inspect the caller’s split. The difference is in the source of a single dependent polynomial map. [Verified implementation substitution](#substituting-a-verified-implementation) lets either one issue a sequence of requests. A [continuation determines which implementations suffice](#what-does-a-caller-require-of-a-lowering).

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

For a value \(z:F(f)\), the continuation \((j,x)\mapsto\langle z,j,x\rangle\) gives strength with \(Y=F\ast X\). [retain](../../PreludeTests/ResourceLens.lean#L517) carries both \(z\) and its evidence through the call. [Local.extend](../../Prelude/Separation/Lens.lean#L129) uses \((j,x)\mapsto\langle j,x\rangle\) to make a reply to the original issue. This packages the decoded response with the split that lets the caller resume.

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

## Substituting a verified implementation

The caller keeps the first cell and asks an operation to advance the second cell by two. It then adds the first cell’s value to the reply. Both implementations below give the caller the same sum.

| Starting cells | Implementation | Caller’s sum | Final cells | Contract |
| --- | --- | --- | --- | --- |
| \((7,4)\) | [Increment twice](../../PreludeTests/ResourceLens.lean#L431) | 13 | \((7,6)\) | Satisfied |
| \((7,4)\) | [Compute the reply without writing](../../PreludeTests/ResourceLens.lean#L472) | 13 | \((7,4)\) | Violated |

The [abstract interface](../../PreludeTests/ResourceLens.lean#L423) allows a numeric reply at any returned index. Its [contract](../../PreludeTests/ResourceLens.lean#L427) requires the updated cell as well as that number. Both implementations are well typed. For the second, [`skipObserved`](../../PreludeTests/ResourceLens.lean#L474) proves that the sum is correct for all inputs and [`skipRejected`](../../PreludeTests/ResourceLens.lean#L477) proves that the operation cannot meet the contract.

### Derive the implementation type

C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.2, Definition 5.2 and Theorem 5.3, implements a source request by a free computation over the target interface. Sonatina uses the [resource-indexed computation](resource-polynomials.md#sequencing-returning-calls) in that position. For source \(P\) and target \(Q\) over one separation algebra, [`Impl`](../../Prelude/Separation/Free.lean#L204) has type

$$
\mathrm{Impl}(P,Q)=
\prod_{a:R}\prod_{c:P.\mathrm{Cmd}(a)}
\mathrm{Free}_Q(P.\mathrm{Resp}(c))(a).
$$

Start at the resource sent with \(c\). If the computation finishes at \(b\), it owes a source response of type \(P.\mathrm{Resp}(c)(b)\). [`Impl.Verified`](../../Prelude/Separation/Free.lean#L214) uses the existing [`Container.ImplDep`](../../Prelude/Container/Verified.lean#L251). Each source admission fixes the required source postcondition on that response. The implementation must establish it assuming the contracts of its target calls.

At a call site the source is \(\widehat P\), the [expanded interface](resource-polynomials.md#expand-the-two-connectives). The implementation sees the whole issue and must return a reply containing a split that recombines the response with the caller’s frame. [`Impl.extend`](../../Prelude/Separation/Free.lean#L219) builds this implementation from a local one by carrying the caller’s frame through the target calls. [The proof](../../Prelude/Separation/Free.lean#L222) uses local contracts on both sides. The [frame rule](../../Prelude/Separation/Free.lean#L150) receives the sent resource first at issue and the frame first at resumption. It exchanges the sides only when needed. The algebra need not recover a witness after two exchanges.

An arbitrary expanded implementation can [use the retained cell and restore it](prototype-audit.md#who-can-touch-the-frame). A final split alone cannot authorize concurrent use of that cell by its owner. The audit checks [how to retain a resource at each request](prototype-audit.md#at-each-request) and [what a primitive must establish about its accesses](prototype-audit.md#inside-a-primitive).

A [one-call map](../../Prelude/Separation/Free.lean#L288) gives the special case of a computation issuing one request and decoding its reply. [Extending one adapter](../../Sonatina/Checks/Universes.lean#L201) and [composing two lenses](../../Sonatina/Checks/Universes.lean#L228) give definitionally equal terms and verification evidence whether the embedding happens before or after the operation.

### What happens to the caller’s proof?

Fix `f : Impl P.expanded Q`. Let \(S,T\) specify the two expanded interfaces. The result predicate \(D\) can depend on both the final resource index and the returned value.

```text
m : P.Free X t
f.Verified S T → Free.Verified S D m → Free.Verified T D (m.subst f)
```

[Substitution](../../Prelude/Separation/Free.lean#L239) runs the implementation at each issue, then resumes the original continuation with the returned split and value. [Verified substitution](../../Prelude/Separation/Free.lean#L256) uses the caller’s admission to select the implementation proof. The implementation establishes the postcondition that the continuation expects for that exact reply. This is the indexed form of [`FreeDep⇒` and `◦Dep`](https://arxiv.org/pdf/2604.01303v1#page=27) in Aberlé’s Appendix D. It uses pointwise bind because the implementation already accounts for the caller’s frame.

- [`toFreeSubst`](../../Prelude/Separation/Free.lean#L246) establishes structural agreement with ordinary substitution on all branches. [Two successive passes](../../Prelude/Separation/Free.lean#L316) agree with substituting the [composite](../../Prelude/Separation/Free.lean#L298).
- [`runSubst`](../../Prelude/Separation/Free.lean#L262) compares the lowered computation running against a total target provider with the original running against the source provider induced by that implementation. They return the same index and value. When the target provider satisfies \(T\), [`Verified.runSubst`](../../Prelude/Separation/Free.lean#L269) identifies the computed witnesses after transport along that equality. [`runComposite`](../../Sonatina/Checks/Universes.lean#L211) applies this law to two verified implementations.

In the example the [caller proof](../../PreludeTests/ResourceLens.lean#L445) mentions only the abstract contract. [The lowered proof](../../PreludeTests/ResourceLens.lean#L453) uses it unchanged. The [receipt](../../PreludeTests/ResourceLens.lean#L467) records both increments for any supplied evidence update function.

**Scope.** The proof covers one source interface and one target interface over the same resource algebra, with well-founded returning computations. Aberlé’s `compDep` also treats families of independently implemented interfaces. The resource-indexed version of that result remains open. Whether two different providers are interchangeable depends on the observations constrained by the contract. For example, exposing the intermediate increment would require specifying that publication.

## What does a caller require of a lowering?

Suppose the compiler can see the whole use of the second cell in the [two-increment example](#substituting-a-verified-implementation). Can it omit the writes? The operation’s public contract requires the second cell to increase by two. If the caller keeps that cell private, its own contract may require only the sum and the frame.

| Required observation | Two increments | Reply without writing |
| --- | --- | --- |
| Sum and unchanged caller frame | [Verified](../../PreludeTests/ResourceLens.lean#L486) | [Verified](../../PreludeTests/ResourceLens.lean#L497) |
| Also return the updated cell | [Verified](../../PreludeTests/ResourceLens.lean#L453) | [Impossible](../../PreludeTests/ResourceLens.lean#L503) |

These checks quantify over both starting values. The [private observation](../../PreludeTests/ResourceLens.lean#L482) fixes the first and third slots and the numeric result. It omits the second slot. The compiler would need to justify that observation at the enclosing boundary before using the rewrite. A later load, a published write or a visible failure could invalidate it.

### One occurrence with a fixed continuation

Let \(a\) be the proposed computation at a call site, \(k\) the continuation, \(T\) the specification of target calls and \(D\) the result predicate. Derive the obligation **before choosing** \(a\). For each return index \(u\) and reply \(d\), [require verification](../../Prelude/Separation/Free.lean#L336) of everything that remains to run.

$$
K(u,d) = \mathrm{Verified}(T,D,k(u,d)).
$$

For an expanded issue, \(d\) includes the split that reunites the returned resource with the retained frame. The continuation applies its [separating implication](resource-polynomials.md#expand-the-two-connectives) to that split and the response. At the selected input and admission, [Lean checks by reduction](../../Sonatina/Checks/Universes.lean#L240) that the [pure cut’s demand](../architecture/verification.md#what-must-a-replacement-producer-prove) gives this same postcondition when the consumer returns a computation.

$$
\mathrm{Verified}(T,D,a.\mathrm{bind}(k))
\quad\longleftrightarrow\quad
\mathrm{Verified}(T,K,a).
$$

[Extraction](../../Prelude/Separation/Free.lean#L340) uses [ordinary `FreeDep.toDemand`](../../Prelude/Container/Verified.lean#L435) to follow the calls of \(a\), keeping each admission. At a return it leaves the proof of the continuation intact. [Reassembly](../../Prelude/Separation/Free.lean#L345) uses dependent bind, passing that proof on unchanged. [Running the reassembled proof](../../Prelude/Separation/Free.lean#L427) recovers the same result witness for every total provider satisfying \(T\). Each double arrow in this section gives maps of verification evidence in both directions. Exactness is relative to the verification rules for well-founded calls. These rules can require evidence on [paths that no fixed section can take](prototype-audit.md#the-same-issue-twice). The extraction proof uses the constructors of [Aberlé’s `FreeDep`](https://arxiv.org/pdf/2604.01303v1#page=26), Appendix D, p. 26, in the indexed interpretation above.

### One implementation used throughout a caller

A [caller](../../PreludeTests/ResourceLens.lean#L562) asks two different commands for bits and requires the answers to agree. An implementation returning false twice works. So does one returning true twice. Any fixed issue contract admitting both implementations [also admits their mixture](../../PreludeTests/ResourceLens.lean#L592), by selecting the corresponding proof separately at each command. Choosing false for the first command and true for the second violates the caller’s requirement. [`noExact`](../../PreludeTests/ResourceLens.lean#L597) therefore rules out a single fixed per-issue contract that is both necessary and sufficient, even for pure replies with trivial resources.

For an implementation \(f\), [`f.spec T`](../../Prelude/Separation/Free.lean#L373) specializes the [ordinary implementation specification](../../Prelude/Container/Verified.lean#L398) at each input index. To admit a source issue, choose a valid precondition witness at each target call that can arise. Evidence for a source reply is then a path through those calls ending in that reply. Each step carries its target postcondition witness. The caller still determines what the replies must accomplish together.

$$
\mathrm{Verified}(T,D,m.\mathrm{subst}(f))
\quad\longleftrightarrow\quad
\mathrm{Verified}(f.\mathrm{spec}(T),D,m).
$$

The [indexed operation](../../Prelude/Separation/Free.lean#L388) uses [`FreeDep.toSpec`](../../Prelude/Container/Verified.lean#L451) to extract the demand at each source issue. [Keep its admissions](../../Prelude/Container/Verified.lean#L220) and [recover the next proof](../../Prelude/Container/Verified.lean#L224) from each possible path. Conversely, [substitute](../../Prelude/Separation/Free.lean#L256) the implementation using its [own verification](../../Prelude/Separation/Free.lean#L377). [The round trip](../../Prelude/Separation/Free.lean#L412) preserves the computed result witness under a total verified target provider. For the bit example, the single equation \(g(\mathrm{false})=g(\mathrm{true})\) on the candidate answer function \(g\) is [sufficient](../../PreludeTests/ResourceLens.lean#L577) and [necessary](../../PreludeTests/ResourceLens.lean#L586).

**Compiler consequence.** A search can derive a fixed obligation for one occurrence, or retain a joint constraint while choosing several implementations. Forming \(K\) captures the continuation. Checking it may still require verifying that continuation for each admitted reply. The shared criterion depends on the candidate and can retain whole paths. It gives a correctness test for proposed simplifications of those obligations. [One shared bit suffices for this example](prototype-audit.md#two-different-issues). Deriving compact, decidable tests automatically for a useful fragment remains open.

## What would settle the compiler question?

For a chain of \(n\) staged translations, issuing and then decoding a single call requires one forward and one backward action per layer. Each local extension uses PRSA reassociation on issue and return, with possible recomputation of the retained split. Its cost depends on the algebra. The Lean representation uses functions, so fusion alone promises no speedup. A compiler needs a finite representation of captured data and a cost comparison before selecting the fused adapter.

For [occurrence splits](../../Sonatina/Binding.lean#L131), reassociation preserves each injection. Does that suffice to show that a continuation observes the same reply after fusion? The counterexample above shows why an answer must identify what the continuation can inspect.

The [reindexing study](reindexing.md) compares single calls under an invertible change of presentation and tests two lifts of the comparison. The results here use a fixed resource carrier. Calls that never return, translations between resource carriers and agreement with nested \(\mathrm{Int}(\mathrm{Poly}_\star)\) wiring require further work.
