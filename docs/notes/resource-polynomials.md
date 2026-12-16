# Where is the polynomial in Rouvoet’s command rule?

**Returning calls.** Sonatina uses the same dependent polynomial action twice. Applied to the expanded resource interface, it gives the type of a command paired with a continuation. Applied to a specification of that interface, it gives the type of evidence for that particular continuation. Both applications retain the splits used to issue the command and resume the caller.

[Sequencing](#sequencing-returning-calls) repeats this rule at the resource index supplied by each reply. In the [sequent language](../architecture/sequents.md#judgments-and-rules), a split divides syntactic inputs. The [owned-cell lowering](../architecture/verification.md#lowering-an-owned-update) relates a call carrying a resource split to a sequent that performs heap requests. The split belongs to the call’s verification evidence.

## Start with the predicates

For an interface \(I=(A,D)\), a dependent polynomial ([`DepPoly`](../../Prelude/Container/Section.lean)) \(S\) gives a family \(S_0(a)\) at each input and a family \(S_1(a,h,d)\) at each witness \(h:S_0(a)\) and reply \(d:D(a)\). Let \(K(d)\) be the goal after that reply. The dependent action ([`DepPoly.act`](../../Prelude/Container/Section.lean)) is

$$
\mathrm{act}(S,a,K)
= \sum_{h:S_0(a)}\prod_{d:D(a)}\big(S_1(a,h,d)\to K(d)\big).
$$

C. B. Aberlé defines the two families in [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.1, Definition 5.1. Her [`⊙Dep` on p. 25](https://arxiv.org/pdf/2604.01303v1#page=25) takes \(K(d)=F(k(d))\) for a continuation \(k\) and a requirement \(F\) on its result.

For a resource carrier \(R\), Sonatina takes the base interface ([`PRSA.indices`](../../Prelude/Separation/Polynomial.lean)) \(I_R=(R,\lambda r.\,R)\). A resource interface ([`PRSA.Poly`](../../Prelude/Separation/Polynomial.lean)) \(P=(C,B)\) is a dependent polynomial over \(I_R\). Its two fields describe data. \(C=P.\mathrm{Pre}\) is a command predicate on \(R\). Given a command \(c:C(a)\) sending \(a\), \(B(c)=P.\mathrm{Post}(a,c)\) is a response predicate on \(R\). A response \(y:B(c)(b)\) supplies \(b\). Behavioral requirements enter [separately](#specify-the-same-interaction).

To form a call, give \(R\) a proof-relevant separation algebra. For a result predicate \(X\), the step ([`Poly.Step`](../../Prelude/Separation/Polynomial.lean)) has type

$$
\mathrm{Step}_P(X)=\sum^{*}_{c:C}\big(B(c)\mathbin{-\!*}X\big).
$$

A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §4.8, pp. 95–96, Figure 4.8, uses this rule with a recursive command tree in the place of \(X\). The dependent separating conjunction puts the command on one part of the resource. The continuation keeps the other part and must accept every compatible response.

## Expand the two connectives

Expand conjunction ([`PRSA.Conj`](../../Prelude/Separation.lean)) and implication ([`PRSA.Wand`](../../Prelude/Separation.lean)) at an initial index \(t\). Sending \(a\) leaves \(f\) with the caller. A reply supplies \(b\), which combines with \(f\) to resume at \(u\). Sonatina records both compositions in the expanded interface ([`Poly.expanded`](../../Prelude/Separation/Polynomial.lean)) \(\widehat P\) over \(I_R\).

$$
\begin{aligned}
\widehat P_0(t) &= \sum_{a,f:R}\sum_{c:C(a)}\mathrm{Sep}(a,f,t),\\
\widehat P_1(t,(a,f,c,e),u) &= \sum_{b:R}\sum_{j:\mathrm{Sep}(f,b,u)} B(c)(b),\\
\mathrm{Step}_P(X)(t)
&\cong \mathrm{act}(\widehat P,t,X)
= \sum_{s:\widehat P_0(t)}\prod_{u:R}\big(\widehat P_1(t,s,u)\to X(u)\big).
\end{aligned}
$$

An issue ([`Poly.Issue`](../../Prelude/Separation/Polynomial.lean)) \(s\) remembers the command and its split \(e\). A reply ([`Poly.Reply`](../../Prelude/Separation/Polynomial.lean)) remembers the response \(y\) and its split \(j\). To obtain the polynomial layer ([`Poly.Layer`](../../Prelude/Separation/Polynomial.lean)), take the continuation \(k\) to the function sending \(u,(b,j,y)\) to \(k(j,y)\). The inverse packs \(j,y\) with their indices. The index \(u\) can differ from \(t\). Keeping it determines the type of the result.

## Specify the same interaction

At a fixed input \(t\), [`DepPoly.atIndex`](../../Prelude/Container/Section.lean) turns \(\widehat P\) into an ordinary container ([`Poly.signature`](../../Prelude/Separation/Polynomial.lean)). Its shapes are issues \(s\) and its directions are pairs \(d=(u,r)\) in \(D_t(s)=\sum_{u:R}\widehat P_1(t,s,u)\). A specification ([`Poly.Spec`](../../Prelude/Separation/Polynomial.lean)) gives a dependent polynomial \(S_t\) over this container for every \(t\). This time the two families are a precondition on the issue and a postcondition on the reply, dependent on the chosen admission.

Fix the issue and write \(k(d)\) for its continuation applied to the indexed reply. For a requirement \(Q(u,x)\) on the result, [`Poly.Check`](../../Prelude/Separation/Polynomial.lean) is the second application of the action.

$$
\mathrm{act}\big(S_t,s,\lambda d.\,Q(d_1,k(d))\big)
= \sum_{h:\mathrm{Pre}(s)}
\prod_{d:D_t(s)}
\big(\mathrm{Post}(s,h,d)\to Q(d_1,k(d))\big).
$$

The admission \(h\) is chosen before the reply. With \(h\) fixed, [`Poly.Verify`](../../Prelude/Separation/Polynomial.lean) expresses the product as a dependent separating implication ([`DWand.At`](../../Prelude/Separation.lean)) at \(f\). The postcondition and the continuation use the same split \(j\) and response \(y\). Referring to the issue grants no second ownership of the resources sent.

## Sequencing returning calls

A caller owns two exclusive cells. It lends one to an increment operation, lends the returned cell to a second increment, then adds the value of the cell it kept. What entitles the second call to use that resource? It needs the **first reply’s split** to issue the next request and the **first postcondition** to justify its admission.

### Where the resource index goes

A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §4.8, pp. 95–96, puts the recursive occurrence of the command tree under the response wand. For a fixed interface \(P\) and result predicate \(X\), Sonatina’s rules ([`Poly.Free`](../../Prelude/Separation/Free.lean)) are

```text
pure   : X t → P.Free X t
step   : P.Step (P.Free X) t → P.Free X t
```

The step rule ([`Free.step`](../../Prelude/Separation/Free.lean)) passes the command, split and continuation to the constructor `impure`. At a leaf the result must inhabit \(X(t)\). At an issue the continuation must supply a subtree at each resource \(u\) reached by a compatible reply. Thus each reply determines where the next computation starts.

[`Free.toFree`](../../Prelude/Separation/Free.lean) interprets this family in the existing ordinary free monad ([`Container.Free`](../../Prelude/Container/Free.lean)). Its interface is the sum ([`Container.sigma`](../../Prelude/Container/Core.lean)) of the signatures over all input indices. Its result is \(\sum_{u:R}X(u)\). The ordinary type has no starting index. A caller starting with a cell containing zero could supply an immediate return claiming a cell containing one. [`Reuse.noJump`](../../PreludeTests/ResourceLens.lean) excludes that term from the image of the interpretation.

C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=26), arXiv:2604.01303v1, 2026, §5.2 and Appendix D, p. 26, gives `FreeDep` and its dependent bind. Sonatina uses that evidence type directly ([`Free.Verified`](../../Prelude/Separation/Free.lean)) on the interpretation, with the sum of the specifications ([`DepPoly.sigma`](../../Prelude/Container/Section.lean)). For \(D(u,x)\) the required result evidence, the two rules read

```text
D t x                                     → Verified S D (pure x)
Verify S (fun _ m => Verified S D m) s    → Verified S D (step s)
```

At a call ([`Free.call`](../../Prelude/Separation/Free.lean)), the reply includes the actual resumption split. A total returning provider ([`Free.run`](../../Prelude/Separation/Free.lean)) supplies the reply. Its specification evidence supplies the postcondition at the chosen admission. A proof quantified over compatible replies cannot by itself produce a reply.

### What the continuation can retain

Rouvoet distinguishes pointwise bind from internal bind for indexed state in §4.5, pp. 84–85. The same distinction matters for these trees.

**Pointwise bind.** Given \(m:\mathrm{Free}_P(X)(t)\), the continuation ([`Free.bind`](../../Prelude/Separation/Free.lean)) starts at the returned index \(u\) with \(x:X(u)\). Its verification ([`Verified.bind`](../../Prelude/Separation/Free.lean)) also receives \(D(u,x)\). This works for any specification \(S\) on the expanded interface. Lean checks agreement with ordinary bind ([`Free.toFreeBind`](../../Prelude/Separation/Free.lean)) and the unit and associativity laws ([`Free.pureBind`](../../Prelude/Separation/Free.lean)) across all replies. [`Verified.runBind`](../../Prelude/Separation/Free.lean) identifies the exact witness computed by the continuation, transported along the equality of final indices and values ([`Free.runBind`](../../Prelude/Separation/Free.lean)).

**Internal bind.** The continuation owns a separate resource \(f\) while \(m\) runs. Given \(\sigma:\mathrm{Sep}(f,a,t)\), the operation ([`Free.under`](../../Prelude/Separation/Free.lean)) and proof ([`Verified.under`](../../Prelude/Separation/Free.lean)) have the following types. Here \(S\) is a local contract extended to every frame ([`Contract.framed`](../../Prelude/Separation/Polynomial.lean)).

```text
m  : P.Free X a
k  : (X −∗ P.Free Y) f
under m σ k : P.Free Y t

h  : Verified S D m
ok : DWand.At f X (fun j x => D _ x → Verified S E (k j x))
Verified.under h σ ok : Verified S E (under m σ k)
```

At a leaf, the wand receives the incoming split unchanged. At a call, [`Step.under`](../../Prelude/Separation/Polynomial.lean) joins the caller’s resource to the retained part of the issue. On return, [reassociation](resource-lenses.md#extend-across-the-caller) turns the reply’s split and the retained split into two witnesses. One resumes the subtree and the other keeps the caller’s resource alongside it. [`underOne`](../../Sonatina/Checks/Universes.lean) checks that both the term and its evidence reduce to the one-step operations for a single interaction.

**Why locality matters.** In the [tagged algebra](resource-lenses.md#why-fusion-needs-a-proof), a contract ([`Tagged.restricted`](../../PreludeTests/ResourceLens.lean)) admits an issue only when its split’s second bit is false. Adding a frame changes the issue witness from \((0,0)\) to \((1,1)\). [`Tagged.blocked`](../../PreludeTests/ResourceLens.lean) verifies both premises separately and refutes verification of the composite. A more general rule needs evidence that admissions and postconditions survive the change of split.

### What the two increments establish

[`Reuse.twice`](../../PreludeTests/ResourceLens.lean) binds the first reply to the second request. [`Reuse.valid`](../../PreludeTests/ResourceLens.lean) passes the first proof to the second admission. The two requests agree by reduction ([`Reuse.byBind`](../../PreludeTests/ResourceLens.lean)) with the result of verified bind. [`Reuse.program`](../../PreludeTests/ResourceLens.lean) keeps a cell containing \(z\) in the outer continuation. Starting from \((z,n)\), the verified execution ([`Reuse.restored`](../../PreludeTests/ResourceLens.lean)) ends at \((z,n+2)\) and returns \(n+2+z\). Exclusive ownership ([`Reuse.noDuplicate`](../../PreludeTests/ResourceLens.lean)) rules out giving the same slot to both sides.

The proof carries an extra natural number, initially zero. The provider’s proof ([`Reuse.providerOk`](../../PreludeTests/ResourceLens.lean)) updates it using an arbitrary function `record`. The final witness ([`Reuse.receipts`](../../PreludeTests/ResourceLens.lean)) contains exactly `record (record 0 n) (n + 1)`. Recomputing the right value while discarding the first witness would fail this test.

These are well-founded trees. Each execution with a total provider follows a finite path, potentially of input-dependent length. The interpreter follows the selected branch and carries the splits as data. Sequencing preserves verification for the given order. [Verified implementation substitution](resource-lenses.md#substituting-a-verified-implementation) uses this rule to implement an abstract operation by the two increments. Exchanging calls, fusing frames, handling a nonreturning exit and proving correctness of a loop each require further laws.

## What would be needed at a sequent cut?

For `let y = H(x) in y + z`, the caller can keep the value of `z` and its associated permissions in the continuation. The callee can then have an interface mentioning only `x` and its result. The continuation needs a representation of its captured value as well as an account of what it owns. A resource index alone cannot recover the value.

Suppose the caller holds an exclusive cell and a provider attempts to return ownership of the same cell. No resumption split exists. The universal condition on the continuation has no case to check for that reply. [Linking a returning provider](resource-lenses.md#linking-a-returning-provider) requires an actual reply with a split. Outcomes that never resume remain open.

## Lean derivation

[`Poly.expose`](../../Prelude/Separation/Polynomial.lean) identifies a step with the first action. [`Poly.natural`](../../Prelude/Separation/Polynomial.lean) shows that mapping any family \(X(u)\to Y(u)\) commutes with the translation. [`Poly.verifyIso`](../../Prelude/Separation/Polynomial.lean) identifies the pair of an admission and a dependent wand with the second action. Both maps of each [`Iso`](../../Prelude/Iso.lean) compute in `Type`. Their round-trip laws use Lean’s native `Eq` in `Prop`. [`adaptCaller`](../../Sonatina/Checks/Universes.lean) exercises verification at independent universe levels.

The calculation uses discrete resource indices. Transport along the algebra’s resource equivalence and [coherence under reassociation](resource-lenses.md#why-fusion-needs-a-proof) require further laws.
