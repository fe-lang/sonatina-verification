# When does a change of presentation preserve a verified lens?

**Supporting calculation.** This note isolates the positive part of a diagram for one returning interaction. The [interpretation of a sequent](../../ARCHITECTURE.md#open-diagrams-and-their-interpretation) must also account for binders and the two polarities.

A compiler may change a continuation’s calling convention together with the code that calls it. The test is whether translating the caller and transporting the provider give the same interaction. If the compiler also reuses verification evidence, the two derivations must transport that evidence along the same routes. This note treats a [single returning interaction](resource-lenses.md) at fixed initial and resumption indices.

## Which cell of Int?

Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=27), arXiv:2509.05462v2, 2026, Theorem 4.1, equation (30), characterize cells by commutation. If \(f:A_0\to A_1\) and \(g:B_0\to B_1\) are loose maps with tight sides \(s:A_0\to B_0\) and \(t:A_1\to B_1\), the equation in \(\mathrm{Poly}_\star\) is

$$
(t^+ + s^-)\circ f = g\circ(t^- + s^+).
$$

The reversal of the negative components matters. The double category is thin and locally discrete. At fixed identity legs a cell forces equality of the loose maps.

**The positive case.** At each initial resource \(r\), put the ordinary signature ([`Poly.signature`](../../Prelude/Separation/Polynomial.lean)) \(P_r\) of issues and replies at \((0,P_r)\). A loose map \((0,P_r)\to(0,Q_r)\) then has underlying type \(0+P_r\rightharpoonup Q_r+0\). Use the total map [`DepPoly.Map.hom`](../../Prelude/Container/Section.lean), with the canonical unit identifications. A tight side has the identity on \(0\) and a total map on the positive component. The backward reply map belongs to the polynomial lens itself. It is distinct from a negative port of an Int object.

```text
             F
     P ─────────────► Q
     │                │
   a │       ω        │ b
     ▼                ▼
     P′ ────────────► Q′
             G
```

The cell now asks for \(b\circ F=G\circ a\) at each \(r\). The Lean square ([`Lens.Square`](../../Prelude/Separation/Reindex.lean)) uses pointwise polynomial agreement. All four maps are indexed lenses, so each preserves the resumption index by construction. For a change of presentation require two-sided inverses ([`Lens.Rename`](../../Prelude/Separation/Reindex.lean)) for \(a,b\). A directed comparison can use the same square with weaker hypotheses.

Write \(L=b\circ F\) and \(M=G\circ a\). At every source issue \(x\), the comparison records

$$
\begin{aligned}
e_x &: L_0(x)=M_0(x),\\
p_{x,d} &: L_1(x,d)=M_1(x,(e_x)_*d).
\end{aligned}
$$

Here \(d\) is any reply to \(L_0(x)\), including its resumption split. The subscript \(*\) denotes transport of a dependent type along an identity. Equality of outgoing requests alone leaves the return route unconstrained.

[`Square.run`](../../Prelude/Separation/Reindex.lean) gives the operational test. For a caller \(z\) at \(P\) and a total provider \(p'\) at \(Q'\),

$$
\mathrm{run}(F_*z,b^*p')=\mathrm{run}(G_*(a_*z),p').
$$

The action on callers is covariant. Providers pull back. Comparing both programs with one unchanged provider would require an additional invariance argument.

## What is a verification over this square?

Use the dependent specifications of C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.1, Definition 5.1. Each corner carries a specification and each edge a lift ([`Lens.Lift`](../../Prelude/Separation/Lens.lean)). For a reversible change of presentation the verification must also round-trip over the specified inverse laws ([`Rename.Verified`](../../Prelude/Separation/Reindex.lean)).

The proposed displayed square ([`Square.Verified`](../../Prelude/Separation/Pasting.lean)) has type

$$
\mathrm{Above}\left(\omega,\ \widehat b\circ\widehat F,\ \widehat G\circ\widehat a\right).
$$

Fix an input index, issue \(x\) and admission \(h\) at the upper left. [`Lift.Above`](../../Prelude/Separation/Reindex.lean) compares the actions ([`Action`](../../Prelude/Container/Action.lean)) of the two composite lifts at this input. Let \(A\) and \(D\) denote the specifications at the upper left and lower right. For the two paths write \(h_L,h_M\) for the admissions at \(D\) and \(k_L,k_M\) for the functions mapping evidence about a provider reply back to the caller. Two equations are required.

1. Transport \(h_L\) along the issue identity. Supply \(\eta:(e_x)_*h_L=h_M\).
2. For every reply \(d\) and evidence \(v:D_1(L_0(x),h_L,d)\), require

$$
(p_{x,d})_*\big(k_L(d,v)\big)
=
k_M\big((e_x)_*d,\ (e_x,\eta)_*v\big).
$$

The transport on the left uses the family \(A_1(x,h,-)\). The one on the right moves the issue, the admission and the reply together. [`Action.move`](../../Prelude/Container/Action.lean) eliminates the issue identity and transports each decoded postcondition along the chosen reply identity. [`Action.Same`](../../Prelude/Container/Action.lean) then compares admissions and decoders at that common issue.

The base cell in the paper expresses a property. In Lean, [`Lens.Agrees`](../../Prelude/Separation/Reindex.lean) and [`Lens.Square`](../../Prelude/Separation/Reindex.lean) are propositions. Their equalities guide the transports and erase at runtime. The verification evidence carried by the lifts remains data in `Type`.

## Construction and reuse

- **Construct the reindexed lens and its lift.** Set \(G=b\circ F\circ a^{-1}\) and compose the corresponding three lifts. [`Rename.Verified.square`](../../Prelude/Separation/Pasting.lean) supplies the displayed square using the very inverse law that gives the base square.
- **Reuse a proof for an independently constructed \(G\).** The conjugation comparison ([`Square.conjugate`](../../Prelude/Separation/Reindex.lean)) relates the conjugate to \(G\). [`Rename.Verified.reindex`](../../Prelude/Separation/Reindex.lean) transports the composite lift along this comparison. [`Rename.Verified.above`](../../Prelude/Separation/Reindex.lean) checks agreement over that derived comparison. For an existing independent lift of \(G\), agreement over the original square is a separate input.
- **Compose changes.** Transport respects identity ([`Action.moveRefl`](../../Prelude/Container/Action.lean)) and successive comparisons ([`Action.moveTrans`](../../Prelude/Container/Action.lean)) pointwise. Verified squares compose horizontally ([`Square.Verified.horizontal`](../../Prelude/Separation/Pasting.lean)) and vertically ([`Square.Verified.vertical`](../../Prelude/Separation/Pasting.lean)) over the corresponding pasted base comparisons. Renamings compose ([`Rename.trans`](../../Prelude/Separation/Pasting.lean)) with both inverse laws. These results construct witnesses for the chosen paths. Full higher coherence between all possible pasting proofs remains open.
- **Execute the comparison.** Given a verified caller and a total provider satisfying the final contract, [`Above.run`](../../Prelude/Separation/Reindex.lean) gives identity in \(\sum_{u:R}\sum_{y:X(u)} H(u,y)\), simultaneously comparing the resumption index, result and proof of its required property. [`verifyIso`](../../Prelude/Separation/Polynomial.lean) converts the caller’s dependent separating implication to the form used here.

## A square that discriminates between two lifts

The [fusion counterexample](resource-lenses.md#why-fusion-needs-a-proof) uses a two-bit split witness. Reassociation toggles the second bit when the first bit is set. The staged and fused implementations act by two toggles and one toggle respectively. At the unchanged boundary their results disagree.

Take \(a\) to be identity. Let \(b\) apply the same conditional toggle on issue and on response. [`Tagged.change`](../../PreludeTests/ResourceLens.lean) and [`Tagged.twice`](../../PreludeTests/ResourceLens.lean) check that it is invertible. [`Tagged.comparison`](../../PreludeTests/ResourceLens.lean) checks the square for all issues and replies, including cases where the outgoing split changes. [`Tagged.withChangedProvider`](../../PreludeTests/ResourceLens.lean) compares the two executions at corresponding providers.

The marked specification ([`Tagged.marked`](../../PreludeTests/ResourceLens.lean)) lets an admission require the first return bit to be set. Its postcondition includes a separate Boolean witness. The chosen evidence translation negates that witness on each change of presentation. This is an explicit choice additional to the map on splits. The inverse laws ([`Tagged.roundTrip`](../../PreludeTests/ResourceLens.lean)) check both levels.

| Execution in the test | Caller result | Returned evidence bit |
| --- | --- | --- |
| Staged with the transported provider and evidence | true | true |
| Fused with the original provider and transported derivation | true | true |
| Fused with a derivation that omits evidence translation | true | false |

[`Tagged.verifiedRun`](../../PreludeTests/ResourceLens.lean) checks the complete dependent result. [`Tagged.missingChange`](../../PreludeTests/ResourceLens.lean) derives a contradiction from a displayed square with the third derivation. Its failure concerns proof reuse. A program observer that only reads the result cannot see this difference.

## Scope and next test

The checked comparison uses a fixed algebra and preserves \(r,u\) at the boundary. It permits different internal resources and binding witnesses. The universe client ([`changeBoundary`](../../Sonatina/Checks/Universes.lean)) varies all four interfaces and their specification levels independently. No general preservation of PRSA operations follows from an invertible map of polynomial presentations.

For a change of resource coordinates \(\rho:R\cong R'\), a candidate extension first pulls a signature back to \(R\). Use issues \(I_{P'}(\rho r)\) and reply fibres \(J_{P'}(s,\rho u)\). Transport the result family and contracts along the same isomorphism. To derive this from resource composition itself requires compatible isomorphisms of split witnesses

$$
\mathrm{Sep}_R(a,f,t)\cong
\mathrm{Sep}_{R'}(\rho a,\rho f,\rho t).
$$

Check unit, symmetry and reassociation against these isomorphisms, including their action on verification. The positive cell calculation alone supplies none of those laws. Extending the construction to mixed polarity, traced feedback and nonreturning execution also remains open.
