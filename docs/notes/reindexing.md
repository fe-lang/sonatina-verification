# When does a change of presentation preserve a verified lens?

**Supporting calculation.** This note isolates the positive part of a diagram for one returning interaction. The [interpretation of a sequent](../../ARCHITECTURE.md#open-diagrams-and-their-interpretation) must also account for binders and the two polarities.

A compiler may change a continuation’s calling convention together with the code that calls it. The test is whether translating the caller and transporting the provider give the same interaction. If the compiler also reuses verification evidence, the two derivations must transport that evidence along the same routes. This note treats a [single returning interaction](resource-lenses.md) at fixed initial and resumption indices.

## Which cell of Int?

Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=27), arXiv:2509.05462v2, 2026, Theorem 4.1, equation (30), characterize cells by commutation. If \(f:A_0\to A_1\) and \(g:B_0\to B_1\) are loose maps with tight sides \(s:A_0\to B_0\) and \(t:A_1\to B_1\), the equation in \(\mathrm{Poly}_\star\) is

$$
(t^+ + s^-)\circ f = g\circ(t^- + s^+).
$$

The reversal of the negative components matters. The double category is thin and locally discrete. At fixed identity legs a cell forces equality of the loose maps.

**The positive case.** At each initial resource \(r\), put the [ordinary signature](../../Prelude/Separation/Polynomial.lean#L64) \(P_r\) of issues and replies at \((0,P_r)\). A loose map \((0,P_r)\to(0,Q_r)\) then has underlying type \(0+P_r\rightharpoonup Q_r+0\). Use the total map [DepPoly.Map.hom](../../Prelude/Container/Section.lean#L106), with the canonical unit identifications. A tight side has the identity on \(0\) and a total map on the positive component. The backward reply map belongs to the polynomial lens itself. It is distinct from a negative port of an Int object.

```text
             F
     P ─────────────► Q
     │                │
   a │       ω        │ b
     ▼                ▼
     P′ ────────────► Q′
             G
```

The cell now asks for \(b\circ F=G\circ a\) at each \(r\). The [Lean square](../../Prelude/Separation/Reindex.lean#L59) uses pointwise polynomial agreement. All four maps are indexed lenses, so each preserves the resumption index by construction. For a change of presentation require [two-sided inverses](../../Prelude/Separation/Reindex.lean#L51) for \(a,b\). A directed comparison can use the same square with weaker hypotheses.

Write \(L=b\circ F\) and \(M=G\circ a\). At every source issue \(x\), the comparison records

$$
\begin{aligned}
e_x &: L_0(x)=M_0(x),\\
p_{x,d} &: L_1(x,d)=M_1(x,(e_x)_*d).
\end{aligned}
$$

Here \(d\) is any reply to \(L_0(x)\), including its resumption split. The subscript \(*\) denotes transport of a dependent type along an identity. Equality of outgoing requests alone leaves the return route unconstrained.

[Square.run](../../Prelude/Separation/Reindex.lean#L83) gives the operational test. For a caller \(z\) at \(P\) and a total provider \(p'\) at \(Q'\),

$$
\mathrm{run}(F_*z,b^*p')=\mathrm{run}(G_*(a_*z),p').
$$

The action on callers is covariant. Providers pull back. Comparing both programs with one unchanged provider would require an additional invariance argument.

## What is a verification over this square?

Use the dependent specifications of C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.1, Definition 5.1. Each corner carries a specification and each edge a [lift](../../Prelude/Separation/Lens.lean#L77). For a reversible change of presentation the verification must also [round-trip over the specified inverse laws](../../Prelude/Separation/Reindex.lean#L137).

The proposed [displayed square](../../Prelude/Separation/Pasting.lean#L55) has type

$$
\mathrm{Above}\left(\omega,\ \widehat b\circ\widehat F,\ \widehat G\circ\widehat a\right).
$$

Fix an input index, issue \(x\) and admission \(h\) at the upper left. [Lift.Above](../../Prelude/Separation/Reindex.lean#L100) compares the [actions](../../Prelude/Container/Action.lean#L24) of the two composite lifts at this input. Let \(A\) and \(D\) denote the specifications at the upper left and lower right. For the two paths write \(h_L,h_M\) for the admissions at \(D\) and \(k_L,k_M\) for the functions mapping evidence about a provider reply back to the caller. Two equations are required.

1. Transport \(h_L\) along the issue identity. Supply \(\eta:(e_x)_*h_L=h_M\).
2. For every reply \(d\) and evidence \(v:D_1(L_0(x),h_L,d)\), require

$$
(p_{x,d})_*\big(k_L(d,v)\big)
=
k_M\big((e_x)_*d,\ (e_x,\eta)_*v\big).
$$

The transport on the left uses the family \(A_1(x,h,-)\). The one on the right moves the issue, the admission and the reply together. [Action.move](../../Prelude/Container/Action.lean#L41) eliminates the issue identity and transports each decoded postcondition along the chosen reply identity. [Action.Same](../../Prelude/Container/Action.lean#L49) then compares admissions and decoders at that common issue.

The base cell in the paper expresses a property. Lean retains comparison witnesses in `Type` because their paths determine the transports. No proof irrelevance or uniqueness of paths is assumed. The verification evidence is additional structure supplied by Sonatina.

## Construction and reuse

- **Construct the reindexed lens and its lift.** Set \(G=b\circ F\circ a^{-1}\) and compose the corresponding three lifts. [Verified.square](../../Prelude/Separation/Pasting.lean#L96) supplies the displayed square using the very inverse law that gives the base square.
- **Reuse a proof for an independently constructed \(G\).** The [conjugation comparison](../../Prelude/Separation/Reindex.lean#L78) relates the conjugate to \(G\). [Verified.reindex](../../Prelude/Separation/Reindex.lean#L159) transports the composite lift along this comparison. [Verified.above](../../Prelude/Separation/Reindex.lean#L163) checks agreement over that derived comparison. For an existing independent lift of \(G\), agreement over the original square is a separate input.
- **Compose changes.** Transport respects [identity](../../Prelude/Container/Action.lean#L76) and [successive comparisons](../../Prelude/Container/Action.lean#L78) pointwise. Verified squares compose [horizontally](../../Prelude/Separation/Pasting.lean#L64) and [vertically](../../Prelude/Separation/Pasting.lean#L70) over the corresponding pasted base comparisons. [Renamings compose](../../Prelude/Separation/Pasting.lean#L81) with both inverse laws. These results construct witnesses for the chosen paths. Full higher coherence between all possible pasting proofs remains open.
- **Execute the comparison.** Given a verified caller and a total provider satisfying the final contract, [Above.run](../../Prelude/Separation/Reindex.lean#L118) gives identity in \(\sum_{u:R}\sum_{y:X(u)} H(u,y)\), simultaneously comparing the resumption index, result and proof of its required property. [verifyIso](../../Prelude/Separation/Polynomial.lean#L111) converts the caller’s dependent separating implication to the form used here.

## A square that discriminates between two lifts

The [fusion counterexample](resource-lenses.md#why-fusion-needs-a-proof) uses a two-bit split witness. Reassociation toggles the second bit when the first bit is set. The staged and fused implementations act by two toggles and one toggle respectively. At the unchanged boundary their results disagree.

Take \(a\) to be identity. Let \(b\) apply the same conditional toggle on issue and on response. [change](../../PreludeTests/ResourceLens.lean#L210) and [twice](../../PreludeTests/ResourceLens.lean#L213) check that it is invertible. [comparison](../../PreludeTests/ResourceLens.lean#L226) checks the square for all issues and replies, including cases where the outgoing split changes. [withChangedProvider](../../PreludeTests/ResourceLens.lean#L237) compares the two executions at corresponding providers.

The [marked specification](../../PreludeTests/ResourceLens.lean#L246) lets an admission require the first return bit to be set. Its postcondition includes a separate Boolean witness. The chosen evidence translation negates that witness on each change of presentation. This is an explicit choice additional to the map on splits. The [inverse laws](../../PreludeTests/ResourceLens.lean#L253) check both levels.

| Execution in the test | Caller result | Returned evidence bit |
| --- | --- | --- |
| Staged with the transported provider and evidence | true | true |
| Fused with the original provider and transported derivation | true | true |
| Fused with a derivation that omits evidence translation | true | false |

[verifiedRun](../../PreludeTests/ResourceLens.lean#L296) checks the complete dependent result. [missingChange](../../PreludeTests/ResourceLens.lean#L310) derives a contradiction from a displayed square with the third derivation. Its failure concerns proof reuse. A program observer that only reads the result cannot see this difference.

## Scope and next test

The checked comparison uses a fixed algebra and preserves \(r,u\) at the boundary. It permits different internal resources and binding witnesses. The [universe client](../../Sonatina/Checks/Universes.lean#L76) varies all four interfaces and their specification levels independently. No general preservation of PRSA operations follows from an invertible map of polynomial presentations.

For a change of resource coordinates \(\rho:R\cong R'\), a candidate extension first pulls a signature back to \(R\). Use issues \(I_{P'}(\rho r)\) and reply fibres \(J_{P'}(s,\rho u)\). Transport the result family and contracts along the same isomorphism. To derive this from resource composition itself requires compatible isomorphisms of split witnesses

$$
\mathrm{Sep}_R(a,f,t)\cong
\mathrm{Sep}_{R'}(\rho a,\rho f,\rho t).
$$

Check unit, symmetry and reassociation against these isomorphisms, including their action on verification. The positive cell calculation alone supplies none of those laws. Extending the construction to mixed polarity, traced feedback and nonreturning execution also remains open.
