# How does a run move across reassociation?

**Hypothesis.** Regard execution as a family over presentations of a binding. The associator changes the presentation. Its displayed action takes a particular execution over the first presentation to an execution over the second. This formulation asks what happens to the witnesses inside a run, even when its output is fixed.

## One execution under two cuts

Take the [two callers and one provider](../architecture/binding.md#what-composition-must-preserve). Start at the jump from \(B\) with payload 7. In the first tree, \(B\) uses the import shared with \(A\). In the second tree, \(B\) binds to \(C\) locally.

```text
((A B) C)    B(7) ──► shared import(7) ──► C(7) ──► body run u ──► y
                                             │          │
                                          same entry    same u
                                             │          │
(A (B C))    B(7) ───────────────────────► C(7) ──► body run u ──► y
```

The upper path makes two administrative transfers, the lower one makes one. Rebuild the evidence for the transfers and carry the body run \(u\) across. Even if several body runs produce \(y\), this construction specifies which one to use.

## The proposed displayed law

Fix leaf implementations, external boundary and ordinary control connections. Let \(b\) be a tree of binding witnesses and \(\alpha b\) a chosen reassociation. First establish a pointwise agreement \(h_b\) of their routes on the **original** occurrences, including transport of payloads. The [cut argument](binding-reassociation.md) concerns this base obligation for labels.

For fixed input \(x\) and outcome \(y\) the proposed lift has type

$$
\widehat\alpha_{b,x,y} :
  \mathrm{Run}(b,x,y) \longrightarrow \mathrm{Run}(\alpha b,x,y).
$$

On dependent pairs it acts by \((b,u)\mapsto(\alpha b,\widehat\alpha_{b,x,y}(u))\). Projecting to the first component recovers the specified reassociation. A reversible change of presentation should admit an inverse on the relevant run fibres, with identity and composition laws. A raw PRSA associativity operation supplies the new splits. It does not supply these laws or even a round trip on all [auxiliary evidence](binding-correspondence.md#what-the-round-trip-forgets).

The choice of fibre is substantive. One possible outcome \(y\) includes the exit, returned data, final state and ordered public events. A richer fibre can record a resource derivation over the run. To move that evidence, the frame and dependent postcondition must commute with the change of split. A cost that counts every transfer already distinguishes the two paths above.

## A checked case

The [Lean construction](../../Sonatina/Core/Route.lean) starts after resolution has been specified. A finite `Route` \(p\) accepts an input in \(S\) and delivers an entry in \(D\), including its payload. It can follow an active summand and perform deterministic transfers. A body \(F:D\to Y\to\mathrm{Type}\) assigns a type of runs to each entry and outcome.

There are two interpretations. `resolve` computes \(f_p:S\to D\). `run` composes the individual transfer relations using [`Rel.seq`](../../Prelude/Relation.lean), so an execution contains the intermediate values and step evidence. By induction on the route, using `Rel.graphSeq` at each transfer, `Route.normal` gives

$$
N_p:\mathrm{Run}_F(p,x,y)\cong F(f_p(x),y).
$$

Given \(h_x:f_p(x)=f_q(x)\), the map of runs in `Route.lift` is

$$
\widehat h_x=N_q^{-1}\circ
  \mathrm{transport}_{d\mapsto F(d,y)}(h_x)\circ N_p.
$$

- `preserves` proves that projecting the new run returns the transported original body witness. The example carries an arbitrary natural number distinguishing runs with the same result.
- `self` and `compose` check identity and successive lifts pointwise. For two successive lifts the direct lift uses the composite equality witness. A pentagon for binding trees still requires comparing the base transports along both paths.
- [`Loop.agreement`](../../Prelude/Relation.lean) lifts step agreement to finite runs. [`twoVisits`](../../Sonatina/Checks/Reassociation.lean) checks a transfer back through the other caller followed by an exit with the original payload.
- `recover` proves a converse. Use a body that returns its whole entry. Agreement of its run families implies \(f_p(x)=f_q(x)\) for every \(x\). Such a body is a mathematical probe. An actual program's observation contract can be weaker.

The [negative checks](../../Sonatina/Checks/Reassociation.lean) distinguish a redirected jump, an observer counting transfers, and a corrupted payload that a tag-only body cannot detect. In particular, agreement for **one** body can justify a contextual transformation without establishing a structural reassociation law.

## What remains to connect

The routes in the check are supplied by hand. Derive them from the actual binary witnesses, prove agreement with interpretation of the [polynomial wiring](../architecture/binding.md#interpreting-the-witness), and extend the [verification lift](../architecture/verification.md) to general admission and resource evidence. In a language with observable steps, show which transfers may be hidden. Infinite runs require a progress argument that excludes infinite administrative activity between visible steps.

Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=33), arXiv:2509.05462v2, 2026, §4.4, define a trajectory for a configuration. [Corollary 4.17 and Theorem 4.18](https://arxiv.org/pdf/2509.05462v2#page=36) describe its record and relate its result to composition. [Corollary 4.21](https://arxiv.org/pdf/2509.05462v2#page=38) specializes adequacy to the partial-function algebra. A coherent comparison of proof-relevant runs across two Sonatina binding trees is an additional obligation.
