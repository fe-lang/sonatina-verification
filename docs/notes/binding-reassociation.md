# Does a cut determine the intermediate label interface?

**Uniqueness at arbitrary cuts, unformalized.** [Open reassociation](../architecture/binding.md#generalization) constructs a destination-preserving rotation of three arbitrary interfaces. This note asks whether the destination information also determines an interface for every cut of a larger tree. For the [proposed binary join](../architecture/binding.md#one-binary-join), a fixed routing and a chosen cut determine the interface at that cut up to reindexing. This gives a candidate associator that preserves destinations. The argument concerns label occurrences. It assumes finite enumerations, decidable occurrence equality and discrete payload types with unambiguous transport. It leaves ordinary control, execution and verification evidence to separate laws.

## Flattening

Fix the leaf interfaces \((E_i,I_i)\) and root \((E,I)\). For a set of leaves \(S\), write \(E_S\) and \(I_S\) for the tagged sums of their exports and imports. Write \(N\) for all leaves. Following the bindings yields a type-preserving routing

$$
\rho:E+I_N\longrightarrow E_N+I.
$$

The root exports map injectively into \(E_N\). Each leaf's imports map injectively into \(E_{N\setminus\{i\}}+I\). The images jointly cover the target.

To see why, follow an import upward until it reaches a sibling's export or a root import. Once it reaches an export, descend to its defining leaf. This path is finite even if the program jumps back to an earlier block. Two imports of one leaf stay distinct while ascending by the injection at each join. If one leaves the ascent earlier, its target lies in a sibling subtree that the other can no longer reach. Distinct exports stay distinct on descent. For coverage, trace any target backward through a covering source at each join until reaching a root export or a leaf import.

## Cutting

Conversely, suppose \(\rho\) satisfies those conditions. For a cluster \(S\) in any chosen bracketing, index its interface by the following **destinations**.

$$
\begin{aligned}
V(S)&= E_S\cap\rho(E+I_{N\setminus S}),\\
R(S)&= \rho(I_S)\setminus E_S.
\end{aligned}
$$

Expose an internal binder if it is visible at the root or reached by a caller outside \(S\). Require one import per distinct external destination reached from \(S\). Finite filtering of the target enumeration constructs both families. Preserve the maps from individual callers to these positions.

At a leaf, coverage and exclusion of self-targets expose every binder. Injectivity identifies its imports with its requirements. At the root, the exposed binders correspond to \(E\) via \(\rho\), and the requirements are exactly \(I\). Use these bijections to keep the original boundary numbering.

For children \(A,B\) with parent \(S\), send each exposed parent export to the child containing its destination. Send each requirement of \(A\) to the matching export of \(B\) if its destination lies there, or to the matching requirement of \(S\) otherwise. Do the same for \(B\). Each map preserves the destination index, hence is injective. Every child export visible at this cut is reached from the sibling or through the parent. Every parent requirement comes from at least one child. This proves joint coverage. Following these maps recovers \(\rho\) on every original occurrence.

## Uniqueness and coherence

In any existing tree, an export at the cut resolves to a distinct internal binder. Coverage above the cut supplies an outside use or a root exposure. Conversely, each such use must cross the cut through an export. Similarly, each cut import is reached from below and resolves injectively outside the cluster. Every caller inside with an outside destination must pass through such an import. Thus the two families above are forced.

Two sequences of cuts ending at the same tree therefore agree after the unique reindexing matching destinations at each node. This includes both paths around the four-leaf pentagon. Keeping the original target enumeration gives a common order for reconstructed internal families. The routing alone does not select a tree.

**Limit of the claim.** If two callers share one requirement, either can witness its coverage. The routing does not select between those witnesses. A proof of equality of entire structures in Lean would need an additional argument. A first law can instead compare destinations and transported payloads pointwise, with an explicit reindexing of intermediate positions.

## Finite check

For a single payload type, enumerate flat injections satisfying the conditions above. Independently enumerate binary joins at every node of each ordered bracketing, allowing each intermediate context size from zero to the sum of the corresponding leaf counts below it. Resolve all paths and deduplicate by the ordered targets of the original occurrences. Compare the resulting sets for each fixed boundary profile. Both root context sizes range independently from zero to two.

| Leaves | Size of each leaf context | Bracketings | Profiles | Profiles admitting a route | Distinct routes summed over profiles |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3 | 0–2 | 2 | 6,561 | 2,668 | 584,720 |
| 4 | 0–1 | 5 | 2,304 | 1,035 | 15,759 |

All compared sets agreed. The check tests which routes exist. Comparing different sequences of [certified rotations](../../Sonatina/Binding/Wiring.lean#L129) still requires transporting the routes and evidence through enclosing joins.
