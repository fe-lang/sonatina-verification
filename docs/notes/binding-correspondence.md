# Do the two descriptions of a binding admit the same routes?

**Exploratory evidence.** The [binary join specification](../architecture/binding.md#one-binary-join) proposes a representation by maps on occurrences. The question is whether it loses a routing allowed by the split construction or admits a spurious routing. Compare the selected destinations, ignoring the names of intermediate positions and the number of derivations of a route.

## Two cases that separate the alternatives

- An unrestricted function accepts a left child with two distinct imports, a right child with one export and a closed parent, sending both jumps to the same export. At this single join there is only one matching bound occurrence available. Two callers can still share that entry by contracting their requirements when they are separate children.
- Requiring the combined function to be injective rejects a left and a right import referring to one outstanding parent import. That is precisely contraction. It also rejects an internal jump to a re-exported entry.

## Finite comparison

Use one payload type. Give each of the six contexts \(E_L,I_L,E_R,I_R,E,I\) independently zero, one or two numbered occurrences. Keep all six sets disjoint by tagging them. For each of the \(3^6=729\) interface triples, compute two sets of ordered tuples of destinations.

1. **Enumerate splits.** In each direction choose a subset of imports to bind and an ordered selection of distinct opposite exports of that length. Choose any subset of the used exports to hide. Enumerate bijections between the surviving exports and parent exports. Pair any subset of the remaining left imports with an equally large subset of the remaining right imports in every possible order. Treat each pair and each unpaired import as one group. Enumerate bijections between groups and parent imports. Discard choices with incompatible counts.
2. **Enumerate maps.** For each of the three maps in the specification, enumerate ordered selections without replacement from its tagged codomain. Take their Cartesian product and filter by joint coverage.
3. **Compare per interface triple.** In each enumeration, list the destinations in parent export order, left import order and right import order. Deduplicate these tuples and compare the two sets for equality. Comparing only their cardinalities would miss a change of target.

The two enumerations agreed on all 729 triples. Of these, 196 admitted at least one routing. Summing the number of distinct routings over triples gave 1,987.

## Constructive argument for one join

**Proof sketch, unformalized.** Fix finite enumerations of the six families and decidable equality of occurrence indices. Allow different payload codes at different positions. Each edge carries agreement of its endpoint codes. Assume transport of payloads along code equality is independent of the equality witness, as for discrete stack signatures. All searches below compare occurrence indices.

**Bag lemma.** A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), PhD dissertation, TU Delft, 2021, Figs. 4.7 and 5.9, gives list separation with permutations. Reading a split of \(Z\) into \(X,Y\) gives injections \(X\to Z\) and \(Y\to Z\). Each output position takes one left occurrence, one right occurrence, or both in the duplication case. The injections jointly cover \(Z\). A disjoint split excludes the last case.

Conversely, scan \(Z\) in order. At each position find its preimage on **each** leg by finite search. Injectivity gives at most one per leg and coverage excludes the empty pair. Emit the corresponding list constructor, using agreement of payload codes for duplication. Every source position is consumed exactly once, so the two lists of consumed indices give permutations back to \(X,Y\). Take the output permutation to be the identity. This reconstructs a split with the given maps.

**Apply the lemma to Fig. 5.10.** Partition each source family by the destination tag of its map. These three disjoint splits recover the two bound versus residual import partitions and the origin of every exposed export. The remaining three splits are obtained by restricting the maps to the indicated tags.

| Target | First leg | Second leg | Overlap means |
| --- | --- | --- | --- |
| \(E_L\) | \(v\) from \(E\) | \(r\) from \(I_R\) | Re-export on the left |
| \(E_R\) | \(v\) from \(E\) | \(l\) from \(I_L\) | Re-export on the right |
| \(I\) | \(l\) from \(I_L\) | \(r\) from \(I_R\) | Contraction |

Each row is jointly covered. Use the same enumerated subfamily on both sides of every intermediate connection. In the reverse direction, a source selects one leg by its disjoint split, then follows that injection to the target. Distinct tags give distinct targets. Within a tag, injectivity follows from the bag lemma. Thus either round trip preserves each original source's destination and its payload transport.

## What the round trip forgets

Take a disjoint split with two equal-typed positions on the left and none on the right. Swapping both the left and output permutations in Fig. 5.9 leaves every route unchanged, yet inspecting the left permutation distinguishes the derivations. Conversely, a selected preimage used to certify coverage of a contracted import can arbitrarily favour either caller.

A dependent admission or execution family that inspects such choices needs explicit transport between presentations of the same route, compatible with identity and successive transports. Alternatively, retain the derivation wherever the choice matters. If payload equality itself carries computational information, the comparison must also account for the induced maps on payloads. The [substitution law](../architecture/binding.md#what-composition-must-preserve) and coherent transport under reassociation remain separate proof obligations.
