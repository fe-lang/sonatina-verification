# When can Fe fuse two transform layers and drop the buffer?

**A Lean model of one Fe scheduling decision · 16 coefficients, four lanes**

For the first two binary layers of a 16-point number-theoretic transform, a compiler can replace an intermediate array `B` with four private values per lane under three assumptions. Input `A` and output `C` occupy separate storage. Both plans apply the same total, pure butterflies in the same operand order. The caller observes only `C`. Lean checks that the two plans return the same coefficient at every index and that the four specified memory footprints split and rejoin.

Changing one assumption at a time explains what an entry in Fe’s legal join table would need to certify.

| Change | Result in the [Lean example](../../Sonatina/Checks/FeFusion.lean) |
| --- | --- |
| Keep `A` and `C` separate and `B` private | The fused plan is an [admitted candidate](../../Sonatina/Checks/FeFusion.lean#L120-L140) for all natural-valued inputs and butterflies. |
| Bind `A` and `C` to the same base | [The split fails](../../Sonatina/Checks/FeFusion.lean#L65-L71). Lane 0 writes `C[1]` where lane 1 reads `A[1]`. |
| Promise a reader the value of `B[0]` | [The plans are distinguishable](../../Sonatina/Checks/FeFusion.lean#L142-L146). The reference can publish `some 7` while the private plan returns `none`, even with identical `C`. |
| Reverse a pair of operands | [A projection returns 8 instead of 7](../../Sonatina/Checks/FeFusion.lean#L148-L154). The write addresses are unchanged. |
| Change only the cost of crossing the layer boundary | [The winner changes](../../Sonatina/Checks/FeFusion.lean#L156-L166) within the same legal set. |

The main result for a compiler is the distinction between **forwarding a value** and **deleting its publication**. A second layer may consume an intermediate locally even when a third consumer still needs it. Such a plan would have to retain the promised publication. An internal use count alone cannot decide that question.

## Reproduce the result

Run from the repository root with the [pinned Lean toolchain](../../lean-toolchain). The first command checks the example. The second runs the full build, axiom audit and kernel checks.

```sh
lake build Sonatina.Checks.FeFusion
python3 scripts/verify.py
```

The fixture follows *Scheduling Fe programs with a value/state dependence graph* (15 December 2026), “Eliminating an intermediate buffer”, for Fe revision `66b8894fc7`. It is a hand-written Lean model. It runs independently of Fe and the GPU. The outstanding integration step is to check that an actual generated program realizes these ordered edges and accesses under the stated assumptions.

## Follow one pair through the two layers

A butterfly takes two ordered inputs and produces two ordered results. Lay each 16-element array out as a four-by-four grid in row-major order. Lane `i` reads column `i` of A and writes row `i` of C. Its [first-layer butterflies](../../Sonatina/Checks/FeFusion.lean#L94-L97) produce four values.

| Butterfly | Ordered inputs | Intermediate outputs |
| --- | --- | --- |
| `i` | `A[i], A[i+8]` | `B[2i], B[2i+1]` |
| `i+4` | `A[i+4], A[i+12]` | `B[8+2i], B[9+2i]` |

For each bit `p`, second-layer butterfly `2i+p` takes `B[2i+p]` and `B[8+2i+p]` in that order. Its output bit `q` selects destination `C[4i+2q+p]`. Lane zero makes the ordering visible.

| Second-layer input pair | First output | Second output |
| --- | --- | --- |
| `B[0], B[8]` | `C[0]` | `C[2]` |
| `B[1], B[9]` | `C[1]` | `C[3]` |

Writing each pair consecutively would exchange `C[1]` and `C[2]`. Every destination would still be unique.

The [two-pass definition](../../Sonatina/Checks/FeFusion.lean#L96-L103) names the intermediate as a function. The [fused definition](../../Sonatina/Checks/FeFusion.lean#L105-L114) directly feeds the two pairs to the next butterflies. [`same`](../../Sonatina/Checks/FeFusion.lean#L116-L118) proves equality for every output position, input and pair of pure butterfly functions over any element type. It uses the same functions at the same indices on both sides. The library still has to justify the chosen field operations, twiddle factors, direction and scale.

### Split, join and refusal

For a physical memory image `v`, let `Li` contain the cells in A’s column `i` and C’s row `i` with their values in `v`. [`Cover` and `separate`](../../Sonatina/Checks/FeFusion.lean#L34-L63) construct three witnesses of compatible ownership. Each `Sep` relates two parts and their union.

```text
Sep(L0, L1, left)     Sep(L2, L3, right)
           Sep(left, right, whole)
```

The same witnesses describe how to partition a given image and how to recombine its four parts. Exclusive ownership suffices for reads here since the columns are disjoint. With equal bases, even the first two parts cannot be combined into any heap. A [one-cell heap execution](../../Sonatina/Checks/FeFusion.lean#L73-L86) demonstrates the conflict at offset 1. Reading before the write returns 0. Reading afterwards returns 1.

**Scope.** These are static footprints and a separate pure value proof. The model does not execute an entire fused kernel against the heap. It leaves partial overlaps, machine-width arithmetic, faults, barriers, memory visibility and lifetimes open. The two-pass reference consumes a snapshot. A physical fallback with overlapping buffers would need its own validation.

### What the scheduler can choose

With separate storage and a private intermediate, [`Candidate.choose`](../../Sonatina/Core/Choice.lean#L59-L62) compares the two-pass original at `6 + boundary` units against fusion at 9. Boundary prices 2, 3 and 4 select two passes, two passes on a tie, and fusion, respectively. These are synthetic costs. No timing claim follows.

## From one legal join to Fe scheduling

A useful first integration would produce one checked entry in the legal join table used by Fe’s compile-time function evaluation (CTFE). Give the checker both plans and the actual specialized operations. Ask it to return the ordered producer and consumer ports, the resource split and any conditions left for launch. A refusal should identify an offending port, physical cell or external observer.

### What the nested search must retain

In the Fe review’s nested search, two forward transforms feed a pointwise multiply and then an inverse transform. One plan mixes canonical and Montgomery representations and costs 13 units. Keeping both transforms in Montgomery form costs 17. The parent can decode both to the same mathematical spectrum. It cannot necessarily consume them through the same operations, at the same price, with the same resource requirements.

For the reported expensive inverse profile, the implied remaining work is 11 and 3 units respectively. The mixed plan costs `13 + 11 = 24` overall, while the Montgomery pair costs `17 + 3 = 20`. Keeping only the cheapest child loses four units in this synthetic model. The Lean fixture tests the separate boundary-price decision above. It does not reproduce the nested Fe search.

A sufficient pruning rule is that **every allowed completion of the discarded plan has a completion of the retained plan with the same required observations, compatible resources, and no greater total cost**. For additive work, a cheaper child can replace a more expensive one when both admit the same continuations at equal downstream costs. An exchange state should distinguish representation and scale, order, layout, outstanding publication and failure obligations, resource guarantees and target assumptions whenever these affect a continuation. A Montgomery operation on canonical inputs can change the scale even though all three wires have type `u32`. Encode a conversion as an operation with its own evidence and cost.

Start with explicit alternatives at each boundary. Merge states only after showing identical relevant futures or a sound dominance relation. With non-additive span and capacity constraints, retain nondominated feasible choices under a monotone model. Price estimates with unknown measurement status need their own policy. A cap bounds search quality without granting any new permission.

[Sonatina’s selector](../../Sonatina/Core/Choice.lean#L22-L62) gives a useful **flat oracle** for a finite pool of certified complete plans with natural-valued costs and an admitted original. It proves membership and minimality within that pool. A particular intermediate scale may have no feasible producer. Inserting the original into every row would invent reachability. Keep an empty row explicit and compare nested selection against independently enumerated complete plans on the small fixture.

For a related example, see Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=132), University of Cambridge Computer Laboratory Technical Report UCAM-CL-TR-705, 2007, §6.4, Figures 6.5–6.6. A commitment to a cut can force an avoidable spill. The Fe workload adds a testable version of the same planning problem where a field representation restricts the next operation.

### How to compare two producers

Give both producers the same operation IDs, substitutions, target capabilities, observation contract and proposed implementations. Compare an importer from Sonatina v1 with checked summaries against a producer working directly from normalized Fe. Compare the **facts they justify for the same proposed edge**. Use a small, versioned record attached to a specialization and a digest of the exact emitted operations. A digest detects stale evidence. It cannot prove a semantic claim.

| Evidence owner | Check and refusal witness |
| --- | --- |
| Fe library | Establish field, root, direction, scale, layout and mathematical laws. A changed twiddle or unsupported conversion breaks the equality premise. |
| Producer and region checker | Authenticate access rights, ordered def-use edges and versions, footprint coverage, interval extent and absence of escaping uses. Return the first bad operand, duplicate address, missing right, external reader or fault path. An erased guarantee is unknown unless independently recovered. |
| Backend | Check actual shifts, products and address arithmetic at machine width, capacity, barriers, status writes and correspondence to emitted instructions. Restrict the first interior to total operations and one invocation per fused group. Preserve the checked wrapper’s fault ordering. |
| Runtime | Resolve buffer identity, offsets, lease lifetime and visibility. Discharge a residual guard, take a separately validated fallback or refuse. Serializing requests cannot fix the within-kernel collision. |
| Fe compile-time function evaluation (CTFE) | Price only the permitted alternatives under the stated assumptions. Keep unavailable measurements, conditional validity, known failures and unsupported imports distinct. |

Run CTFE over symbolic descriptions and summaries, then independently check the chosen generated instance. A failed check must be visible. On this small instance the checker can validate every generated alternative offline, and exhaustive enumeration can check the selected cost. Keep three controls separate. A pure reorder tests schedule independence. Forwarding with a live B tests the value map. Removing B with a toggled external reader tests contextual equivalence. Retain the review’s other mutations, including a stale lease, an earlier division fault and an order-sensitive scan.

Record false approvals first, then legal plans missed, guard burden, unsupported cases, compilation cost, temporary storage and measured end-to-end cost. If the importer recovers the same legal set with equally useful diagnostics at lower cost, prefer it. A specific lost guarantee that excludes a useful legal schedule justifies an earlier producer. A speed difference with identical legal sets points first to lowering and the cost model.

## What each Sonatina experiment contributes

**What reaches the next consumer?** A [wire](../../Sonatina/Sequent/Interface.lean#L25-L41) records a destination for each outcome and a source slot for each destination field. The [redirect](../../Sonatina/Checks/Sequent.lean#L114-L122) and [field-order checks](../../Sonatina/Checks/Sequent.lean#L139-L148) illustrate why a checker needs both. For each butterfly input, record the producer occurrence, output ordinal, consumer occurrence, input ordinal and specialized operation identity. Reassociation preserves [routing](../../Sonatina/Binding/Wiring.lean#L129-L132) and transports [evidence for a returning interaction](../../Sonatina/Binding/Wiring.lean#L163-L168). The binding tree alone lacks the arithmetic and field selections needed to verify a transform.

**Who can observe the cut?** A [hole](../../Sonatina/Core/Hole.lean#L23-L44) expresses replacement relative to the surrounding program. An exchange of two results depends on whether the continuation can distinguish them. Lean checks [necessity](../../Sonatina/Checks/Continuation.lean#L34-L35) and [sufficiency](../../Sonatina/Checks/Continuation.lean#L83-L88) for a specific exchange. The [framed erasure](../../Sonatina/Checks/Contextual.lean#L19-L23) and [halt and ownership examples](../../Sonatina/Checks/Contextual.lean#L105-L120) motivate checking exports, fault paths, trace consumers and publication obligations of `B`. An intermediate can be private on success and visible after a fault.

**Which resources come back?** A [resource-sensitive interaction](../../Prelude/Separation/Polynomial.lean#L33-L47) separates the issued command from the resources the caller retains. The [reply](../../Prelude/Separation/Polynomial.lean#L97-L110) lets the continuation use the postcondition for that particular request. A [checked example](../../PreludeTests/ResourceLens.lean#L313-L343) reuses one returned exclusive slot while retaining another cell. For a two-pass transform, the analogous obligation is that the producer returns a filled `B` that the consumer may read.

The current [sequent constructors](../../Sonatina/Sequent/Syntax.lean#L55-L61) require a static split. [`Link.resume`](../../Sonatina/Sequent/Judgment.lean#L102-L111) passes evidence but lacks this change of ownership index. A useful next test would express the passes as two inspectable operations and refuse the second when the first fails to return the promised version. Immutable twiddles need stable read authority. Actor publication additionally requires success, visibility and a live lease.

**Can everyone share one implementation?** Sonatina [groups caller obligations](../../Sonatina/Analysis/Sharing.lean#L33-L45) and can [select a common body](../../Sonatina/Analysis/Sharing.lean#L202-L226) given an exact checker. In a [three-caller example](../../Sonatina/Checks/Sharing.lean#L120-L147), every pair admits a shared implementation, yet none works for all three. Imagine consumers accepting scale sets `{a,b}`, `{b,c}` and `{c,a}`. Each pair intersects at a different scale. A join must retain an actual common representation or explicit adapters satisfying all uses. Pairwise conflict checks on already fixed footprints answer a different question.

**Does a legal choice survive lowering?** The conditional return example connects [selection and emission](../../SonatinaExamples/Branch.lean#L46-L58) to [execution on an EVM model](../../SonatinaExamples/Branch.lean#L87-L94) for both Boolean inputs. For Fe the corresponding obligation is to relate the selected plan to the actual instantiated GPU IR and then validate its lowering.

### Other implementations and their limits

These comparisons draw on source inspection at the listed Git revisions. The draft ANF and region optimizer snapshots are local archives. Reproducing the fusion result requires only this branch.

| Experiment and source | Reuse for Fe | Limit that matters |
| --- | --- | --- |
| **Baseline** `b7d947d` · `Prelude/Separation.lean` 273–276, 379–396 · `Sonatina/Core/HeapMachine.lean` 204, 385, 418–427 · `Prelude/Container/Commute.lean` 99–119 | Pointwise exclusive cells, framed heap operations, read/read and distinct-key store/read commutation. Lift pairwise call commutations through computations under a specified congruence. | The machine reports an unowned access with a unit error. Its result does not record the heap at a stop. A read/read equation gives no permission to copy a linear resource. More laws are required for other operation pairs and parallel execution. |
| **Draft ANF** `a6cdaf4` · `Draft/Sequentialization.lean` 85–100, 1085–1116 | A ready step carries evidence for moving it. Straight diagrams have a finite enumeration with a coverage result up to agreement. Useful as an oracle on very small projected examples. | Interchange requires one pure side and soundness of the rules. Independent writes and graph-changing fusion exceed the result. |
| **RVSDG prototype** `f38f5a8` · `Sonatina/Rvsdg.lean` 27–36 · `Sonatina/Schedule.lean` 53–77, 1497–1511 · `Sonatina/ScheduleCongruence.lean` 903–928, 1364–1376 | Occurrence and output-port identities, effect versions, ready sets, and liveness including region outputs. Two valid schedules for one well-formed operation region with lawful semantics and a successful evaluation produce matching results and state. | Preserving one node set is weaker than deleting B. Linear effects order even shared reads. The no-fault congruence and serial schedule results cannot establish GPU synchronization. |
| **Region optimizer** `23f64d9` · `Sonatina/RegionOpt.lean` 1722–1737, 7039–7058 · `Sonatina/Checks/RegionOpt.lean` 215–245 | Indexed store-to-load forwarding gives the right first step. The example removes an array load while retaining array and exit effects. | Requires a successful store, matching index and unchanged relevant state, or a stronger noninterference argument. The pipeline assumes semantic laws and table order. Removing the stores and the allocation needs another argument. |
| **Agda** `905dbb9` · `src/Syntax/Interface.lagda.md` 9–16 · `src/HData/sList/Type.lagda.md` 14–18 · `src/Trait/Algebra/Separation.lagda.md` 71–77, 124–126 | Swapped lists suit resources whose order is immaterial. Separation retains evidence of a particular split. | Adjacent swap is equality in the bag. Preserve operand ordinals in the elements or use ordered ports. `src/Theory/VSDG/Base.lagda.md` contains only a module and import. |
