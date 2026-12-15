# What sequentialization must recover from a VSDG

Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf), University of Cambridge Computer Laboratory, Technical Report UCAM-CL-TR-705, December 2007. The report is based on his May 2007 PhD dissertation. Page links refer to the printed pages of the report.

**A program can specify which values it needs while leaving open how to get them.** Lawrence argues that discarding the original control-flow graph (CFG) lets a compiler find paths and places for computations that the source never provided. He also shows why this freedom has a cost. A compiler must choose an evaluation strategy, arrange for a single program counter to implement it, and decide which results to keep live. A good choice for one of these tasks can make the others harder.

Three passages locate the tension particularly well.

| Question | Lawrence's answer |
| --- | --- |
| Where did an apparently automatic optimization go? | [§1.7.1, p. 18](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=18) explains how a representation can defer a decision until the compiler has to make it again. |
| Can the source carry useful evidence of a solution? | [§5.3.1, p. 103, footnote 9](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=103) suggests recording source short-circuit evaluation in sharing partitions because exhaustively finding tail-sharing opportunities could be expensive. |
| When is greater normalization an advantage? | [Chapter 8, p. 162](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=162) makes the advantage conditional on being able to select the best output corresponding to the intermediate form. |

[Normalization](#normalization) · [Semantics](#semantics) · [Continuations](#continuations) · [Two examples](#two-examples) · [Sharing](#sharing) · [Scheduling](#scheduling) · [Splitting](#splitting) · [Conclusions](#conclusions)

## Normalization

Lawrence distinguishes two ways to normalize. A compiler can explicitly order two independent instructions by some convention. Alternatively, it can use a representation that leaves their order unspecified. The first picks a representative. The second makes several source arrangements indistinguishable. When the target requires an order, the second compiler still owes a decision. [§§1.5–1.7.1, pp. 14–19](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=14)

The **Value State Dependence Graph** (VSDG) makes dependencies explicit. A `γ` node selects one of two tuples according to a predicate. Its edges describe which values supply the result under each condition. The graph leaves considerable freedom over the control transfers that will deliver those values. Even the difference between computing a sum before a test and computing it only on the true branch can disappear. Register pressure after optimization might favor one placement over the other. [§1.5.3, p. 17](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=17) and [§2.6, pp. 39–44](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=39)

This yields two separate cost arguments.

- **Cost of compiling.** In [§1.4, pp. 13–14](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=13), Lawrence treats an intermediate representation (IR) as an abstract data type. A compiler constructs it once, operates on it many times, then translates out of it once. Easier dataflow analyses can justify expensive conversion at the ends. In [§1.7, p. 18](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=18), he identifies the harder case. Several choices absent from the IR must be made together when translating out. A moving frontier of reducible nodes must become a program with one current instruction.
- **Cost of the compiled program.** The programmer may have exploited knowledge of an input distribution or a library's use that the compiler lacks. Normalization can undo that work. Lawrence also cautions that programmer expectations can be wrong. He favors profiling and allows different choices for equivalent fragments at different sites. [§1.3, pp. 12–13](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=12)

The first problem can arise even with a fixed cost criterion. The second can leave the compiler unable to rank two available outputs.

## Semantics

Lawrence assumes that the frontend has settled any permissible source-language ambiguity. For a fixed input, the compiler must preserve the observable result, including side effects and termination behavior. The same result may arise through many sequences of reductions. His initial account of sequentialization narrows that set of **traces** by stages until the CFG determines a single execution for the input. Optimizations before sequentialization can change the trace set while preserving the observable result. [§1.3, p. 12](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=12) and [§2.7.1, pp. 44–45](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=44)

### What the trace set contains

For a VSDG `G`, Lawrence considers the family `h(G)` obtained by flattening hierarchical nets, merging identical computations on the same operands by hash-consing, and cloning nodes to divide their uses. The trace set ranges over reductions of graphs in this family. Even the number of times a stateless operation executes can vary. This is a larger choice than the topological orders of one fixed collection of nodes. Different software pipelinings of a loop can already belong to the same family. [§2.7.3, pp. 46–49, especially footnotes 17–18](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=46)

Two limits matter. The construction gives particular transformations for generating the family. It makes no claim to enumerate every program with the same observable behavior. Lawrence also leaves the correspondence between reduction steps and machine operations informal. Counting branches or register moves requires further choices about what to count.

### Demand, termination and state

An operation becomes eligible for reduction when its operands are available and a path to a result remains open. A `γ` can select the demanded arm without evaluating the other. Once a reduction rules out the only remaining use, an otherwise ready computation can cease to be eligible. In the infinite unfolding of a loop, fairness requires that an eligible reduction eventually happen or cease to be eligible. This permits finite speculation and prevents unbounded speculation from introducing divergence. Lawrence develops the result semantics by successive approximation for graphs without I/O. [§2.2.3, pp. 29–31](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=29) and [§2.7.2, pp. 45–46](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=45)

Stateful operations have a fixed evaluation count for a given execution. The basic VSDG threads a single state, consumed linearly, imposing a total order on the stateful operations that execute. A branch predicate must be available before the state paths diverge. One static stateful operation needs a definite incoming state, so alternative states can require an explicit merge before the operation. [§2.6.7, pp. 43–44](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=43) and [Appendix B.4–B.5, pp. 172–174](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=172)

[Appendix B.6–B.7, pp. 174–175](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=174) sketches extensions. Independently threaded portions of state could relax ordering for disjoint memory accesses. Splitting and joining them changes the usual arity assumptions and requires alias information. Lawrence also considers relaxing read order, separating termination constraints from memory effects, and making exception tests explicit. Even disjoint accesses can fault. Placing a zero-divisor test in the graph still leaves the compiler responsible for safe speculation of the division.

## Continuations

What must happen after an operation? The answer changes across Lawrence's representations. A VSDG node offers a set of potential consumers. A **Program Dependence Graph** (PDG) adds control conditions. Entering a PDG group commits the execution to all its children in some dependency-respecting order. A CFG gives an ordinary instruction a specific successor and a branch a successor for each outcome. Two unrelated computations can become neighbors simply because the scheduler had to pick an order. [§§2.3–2.4.3, pp. 32–37](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=32)

This is why choosing a continuation can determine code size. Within Lawrence's direct CFG encoding, a shared statement with different required successors in different contexts needs separate copies. If each incoming path can put it last before a common continuation, one copy suffices. A **duplication-free PDG** admits a CFG in which each PDG node has one static occurrence. [§2.4.3, pp. 36–37](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=36)

| Phase in [the architecture on p. 33](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=33) | Choice made | Freedom retained |
| --- | --- | --- |
| Proceduralization, VSDG → PDG | Determine which tests govern the execution of each statement and how values pass through virtual registers. | Statements within a group can still admit several orders. |
| PDG sequentialization, PDG → duplication-free PDG | Resolve incompatible continuations, duplicating nodes where needed. Record the orderings required by sharing. | The scheduler may still choose among compatible orders. |
| Node scheduling, duplication-free PDG → CFG | Select an order, place computations and allocate physical registers. | For a fixed input the resulting CFG determines a path. |

The middle phase has a precise constraint. For each group there must be a topological order of its children such that the execution condition of each implies the next. In the normalized case with only group predecessors, the sets of parents must nest by inclusion along this order. A producer may need to execute early for dataflow and late for sharing. That conflict can force duplication even when the data dependences alone are acyclic. [§4.1, pp. 73–75](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=73)

## Two examples

[Figures 3.1–3.2 and Table 3.1, pp. 52–53](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=52) contrast two kinds of redundancy. Treat `A` as a stateless expression safe to speculate. A static copy occupies code space. A dynamic evaluation is one execution of a copy.

### Exclusive uses

Consider `if P then (if Q then B else A) else A`. An eager program can evaluate `A` before either test. A second program can place a separate copy at each use. No execution needs both copies.

Lawrence's third arrangement routes both paths needing `A` to a single computation that writes directly to the result register. A temporary followed by a different move on each path would give that computation two distinct continuations. Coalescing the destination registers removes the moves and permits the short circuit. Here the compiler can recover both a single static copy and evaluation only when needed. [Figures 4.1–4.3, pp. 74–75](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=74) and [§4.3.1, p. 82](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=82)

### Independent uses

Now let one predicate guard a use of `A` by `op₁` and another guard a use by `op₂`. Both results are needed. Figure 3.2 swaps the predicate names between the diagrams and the code printed beneath them. The counts below specialize Lawrence's table to two uses and hold under either naming.

| Uses demanded on this run | Eager, compute once before the tests | Duplicate at each use | Compute once on demand |
| --- | ---: | ---: | ---: |
| Neither | 1 | 0 | 0 |
| Exactly one | 1 | 1 | 1 |
| Both | 1 | 2 | 1 |

A naïve PDG that places the same statement under both independent predicates leaves ambiguous whether it runs once or twice when both hold. That ambiguity is forbidden in the PDG. [§2.3, p. 32](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=32), [Figure 2.8, p. 38](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=38) and [§3.2.1, pp. 54–55](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=54)

Lawrence computes **gating conditions** from paths of demand. The demand for `A` is the disjunction of the two uses. With **γ-ordering**, one predicate becomes dominant and the other test appears under each of its outcomes. Along one path the first use already needs `A`. Along the other, the second test decides whether to compute it. The resulting PDG still requires static duplication of `A` to implement the continuations, but the copies run on mutually exclusive paths. The output computes `A` at most once and only when needed. [§§3.3–3.4, pp. 59–67](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=59), [§3.5, pp. 70–72](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=70) and [Figure 4.5, pp. 75–76](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=75)

This result depends on creating program points that neither input CFG provides. It also depends on the objective. Lawrence first minimizes redundant evaluation, then static size. His algorithm approximates predicate relationships by treating `γ` choices independently and aims for one dynamic test per `γ`. Evaluation counts alone miss the cost of extra tests, lifetimes and spills. [§3.1, pp. 53–54](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=53) and [§4.4, pp. 87–90](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=87)

The general difficulty of minimizing static duplication is a separate question. For trees of predicates returning two values computed by disjoint subgraphs, Lawrence models conflicting sharing choices by bipartite vertex cover, including a weighted variant for different code sizes. He leaves the complexity of the general minimum-duplication problem open. [§4.2, pp. 75–82](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=75) and [§8.1, p. 162](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=162)

## Sharing

### Expressing a solution and finding it

[Figures 5.2–5.5, pp. 94–98](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=94) isolate a gap between what a representation can express and what a compiler is likely to discover. Two control paths assign different values, `X` and `Y`, to the same register `t`. Both continue to `r = op(t)`. A third path supplies `Z` directly and skips `op`.

The CFG and PDG can contain a single static `op`. The basic VSDG needs each operand to have a definite producer. The shared instruction here behaves like a function applied to distinct arguments at different sites. In Lawrence's examples a VSDG can express the answer by duplicating `op` or introducing an extra selection, but neither form directly records the original arrangement of one instruction with those incoming paths. An SSA φ at the join relies on control that already selected a predecessor. It does not by itself supply the predicate needed by a VSDG `γ`. [§5.1, pp. 94–97](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=94)

Even in a representation that admits the compact form, a compiler can miss it. Cross-jumping on a CFG can merge identical statements with the same successor. Success depends both on the statements appearing in the right positions and on the allocator having chosen matching registers. A PDG removes the accidental statement order, but distinct argument registers can still prevent the match. Lawrence considers coalescing operands as part of discovering the sharing opportunity. [§5.1.1, pp. 97–98](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=97)

### One computation tree, several partitions

Lawrence's **unshared VSDG** (u-VSDG) makes a separate occurrence for every use. Sharing partitions then identify which occurrences use one static instruction and which places use one register. He develops this construction first for stateless graphs. The same tree can carry different choices of sharing even with the same underlying dependences, subject to changes required by γ-ordering. [§§5.2–5.3.1, pp. 98–103](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=98)

| Kind | What permits sharing | Consequence for control |
| --- | --- | --- |
| Reuse-sharing | The occurrences compute the same value from the same past. | Compute once under a common control dependence, possibly speculatively. Keep the result live for its uses. |
| Tail-sharing | Mutually exclusive occurrences have a common future. | Several control paths can enter a shared instruction late. Incompatible orders among shared tails may still force static duplication. |

In [Figure 5.6, p. 100](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=100), the alternatives are `f(g(h(x)))` and `f(g′(h(x)))`. One early `h(x)` supplies either branch because both uses need the same value. A single late `f` takes whichever result arrives because both paths have the same continuation. Compared with placing all three operations inside each arm, sharing reduces six static operations to four. Each path still executes three, excluding the test and control transfers.

The two equivalence relations intersect only at identity and must commute. This lets Lawrence group occurrences first by past or first by future and obtain the same combined classes. Shared transitions also require corresponding operands and results to be shared. Sharing a test can force some work to a common ancestor, where speculatively executed computations must avoid competing writes to the same virtual register. Lawrence states this last check using the PDG produced and leaves an internal formulation open. [§§5.2–5.3, pp. 99–103](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=99)

### Where the source can help

[Figure 5.7, p. 104](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=104) has three possible result pairs, `(A, X)`, `(B, X)` and `(A, Y)`. The first path would like to share its final computation of `X` with the second path and its final computation of `A` with the third. Only one can be last. The two tail-sharing solutions each duplicate one assignment. Reuse-sharing computes both `A` and `X` before testing, sometimes wasting one. A mixed solution introduces explicit moves and changes which duplication decisions remain open.

In [§5.3.1, p. 103, footnote 9](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=103), Lawrence observes that one can ignore sharing partitions when assigning the underlying VSDG its trace semantics. He then suggests a use for recording such partitions anyway. They can retain short-circuit evaluation already present in source code. Rediscovering all possible shared tails amounts to a potentially expensive search for common code that can be factored out. This is a concrete case where information unnecessary for the result can matter to the compiler.

### Loops and a finite representation

The infinitely unfolded loop exposes sharing across iterations. Leaving the first iteration separate peels it. Sharing copies a fixed number of iterations apart gives an unrolling factor. Choosing two matching cuts through the regular unfolding specifies a repeating body and allows software pipelining. Even one static copy of an invariant operation can mean two different things. Tail-sharing can execute it each iteration, while reuse-sharing computes it once. [§5.4, Figures 5.8–5.10, pp. 105–108](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=105)

Full cloning can be exponential even for finite graphs. Lawrence's **Regionalized VSDG** (RVSDG) represents one node per reuse class. It records the chosen evaluation strategy through strict nets and conditional nets, keeps explicit tail-sharing and register coalescing, and names a loop header with an `iter` transition. Register moves expose the costs of incompatible placements. Well-formed coalescing requires a schedule with compatible lifetimes. [§5.5, pp. 106–115](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=106)

This changes the meaning of hierarchy. In the basic VSDG, flattening preserves the interpretation. In the RVSDG the containing net specifies control dependence, and a compound operation executes without interleaving its internal work with outside work. Choosing the regions already constrains the scheduler. [§2.7.2, p. 45](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=45) and [§§5.5.6–5.5.7, pp. 116–117](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=116)

## Scheduling

### How an early optimum can disappear

In [§4.4.4, p. 88](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=88), Lawrence argues for leaving lifetime decisions to a scheduler that sees actual register pressure. Shorter lifetimes may be immaterial when enough registers exist, and recomputation may cost less than storing and reloading. Chapter 6 then asks how much freedom that scheduler really has.

- **Choosing a dominant test changes liveness.** The results of the dominant region must survive the subsidiary work. Likewise, if two tails compete for the last position, the result of the earlier one must survive the later one. [§6.5, pp. 134–135](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=134)
- **Sharing changes the cost of recovery.** A shared region can make a reload cheap in code size. Cloning a computation into that same region can be impossible if some predecessors lack it. Raising work above a merge can require a copy in every predecessor. [§6.2.2, p. 129](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=129) and [§6.3.3, p. 131](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=131)
- **Commitments accumulate within a pass.** In Figures 6.5–6.6, a traversal interleaves two expression trees and commits to cuts that force a spill. Depth-first scheduling avoids it on the same graph. Interleaving can still hide latency when register pressure is low. [§6.4, pp. 132–134](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=132)

On [p. 132](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=132), Lawrence identifies a limit of looking only one move ahead. Moving either of two computations earlier can leave the number of live values unchanged, while moving both can reduce it. He suggests looking for subexpressions that share little with the rest of the graph to help choose a traversal. How to find and exploit such boundaries remains open.

There is also a semantic consequence. Introducing recomputation after deciding to reuse a result changes the traces of the regionalized program. A scheduler that clones or moves nodes across region boundaries can reopen a choice made by proceduralization. The simple account of each phase restricting its predecessor's traces no longer suffices. Some choices require changing the region tree itself. [§6.5, pp. 134–135](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=134)

### Lawrence's proposed interleaving

[§6.5.1, pp. 136–138](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=136) sketches an incremental alternative. Begin with extensive hash-consing and a provisional RVSDG with trivial branches, initially evaluating all nodes. Interleave several kinds of decisions until a unique CFG is specified.

| Decisions | Operations in the sketch |
| --- | --- |
| Evaluation | Clone a node, move work into a branch that alone consumes it, or speculate a stateless operation out of a branch. |
| Physical placement | Assign a register, coalesce compatible places, or carry a value through memory using a spill and reload. |
| Control and order | Add feasible tail-sharing, reroute values through a `γ`, or add a serializing edge. |

Figure 6.7 shows how rerouting followed by cloning and placement in branches can implement γ-ordering. This gives a repertoire of moves. The deterministic policy for choosing among them remains open. The advantage Lawrence calls potentially illusory on [p. 137](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=137) is the apparent ease of reaching an optimum for an isolated phase. Final machine code is the measure of success.

## Splitting

Splitting duplicates an operation across a selection so that each copy can exploit information specific to its branch. It exposes a difficulty at both boundaries of sequentialization.

**Before regionalization**, distributing an addition over a choice can expose a constant case. Conversely, selecting the operands and performing one addition after the join can reduce code size. Whether splitting adds a test on a path that would never have needed it depends on the eventual evaluation strategy. [§§7.1–7.3, pp. 139–145](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=139) and [Figure 7.7, p. 148](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=148)

**Before physical scheduling**, grouping several selections under a common predicate can force computations to execute together. In [Figure 7.6, p. 146](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=146), two regionalizations already constrain which work can be interleaved. A third duplicates an operation and gives the scheduler extra flexibility. Register pressure and latency can change the preferred regionalization.

Lawrence considers three ways to account for these interactions in [§7.3, pp. 144–145](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=144).

1. In a distributed VSDG, push ordinary computations through selections as far as possible. Sharing partitions can then express separate operations before the merge or a single operation after it. Footnote 2 uses traces of arithmetic operations here, omitting merges and conditional branches.
2. Let optimization look ahead by representing a prospective RVSDG or CFG within the VSDG.
3. Combine optimization and sequentialization so that each transformation can be applied when its consequences are visible.

The generated program can grow as the compiler specializes it. Preserving control structure bounds the resulting graph size quadratically in Lawrence's restricted splitting scheme, but can rule out smaller programs. More aggressive criteria can cause exponential growth. Finding a good order for tests selecting between just two answers already brings in Boolean minimization. In other cases, the best test to perform first depends on how often it succeeds. [§7.4, pp. 147–152](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=147) and [§7.5.3, p. 155](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=155)

## Conclusions

Lawrence favors reconstructing control flow. Keeping the original paths can force duplication of unrelated work. Estimating growth before later recombination can overstate the cost of splitting. His branch examples show that a compiler can recover efficient short circuits and create useful program points missing from the input. [§7.5.5, pp. 157–159](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=157) and [Chapter 8, pp. 161–162](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=161)

He also identifies **three distinct uses of prior information**.

- A sharing partition can record an existing source short circuit. [§5.3.1, p. 103, footnote 9](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=103)
- The original branch order, and possibly statement order, can guide a heuristic. Lawrence suggests selectively relaxing these constraints. [§7.5.5, p. 159](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=159)
- Profiles can distinguish alternatives whose relative cost depends on the workload. [§1.3, p. 12](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=12) and [§7.5.3, p. 155](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=155)

These observations support a limited conclusion. Removing an ordering constraint can expose a better program. Forgetting how an existing program achieved a useful sharing arrangement can also make the compiler do extra work. The thesis gives examples of both effects. It leaves their overall balance to quantitative evaluation.

[§8.1, pp. 162–163](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=162) leaves open general minimum duplication, heuristics for branch ordering, splitting and scheduling, closer integration of proceduralization with node scheduling, and comparative measurements of compilation time and generated code quality. The unresolved practical question is how often the compiler can exploit the alternatives its representation makes available, at what cost to the compiler, and with what benefit to the final program.
