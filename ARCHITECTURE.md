# Sonatina v2 · A compiler architecture for smart contract languages

**Architecture proposal.** The [project charter](CHARTER.md) sets the production goals and the criteria for adopting a construction. This document specifies the proposed IR, its semantic contracts and the [interfaces](#frontend-and-backend-interfaces) through which languages and targets will use it.

**Sonatina proposes an intrinsically verified intermediate language for exploring equivalent realizations of a program.** The frontend supplies a feasible realization. The optimizer constructs alternatives by changing how a computation is factored, shared and placed. Each alternative carries the evidence needed to use it in its context. A backend can make the cost of a choice visible while other realizations are still available.

**One program through the compiler.** The [runnable fragment](README.md#run-the-proof-of-concept) uses one [sequent term](Sonatina/Sequent/Syntax.lean#L49) throughout. Its constructors determine execution, verification evidence and a [binding tree](Sonatina/Sequent/Projection.lean#L198) that passes can inspect. A literal return is one primitive. A conditional connects a test to two such primitives by a cut. If both branches produce the same observable byte, the [optimizer](SonatinaExamples/Branch/Source.lean#L107) offers a single primitive in place of the whole conditional. The [backend](SonatinaExamples/Branch.lean#L46) prices the alternatives and emits code for the winner.

Each mathematical construction below answers a question about that same term. Consider two jumps that can share a continuation.

| Question | Mathematical role in the proposed IR | What the compiler constructs |
| --- | --- | --- |
| What syntax exposes both sides of a transfer? | [Sequent calculus, informed by Schuster et al.](docs/architecture/sequents.md) | A producer, a consumer and a cut retaining their connection. |
| Which jumps bind to which entry, and what remains open? | [Rouvoet's proof-relevant separation and co-contextual interfaces](docs/architecture/binding.md) | A witness of a particular composition of typed interfaces. Resource splits also carry evidence of the pieces supplied. |
| What must that entry do for each caller? | [Aberlé's dependent polynomial specifications](#one-implementation-for-many-callers) | A single body with a proof for each admitted call. The postcondition can depend on the precise ownership and entry evidence supplied. |
| How does control reach the body and what does the composite do? | [Kondyrev and Spivak's wiring in \(\mathrm{Int}(\mathrm{Poly}_\star)\)](#open-diagrams-and-their-interpretation) | A diagram routing both jumps to one entry, with an interpretation of the boxes and their connections. |

The proposed **dependent separation logic** is the language of evidence used to build and transform the IR. Its central operation is [factoring a realization](#factoring-a-realization). Removing a fragment leaves a context that says what can fill the hole and what the result must establish. Execution proceeds through the wiring. The requirements on a replacement travel back through the context. The central proof obligation is to show that these two accounts of composition agree.

**Checked scope.** Lean checks [dependent currying](Prelude/Separation.lean), [substitution inside a tree of label bindings](docs/architecture/substitution.md), [changing a shared entry](#changing-the-boundary-of-a-shared-entry) and [removing a private write](#two-writes-and-a-possible-halt). The [conditional return theorem](docs/architecture/verification.md#conditional-return-example) connects the parsed source to a bounded EVM opcode model. For a conditional that survives optimization, the backend can share or duplicate the return instructions. The full IR, execution of arbitrary wired bodies, and integration with external semantics remain proposals. [ROADMAP.md](ROADMAP.md) records the scope of each check.

## Open fragments inside a complete contract

Consider a balance check inside a transfer. The check takes an amount and an available balance. It has two exits. The enclosing function supplies the code for each exit, perhaps updating storage on one and reverting on the other. Studied in isolation, the check is **open** with respect to those continuations. Its interface says what it needs and what each exit supplies. Plugging it into the transfer fixes those continuations.

The same reasoning applies while compiling a whole contract. Even after every internal jump has a destination, execution can still depend on a caller, persistent state and other contracts. A closing experiment supplies the relevant environment as well. Resolving internal labels and specifying the external environment are separate obligations.

## What does sequentialization have to recover?

Consider `p && q` in a language with short-circuit evaluation. The source supplies a way to run it. Test `p`, go straight to the false continuation if it evaluates to false, and evaluate `q` otherwise. This tells the compiler where the work can be placed, which continuation can be shared, and when a value need never be computed. A different realization might evaluate both operands, or share the computation of `q` with another use. Its legality depends on what evaluating `q` can do. Its desirability depends on the other uses, the frequency of the two paths, and what must stay live across the test.

Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf), University of Cambridge Computer Laboratory, UCAM-CL-TR-705, 2007, identifies the tension. Normalization can defer several interacting decisions until sequentialization ([§1.7.1](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=18)). In [§5.3.1, footnote 9](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=103), he suggests recording source short-circuit evaluation in sharing partitions because discovering opportunities for tail sharing can be expensive. The [conclusion](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=162) makes the benefit of normalization conditional on the ability to select the best available output. The [sequentialization study](docs/vsdg-sequentialization.md) follows this argument through Lawrence's examples.

**Sonatina's hypothesis** is that retaining a feasible source realization and the means to refactor it can make better solutions affordable to find. This is an empirical claim. A richer representation also consumes space and can enlarge the search.

## Constructing a realization

**Proposed formation judgment.** Write \(\Gamma\vdash d:\mathrm{IR}(P,S)\) for a realization with typed boundary \(P\), dependent specification \(S\) over its interpreted interface and assumptions \(\Gamma\) about its surroundings. A realization is a finite presentation of one organization of a computation, with evidence that it satisfies its obligations under the stated assumptions. It records decisions about control, data, sharing and resources. A run is what happens on one input. The [sequent calculus](docs/architecture/sequents.md) gives the formation rules for a checked fragment and derives a compiler transformation from them.

For a primitive, the constructor needs an implementation and evidence that it fulfills its contract. To join two fragments, the constructor takes their terms, a binding witness, and evidence that each connected exit establishes the destination's precondition with the required resources. It must also establish the composite's postcondition on every exposed exit. A jump can remain open if its obligation is carried into the enclosing interface. Closing the term discharges the remaining assumptions against the actual environment.

This is what *intrinsic* means here. An accepted term already contains or determines the evidence required by its indices. The term retains the particular binding decisions that a later transformation or assembler needs. Code generation must distinguish evidence used to choose code from data available to the generated program. In Lean, witnesses in `Type` can have computational content. Their cost and any erasure require separate analysis.

### What the compiler retains

Three responsibilities organize the proposed compiler.

1. **Present a realization.** Retain the frontend's factorization into operations, wiring, shared subcomputations and continuations as a candidate.
2. **Justify alternatives.** Give a syntax of transformations and their applicability conditions. A witness connects particular terms at a common boundary. Keep enough structure to construct and revisit useful alternatives. A chronological log of optimization passes is unnecessary.
3. **Select and lower.** Compare realizable candidates under target constraints. Preserve the ability to revisit sharing and placement when stack layout, code size, or cost changes the ranking. Prove that the selected implementation realizes its specification at the target boundary.

A destructive operation has a direction in a run. A sound equation between presentations can be used in either direction. Reintroducing a write on the other side of an equation requires supplying its address, value and proof conditions. It does not undo a write on a running machine. Some implementation steps, such as a one-way refinement to a target, may have only a forward justification. They cannot be used as equations.

An observable obligation may fix an order without fixing an instruction number. For example, when an external call can observe a change of state, the call must see the required state on every path that reaches it. If a write can be absorbed by a later write under a proved contract, the first write need have no corresponding instruction at all. Duplication, elimination, speculation and exchange each require their own justification. An empty resource footprint alone cannot exclude an early stop.

## Frontend and backend interfaces

**Proposed API responsibilities.** The common language describes typed values, operations, control interfaces and the conditions under which fragments compose. Each integration supplies the meaning of its operations and its boundary with the environment.

| Participant | What it supplies | What it must establish |
| --- | --- | --- |
| Frontend | Source semantics, admissible inputs and environments, public observations, and a translation to an initial realization | The realization implements the source behavior under the stated representation of values, state and exits. |
| Optimizer | Typed transformations and their applicability conditions | Each selected alternative preserves the observations required by the enclosing program. |
| Backend | A target machine, representations of values and resources, calling conventions, fragment composition, layout and a cost model | The linked and encoded result realizes the selected program in related target environments. |

For example, a frontend must say what happens on arithmetic overflow. A backend may realize the required behavior with one instruction, a check and a branch, or a runtime operation. If the target cannot realize a required operation under the stated assumptions, the combination is unsupported. A new frontend should be able to introduce an operation with its semantics without first assigning it an EVM opcode.

Target constraints must be available during search. The EVM backend can report stack rearrangement and code size costs. A RISC-V backend could instead report register pressure, spills and branch layout costs. An operation such as contract storage access would need an explicit implementation by the target runtime. Portability of the interfaces does not by itself provide that runtime.

## Open diagrams and their interpretation

Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=19), arXiv:2509.05462v2, 2026, §§3.2–3.3, provide the proposed setting for wiring. An interface \(P=(p^-,p^+)\) has entry and exit polynomials. Their operad has operations

$$
\mathcal W(P_1,\ldots,P_n;Q)
=\mathrm{Int}(\mathrm{Poly}_\star)\left(\sum_i P_i,Q\right).
$$

A diagram connects inner boxes \(P_i\) to an enclosing box \(Q\). Its routing map has type

$$
q^-+\sum_i p_i^+ \longrightarrow q^+ + \sum_i p_i^- + 1.
$$

A polynomial \(p(X)=\sum_{i\in I}X^{D_i}\) describes a choice of control case \(i\) with one datum per element of \(D_i\). Kondyrev and Spivak call these positions and directions. In [`Prelude.Container`](Prelude/Container/Core.lean) they correspond to `Shape` and `Pos`, respectively. A box implementation may inspect data to choose an exit. Bare polynomial routing only acts according to its map of positions and directions. The extra summand represents partiality. A successful halt carrying state must have an explicit representation.

A context leaves one box open. Plugging a diagram there is operadic nesting ([equation 24](https://arxiv.org/pdf/2509.05462v2#page=21)). An algebra interprets the filled diagrams. For example, at a carrier \(X\) the [algebra of equation 27](https://arxiv.org/pdf/2509.05462v2#page=23) interprets a filler as a partial function \(p^-(X)\rightharpoonup p^+(X)\).

Three distinctions matter to the compiler.

- Different *terms* can present the same wiring map. Retain their factorization when it affects search or lowering.
- Different *wiring maps* can produce equal results under particular implementations and tests.
- Equal partial results alone can hide interactions before failure or divergence. An observer that distinguishes those interactions requires a richer semantics.

### From binding witnesses to wiring

[The binding specification](docs/architecture/binding.md) relates a join to its polynomial map and execution. Lean checks [reassociation of three open interfaces](docs/architecture/binding.md#generalization), preserving the destination of each jump and the origin of each public entry. A [structural pass](docs/architecture/substitution.md#how-a-structural-pass-reuses-verification) applies that rotation at any selected join and transports the enclosing verification for one returning interaction.

## Contextual equivalence

Fix an observation policy \(\Omega\) at the language boundary. A closing test \(t\) supplies an enclosing diagram, compatible implementations for its other boxes, an input, an environment and an initial resource decomposition. The assumptions \(\Gamma\) describe which tests are admitted. Examples include ownership of a cell, a guarantee about callbacks, or a contract on an outgoing continuation. Define admission independently of the equation being checked.

$$
\Gamma \models d \simeq_P e
\quad\Longleftrightarrow\quad
\forall t\in\mathrm{Tests}_\Gamma(P),\quad
\mathrm{Obs}_\Omega(t[d])=\mathrm{Obs}_\Omega(t[e]).
$$

The two sides face the **same test**. For a deterministic language the proposed observations include returned values or exit status, visible state, ordered public interactions and termination behavior. Divergent runs must account for their observable prefixes. Internal reductions, branch labels, and the number of private writes are visible only through their consequences at the boundary. The exact source and target policies remain to be specified.

A stronger context guarantee permits reuse of an equation proved under weaker guarantees. The more general rule concerns an enclosing fragment \(B\) with a hole of type \(P\) and outer interface \(Q\). Exhibit a map \(b\) sending every admitted outer test \(t\) to an admitted inner test, with

$$
\forall t,x,\quad \mathrm{Obs}_\Omega(t[B[x]])=\mathrm{Obs}_\Omega(b(t)[x]).
$$

Then \(\Gamma\models d\simeq_P e\) implies \(\Delta\models B[d]\simeq_Q B[e]\), where \(\Delta\) admits the outer tests. Apply the equation at \(b(t)\) and use the displayed identity twice. Taking \(B\) to be the identity gives restriction to a smaller family of tests.

[`Contextual.lean`](Sonatina/Core/Contextual.lean) checks these rules for abstract families of experiments. The caller supplies the map and its agreement proof. A compiler must discharge this obligation at every use of a conditional rewrite. An empty test family makes every equation vacuous. Applying a rule to a live program requires evidence that its actual closing tests are covered.

## Factoring a realization

Suppose a pass focuses on the destination of two jumps. Extracting the destination leaves a hole. The surrounding code still knows which paths reach the hole, which values they supply and where control goes on each exit. Those facts determine what a replacement can do. The compiler may want to revisit this choice when a backend discovers that sharing prolongs the lifetime of a value.

**Proposed operation.** Given a term \(d\) and a choice of subterm, return a context \(k\), the original filler \(x_0\), the binding and resource witnesses \(w\), and evidence that plugging \(x_0\) back into \(k\) with \(w\) reconstructs \(d\). Keep the presentation of the pieces. A diagram with several factorizations need not determine which one the frontend used.

[The binding fragment](docs/architecture/substitution.md#what-does-the-hole-accept) implements this operation at any typed occurrence. Its context retains both the visible label interface and the numbering of all leaf ports. General resource and execution obligations are described below.

### The boundary of a hole

Let \(P\) be the interface of the extracted fragment, \(Q\) the outer interface and \(R\) the sum of the other boxes. Write \(\mathcal C=\mathrm{Int}(\mathrm{Poly}_\star)\) for the compact category underlying the wiring operad. Its tensor \(+\) and dual \(P^\vee=(p^+,p^-)\) give the natural correspondence

$$
\mathcal C(R+P,Q)\cong\mathcal C(R,P^\vee+Q).
$$

This is currying in the compact category ([Kondyrev and Spivak, §2.2, equation 15](https://arxiv.org/pdf/2509.05462v2#page=12)). The missing box has type \(P\). The **context** has the internal hom as its interface

$$
P\multimap Q=P^\vee+Q=(p^++q^-,\,p^-+q^+).
$$

The context receives the outer entries and the exits of the missing box. It supplies the box's entries and the outer exits. This accounts for incoming paths as well as continuations. One hole in the syntax can be visited repeatedly during execution.

Let \(\phi:R+P\to Q\) be the original wiring and \(\widehat\phi\) its curried form. Given an execution algebra \(\mathcal A\) and an interpretation \(r\in\mathcal A(R)\), the context denotes \(\mathcal A(\widehat\phi)(r)\). Evaluation induces a function \(K:\mathcal A(P)\to\mathcal A(Q)\) on fillers. An arbitrary function of this type need not have a presentation by wiring.

### Pulling observations back through a context

**Checked for supplied plugging functions.** Let \(K:X\to Y\) plug an admitted filler into a fixed context and let \(\Delta\) be the tests on the resulting whole. Define the tests at the hole by running the outer experiment on the assembled program.

$$
\mathrm{Tests}_{K^*\Delta}=\mathrm{Tests}_\Delta,\qquad
\mathrm{Obs}_{K^*\Delta}(t,x)=\mathrm{Obs}_\Delta(t,K(x)).
$$

For nested contexts, assembly and the induced requirements compose in opposite orders.

```text
fillers        X ───── K ────► Y ───── B ────► Z       wholes
tests    K*(B*Δ) ◄──── K* ─── B*Δ ◄─── B* ─── Δ
```

$$
(B\circ K)^*\Delta=K^*(B^*\Delta),\qquad
x\simeq_{K^*\Delta}x'\ \Longleftrightarrow\ K(x)\simeq_\Delta K(x').
$$

The [pullback checks](Sonatina/Checks/Hole.lean) verify these laws for [`Tests.pull`](Sonatina/Core/Contextual.lean) by computation. Given \(K(x_0)=d\), [`Factor.refill` and `Factor.necessary`](Sonatina/Core/Hole.lean) give the exact criterion for a replacement at this boundary

$$
x_0\simeq_{K^*\Delta}x\ \Longleftrightarrow\ d\simeq_\Delta K(x).
$$

The semantics can retain the entire surrounding program inside each test. The algorithmic problem is to derive a smaller specification that suffices for the intended transformations. A stronger local specification may be cheaper to check and may exclude good candidates. The [admissibility rule](#contextual-equivalence) explains how to justify one such approximation. If the context changes, its old specification needs a new justification.

### Dependent separation at the hole

There are two dependencies to express. The context determines the type of a suitable filler. The proof about the assembled term depends on which filler was supplied and how it was connected.

**Conjunction.** A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), PhD dissertation, TU Delft, 2021, p. 96, Figure 4.8, pairs a command with a continuation whose type depends on the command. Apply the same construction to a context \(k:L(r)\) and a filler \(x:U_k(s)\). Here \(r,s,t\) range over a proof-relevant separation algebra. A witness \(w:\mathrm{Sep}(r,s,t)\) records a particular composition.

$$
\mathrm{Conj}(L,U)(t)=
\sum_{r,s}\sum_{k:L(r)}\sum_{w:\mathrm{Sep}(r,s,t)} U_k(s).
$$

Write \(z=\langle k,w,x\rangle\) with the two pieces \(r,s\) implicit. For instance, a context supplying a bit can demand a body that accepts a bit. A context supplying only unit demands a different type of body. The order of dependency matters even when the underlying resources commute.

**Implication.** In [§4.2](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=16), Rouvoet, Krebbers and Visser give a separating implication that takes a split and evidence for the added resource. Following [Aberlé's use of admission witnesses in postconditions](https://arxiv.org/pdf/2604.01303v1#page=8), Sonatina lets the conclusion \(D(t,z)\) depend on the entire conjunction. For fixed \(k:L(r)\) define

$$
\mathrm{DWand}(D,k)=
\prod_{s,t}\prod_{w:\mathrm{Sep}(r,s,t)}\prod_{x:U_k(s)}
D(t,\langle k,w,x\rangle).
$$

If \(U_k=U\) and \(D(t,z)=V(t)\), this reduces to the ordinary separating implication \((U\mathbin{-\!*}V)(r)\). In the dependent case, currying converts an operation on a complete decomposition into an operation awaiting the missing part.

$$
\left(\prod_t\prod_{z:\mathrm{Conj}(L,U)(t)}D(t,z)\right)
\quad\rightleftarrows\quad
\left(\prod_r\prod_{k:L(r)}\mathrm{DWand}(D,k)\right).
$$

[`PRSA.Conj` and `PRSA.DWand`](Prelude/Separation.lean) check both round trips pointwise. The [two-cell check](PreludeTests/Separation.lean) uses the first witness to determine the required value of the second cell, then reconstructs the pair using the split. The interface algebra of label bindings and the runtime algebra of heap ownership have different witnesses. A proof about one does not discharge the obligations of the other.

### What a verified context must establish

An ordinary wand returning a program of type \(V(t)\) may ignore its argument whenever the context can supply an inhabitant on its own. For a replacement the conclusion must concern the actual assembly. Fix a source \(d\) and outer tests \(\Delta\). Let \(\mathrm{Fits}(t,z)\) specify admissible bindings and the local requirements for plugging, independently of the desired equation. Choose

$$
D(t,z)=
\prod_{a:\mathrm{Fits}(t,z)}
\left(d\simeq_\Delta\mathrm{plug}(t,z,a)\right).
$$

**Checked syntax for one join.** An [`Assembly`](Sonatina/Core/Hole.lean) specifies the types of contexts, fillers and admission evidence. A term stores the entire decomposition

$$
\mathrm{Term}(t)=\sum_{z:\mathrm{Conj}(L,U)(t)}\mathrm{Fits}(t,z).
$$

Fixing \(k\) and \(w\) gives the type of choices \(\sum_{x:U_k(s)}\mathrm{Fits}(t,\langle k,w,x\rangle)\). The constructor `insert` takes a choice and builds the term with exactly those pieces. It is the \(K\) used to pull back tests. Applying `focus` to a term gives the stored choice and a proof of reconstruction at its own binding. Conversely, [`focusInsert`](Sonatina/Checks/Hole.lean) recovers the choice supplied to `insert`, including its admission witness. Neither direction requires proof irrelevance for binding evidence.

`Certifies` takes a goal indexed by the assembled term. With the goal above it is a dependent wand that justifies **every** admitted assembly with \(k\). A pass producing one candidate needs evidence only for that assembly. In the [heap example](#how-to-prove-an-equation-locally) the goal also records which frame must survive execution.

**Proposed correspondence.** The full IR must give `plug` by construction on syntax. Its result must already satisfy the outer resource and behavioral specification. Projecting this construction to execution must agree with evaluation of the curried wiring. Concretely, at a fixed admissible binding, let \(k_w\) be the interpreted context and \(X\) the type of admitted choices above. The required square is

```text
          verified assembly
    X ───────── insert ─────────► IR(Q)
    │                              │
    │ interpret filler             │ interpret whole
    ▼                              ▼
   A(P) ───── evaluate k_w ─────► A(Q)
```

The top row must use the supplied term and binding. The bottom row must implement the same connections. This compatibility, including its behavior under nesting, is the proposed link between the two currying operations.

**Checked consequence.** Given the pointwise commutation of this square, [`Tests.pullSquare`](Sonatina/Core/Contextual.lean) constructs the map of closing tests that lifts a comparison of interpreted fillers to one of assembled terms. The [two-exit check](Sonatina/Checks/Hole.lean) instantiates it for a small syntax. For [nested label bindings](docs/architecture/substitution.md#interpreting-a-refill), `Context.plugEval` proves the square for destination assignments and `Context.admissible` derives the test map. Execution of the bodies with their own effects and resources still needs an independent interpretation theorem.

## What the continuation can distinguish

For a total deterministic continuation \(T\) ending in observations, its kernel is the relation

$$
y \sim_T y' \quad\Longleftrightarrow\quad T(y)=T(y').
$$

For a box \(k\) followed by \(T\), the required relation at entry is the inverse image of this relation under the two copies of \(k\).

$$
\ker(T\circ k)=(k\times k)^{-1}(\ker T).
$$

For two different boxes \(f,g\), the analogous obligation on related inputs is \(T(f(x))=T(g(x'))\). If the continuations themselves differ, compare \(T_L(f(x))\) with \(T_R(g(x'))\) under the same outer observer. A whole family of permitted continuations imposes all their obligations together.

[Exchanging two re-exported entries](docs/architecture/substitution.md#when-can-a-pass-exchange-two-entries) gives a checked instance. The surrounding continuation determines precisely which distinction between the two replies the compiler may discard.

In particular, let \(T=[T_0,T_1]\) consume the sum of two exits. An output on exit 0 and an output on exit 1 are related precisely when \(T_0(y)=T_1(y')\). Neither exit has to be unreachable. The two continuations can perform different work. This rule concerns **internal** routing. A public distinction remains binding.

### Two writes and a possible halt

**Checked model.** Let \(X=R\times A\) consist of the rest of the state and a distinguished private cell. Use a box with the shape of \((y,y+y)\), where \(y(X)=X\). In this model \(k:X\to X+X\) is total. Only the final state and the externally reported exit are observable. Writes cannot fail. There are no costs, callbacks or intermediate observations.

```text
           write a := u                 skip
                 │                        │
                 ▼                        ▼
                 k                        k
            ╱         ╲              ╱         ╲
        continue      halt       continue      halt
           │            │           │            │
      write a := v      │      write a := v      │
           │            │           │            │
         return        stop       return        stop
```

The continuation \(T_v\) on the left exit overwrites the cell with \(v\) and returns the state. On the right exit it reports a successful halt with the state unchanged. Its kernel gives the following obligations.

| Outputs of the two calls to \(k\) | What must agree |
| --- | --- |
| Both continue | The rest of the state. The cell may differ. |
| Both halt | The entire state, including the cell. |
| One continues and one halts | Impossible to relate while the two tags are public. |

Suppose \(P(r)\) admits a rest \(r\) independently of the initial cell. For fixed \(u,k,T\), removing the first write is valid **if and only if**

$$
\forall r,\ P(r)\Rightarrow
\forall a,b,\quad T(k(r,a))=T(k(r,b)).
$$

Sufficiency follows by setting \(a=u\) and \(b\) to the initial value. For necessity, compare both initial values through the common state \((r,u)\) produced by the first write. This argument uses the availability of both inputs. If admission depends on the initial cell, the general criterion compares only the pairs actually produced by the two prefixes. [`Store.erase` and `Store.necessary`](Sonatina/Checks/Store.lean) check both directions for arbitrary total \(k\) and \(T\) in the stated model.

A box that immediately halts never inspects the cell, yet it can expose the first write. Conversely, a box can inspect the cell and still satisfy the contract. The continuation decides which differences matter.

### When the two realizations take different exits

Let the cell be Boolean, write `true` first, and let \(k\) continue on `true` and take the other exit on `false`. The continuing branch writes `false`. The other branch passes the state along unchanged.

| Initial cell | With first write | Without first write |
| --- | --- | --- |
| `false` | Continue, then produce `false` | Take the other exit with `false` |
| `true` | Continue, then produce `false` | Continue, then produce `false` |

Both enclosing programs report the same type of observation, a public exit tag and a final state. One forwards the box's tag to the outside. The first row then refutes the rewrite. The other sends both internal exits to a common normal return. Both rows now agree. Requiring agreement at every intermediate control position would reject this valid transformation.

[`Checks/Contextual.lean`](Sonatina/Checks/Contextual.lean) supplies the distinguishing inputs, the positive proof, a use inside another context and a path that inserts and then removes the write. `cannotExpose` refutes the existence of an admissible test map licensing reuse of the proof when the exits become public.

**Refilling a fixed hole.** The syntax in [`Checks/Hole.lean`](Sonatina/Checks/Hole.lean) records the initial plan and how the context reports the branch's exits. `Assembly.focus` extracts the plan and proves reconstruction for every such term. `filledPlan` checks that the rebuilt term contains the chosen plan, even when the observer cannot distinguish it. `square` checks that running that term agrees with supplying the plan's state transformation to the interpreted context.

In the joined context, `Write.anyPlan` uses this square to construct a dependent wand accepting every plan. Writing either Boolean or skipping the write gives the same public result. When the continuation exposes the tags, the type of plans is unchanged, yet `Write.exposed` rules out `skip`. Both contexts admit all three plans for assembly. Their tests distinguish different behaviors.

## How to prove an equation locally

Testing all closing programs is a semantic definition. The proposed proof language uses relational dependent specifications and separation to justify equations from local facts.

C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303#page=8), arXiv:2604.01303, 2026, §5, lets a postcondition depend on the witness of its precondition. [Appendix A.2](https://arxiv.org/pdf/2604.01303#page=17) motivates relational specifications. A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §4.4, supplies proof-relevant separation. Sonatina combines these ideas on pairs of runs.

For functions \(f,g:X\to Y\), the checked specification has a precondition \(C(x,x')\) and a postcondition \(D(x,x',c,y,y')\). A verification supplies

$$
\prod_{x,x':X}\prod_{c:C(x,x')} D(x,x',c,f(x),g(x')).
$$

The [paired interface](Sonatina/Analysis/Paired.lean) encodes this as a [dependent polynomial](Prelude/Container/Section.lean). A precondition witness may name a split into an owned region and a frame. The postcondition can require recomposition with **that same frame**. Preserving a frame in each run alone says nothing about whether the two results or control decisions agree. The postcondition must establish the required relation between them.

In [`Store.updateEvidence`](Sonatina/Checks/Store.lean), the rest of the state is a heap. A witness of \((j\mapsto w) * F\) exhibits a heap owning \(j\), a frame satisfying \(F\), and their split. The box writes a new value at \(j\). Given ownership, the [heap law](Sonatina/Resources/HeapMachine.lean) guarantees that the write succeeds. The [split law](Sonatina/Resources/StateSeparation.lean) reconstructs the result with precisely the same frame. Both runs continue with a common updated heap and their respective private cells. `framedContract` converts that fact into the kernel obligation for \(T_v\).

[`Framed.uniform`](Sonatina/Checks/Hole.lean) uses this law in a dependent wand. The context owns the heap key it updates. The filler supplies a plan for the separate private value and evidence for a second heap key in the frame. The conclusion names the frame from that very split. `Framed.skipped` uses the two resulting executions to certify a refill. `Framed.missingFrame` rules out filling the hole with the empty frame. If the context itself lacks its key, the box can take the early exit and expose the private value, as [`missingKeyDistinguishes`](Sonatina/Checks/Contextual.lean) shows.

### The role of cells

Kondyrev and Spivak's [Theorem 4.1](https://arxiv.org/pdf/2509.05462v2#page=27) makes the double category locally discrete. With identity tight legs a cell forces equality of the loose maps. Arbitrary contextual equations between distinct wiring maps therefore require more structure.

For resource-sensitive lenses, the [reindexing study](docs/notes/reindexing.md) specializes the cell equation to total positive interfaces. It checks how admission and postcondition evidence travel along the same comparison as the program, and when those comparisons paste.

After interpretation, form a carrier \(I\) of paired inputs with their precondition witnesses. Form \(J\) of entries together with paired outputs and their dependent evidence. Project each carrier to the corresponding input or output of either run. A joint calculation \(h\) preserves the entry and makes both squares commute.

```text
       X ───── f ─────► Y
       ▲                ▲
    π₁ │                │ π₁
       I ───── h ─────► J
    π₂ │                │ π₂
       ▼                ▼
       X ───── g ─────► Y
```

For total functions these squares can be read in \(\mathrm{Int}(\mathrm{Set}_\star)\) by sending a carrier \(X\) to \((0,X)\) and using the projections as the positive components of the tight legs. [`makeLift` and `Lift.evidence`](Sonatina/Analysis/Paired.lean) check the passage in both directions between dependent evidence and the projected joint calculation. The Lean encoding indexes the result by its entry. It checks the functions and projection equations, without formalizing the double category.

The relation on outputs must imply agreement for the admitted continuations. The commuting squares by themselves carry no such guarantee. [Aberlé's Theorem 5.3](https://arxiv.org/pdf/2604.01303v1#page=9) describes verification over a category of interfaces with Kleisli composition for the free monad. His symbol \(\mathrm{Int}\) in [§7](https://arxiv.org/pdf/2604.01303v1#page=11) denotes that category. Kondyrev and Spivak apply the \(\mathrm{Int}\) construction to a traced category. Transferring the verification method to their wiring operad requires a construction and a proof.

## One implementation for many callers

Consider a set \(I\) of jump sites with a common payload \(p\). Choosing destinations gives a map \(q:I\to J\). The wiring sends each copy of \(p\) to the copy indexed by \(q(i)\), carrying the data unchanged. When two sites share a destination this is the control merge \(\nabla_p:p+p\to p\) of [Kondyrev and Spivak, Proposition 3.10 and Remark 3.11](https://arxiv.org/pdf/2509.05462v2#page=23). What must a body at that destination prove?

### Combining obligations

**Checked model.** Fix one interpreted call interface \(C\) with input \(x\) and possible responses \(y:C(x)\). A body \(h\) gives a response \(h(x)\) for every input. The polynomial of slots \(p\) describes the data on the wire. The call interface \(C\) describes what a body does with its input. The model takes these separately.

Site \(i\) offers a precondition \(A_i(x)\) and requires \(D_i(x,a,y)\) for the particular witness \(a:A_i(x)\). Form a specification at \(j\) by taking a dependent sum over the incoming sites.

$$
A^q_j(x)=\sum_{i:I}(q(i)=j)\times A_i(x),\qquad
D^q_j(x,(i,e,a),y)=D_i(x,a,y).
$$

One call supplies one summand. Its evidence identifies the obligation to discharge on that call. **Sharing a destination gives no right to duplicate an owned resource.** If each site supplies a split with the same frame predicate \(F\), framing the combined specification and combining the framed specifications give maps in both directions. [`frameIn` and `frameOut`](Sonatina/Analysis/Sharing.lean) preserve the actual pieces, split and frame witness and compose to the identity pointwise. The [frame rule](Prelude/Container/Frame.lean) requires recomposition with that frame on return. On a stop the specification only sees the stop payload.

There is no extra site argument to \(h\). The incoming index belongs to the proof of admission. A sum of *call interfaces* would let the implementation branch on the index. Passing an executable tag is a separate realization with a changed data interface and its own cost.

The maps of specifications explain how this rule composes. A [`DepPoly.Map`](Prelude/Container/Section.lean) from \(S\) to \(T\) sends an \(S\) admission forward to a \(T\) admission, then turns a \(T\) postcondition witness at the actual response back into an \(S\) witness. A block verified against \(T\) can thus serve \(S\). For one destination, giving a map from the combined specification to \(T\) amounts to giving one such map per site. [`copair` and `restrict`](Sonatina/Analysis/Sharing.lean) check both round trips pointwise.

### A morphism between realizations

**Checked for one visit.** At fixed sites, a layout \(d=(J,q,h)\) assigns each site a label and each label a total body. A test chooses \(i,x,a:A_i(x)\) and observes the response using \(T_i(x,-)\). An [`Arrow`](Sonatina/Analysis/Sharing.lean) to \(d'=(J',q',h')\) consists of a map \(m:J\to J'\) and witnesses of both conditions

$$
\begin{aligned}
m(q(i)) &= q'(i) &&\text{for every site }i,\\
T_i(x,h_{q(i)}(x)) &= T_i(x,h'_{q'(i)}(x)) &&\text{for every admitted }(i,x,a).
\end{aligned}
$$

The first condition implies commutation of the polynomial routes on all payloads (`Arrow.wire`). It has the form of a [cell](#the-role-of-cells) on the positive objects \((0,\sum_I p)\) and \((0,\sum_J p)\) with the identity on the sites and the induced relabeling on the destinations. The Lean check is pointwise on payloads.

The second condition adds a semantic requirement to that square. Take \(D_i(x,a,y)\) to be equality between the original observation and \(T_i(x,y)\). For a common destination, `sound` and `complete` convert between evidence for this specification and agreement on exactly these tests. For arbitrary \(m\), `regroup` constructs the arrow from evidence at each new label. Label types alone establish neither behavioral agreement nor admissibility in a larger program.

These arrows have identity and composition operations. Their structural component is directed. After merging two distinct labels there is no function sending the single new label back to both old labels as required by the routing equation. [`noSplit`](Sonatina/Checks/Sharing.lean) checks this obstruction. The observational equality remains symmetric. A search can revisit the two-body realization by retaining it, or by constructing a duplication with its own evidence. This accounts for one class of transformations. More general changes of factorization can change the set of sites itself.

### Computing a sharing decision

Let \(V_i(h)\) mean that body \(h\) discharges the obligation at site \(i\). Separate implementations give the left type below. To share a destination the algorithm must construct a value of the right type.

$$
\prod_{i:I}\sum_{h:\mathrm{Code}} V_i(h)
\qquad\qquad
\sum_{h:\mathrm{Code}}\prod_{i:I} V_i(h)
$$

Even testing every **pair** of sites can miss this distinction. Suppose each body receives only unit and returns one of three values. Each closing test knows which site it called and asks whether the result equals that site's tag. The source always makes that test false.

| Site | Source result | Results preserving its observation |
| --- | --- | --- |
| A | B | B, C |
| B | C | A, C |
| C | A | A, B |

A and B can share a body returning C. B and C can share A. C and A can share B. For all three together, whatever the common body returns, the site named by that result observes a change.

[`select`](Sonatina/Analysis/Sharing.lean) takes a finite list of code candidates and a decision procedure for their specifications. It returns a `Block` containing code and evidence, together with its membership in the list, or a refutation for that list. `Block.mergeArrow` converts a successful choice under the observational specification into a certified transformation. The [executable checks](Sonatina/Checks/Sharing.lean) compute all three pair choices. `firstStep` uses the selected code to merge A and B while leaving C alone. `noSecondStep` rules out a further merge with C for **any** total body at this interface, by composing the hypothetical second step with the first.

This constrains the implementation of a pass. Keep the obligations of the whole group or a proved sufficient summary. Pairwise compatibility cannot justify coalescing a connected component. A successful first merge also need not commit the search to that partition. A different grouping may be cheaper to lower.

### Changing the boundary of a shared entry

The impossibility proof depends on the callee receiving only unit. Change the surrounding code to supply a Boolean. A and B send `false` and C sends `true`. A single body can now return C on `false` and A on `true`.

| Site | Source result | Bit supplied | New result | Public test before and after |
| --- | --- | --- | --- | --- |
| A | B | `false` | C | `false` |
| B | C | `false` | C | `false` |
| C | A | `true` | A | `false` |

The first row matters. The new result differs from the original, and both pass the same closing test. [`Transfer.noUnit` and `Transfer.oneBit`](Sonatina/Checks/Hole.lean) check the impossibility and the construction under one family of outer tests. The filler type depends on the context. The bit is actual data computed at the call site. Charging for its construction, transport and use could make separate bodies preferable.

Both hole examples use the unit resource algebra to isolate the effect of the context. The check with a bit concerns interpreted functions. It establishes no implementation by a particular wiring or instruction sequence.

## Deriving dependence and searching for realizations

**Proposed calculus.** Write \(\Gamma\vdash d\leftrightarrow_P e\) for a derivation built from typed generators, symmetry, composition and admissible plugging. Give each generator a semantic soundness proof. The goal is

$$
\Gamma\vdash d\leftrightarrow_P e
\quad\Longrightarrow\quad
\Gamma\models d\simeq_P e.
$$

Keep three families distinct. Starting at a source term \(d\), the search visits a subset of the terms reachable by certified derivations. Soundness places that reachable family inside the semantic equivalence class. [`soundPath`](Sonatina/Core/Contextual.lean) proves the finite path step given sound generators for a fixed family of tests. No completeness or global optimality result is assumed.

**Proposed type of an optimization pass.** Fix the public contract and let \(R=\mathrm{IR}_\Gamma(P,S)\). A pass that preserves it can have type

$$
\prod_{d:R}\mathrm{Search}\left(\sum_{e:R}\mathrm{Cert}_\Gamma(d,e)\right).
$$

Here \(\mathrm{Cert}\) is a derivation of the equation above. Membership in \(R\) and the certificate answer different questions. A contract requiring a Boolean return admits both constant `true` and constant `false`. They still differ for a caller that observes the bit. In the sharing example we deliberately chose a postcondition strong enough to *derive* the certificate from membership.

**Two operations on a factorization.** A pass starts with a decomposition \(K(x_0)=d\) and the induced requirements \(K^*\Delta\).

1. **Refill** the fixed hole with \(x:X\). Prove \(x_0\simeq_{K^*\Delta}x\), for instance by a local specification and the [map of closing tests](#contextual-equivalence). The [private-write example](#when-the-two-realizations-take-different-exits) uses this rule.
2. **Refactor** both sides of the boundary. Choose \(K':X'\to Y\) and \(x':X'\). The direct obligation is \(K(x_0)\simeq_\Delta K'(x')\). The inner types may differ, as in the [one-bit example](#changing-the-boundary-of-a-shared-entry). [`Factor.refactor`](Sonatina/Core/Hole.lean) transports this evidence to the original \(d\). Discovering the new interface and proving the comparison are work for the pass.

For a change of interface, the proposed use of [double-category cells](#the-role-of-cells) is to check that the new routing commutes with a specified change of boundary. A transformation must also establish its effect on the admitted observations. The compiler may retain both factorizations, their bindings and their respective local specifications while it compares costs. This allows it to revisit a decision without recovering the alternatives from a single sequentialization.

Search may use heuristics to propose raw code. Only a checked candidate can enter the verified family. A bounded search that runs out of time can retain the input term. The finite selector's negative result depends on an exact checker and a specified pool. The general optimizer needs no decision procedure for contextual equivalence.

A dependence is meaningful relative to a specified family. For two identified public actions that must both occur, ask whether every admissible realization orders one before the other. A verified counterexample discharges that purported ordering. Finding the same order in every candidate visited so far only describes the search. When a transformation merges, duplicates or eliminates internal work, state the invariant in terms of required observations and their correspondence across runs. Source node identity need not survive.

The proposed optimizer should compare whole candidates when local decisions interact. Sharing a suffix can save bytes while extending the lifetime of a value across a branch. Duplicating the suffix may then avoid a spill. Keep both factorizations available until their costs can be compared under the same constraints. For the short-circuit example, measure whether retaining the source factorization changes the best result found under a fixed search budget. Count the time and space spent retaining and checking it.

### Choosing between certified realizations

**Checked finite choice.** [`Candidate Δ d`](Sonatina/Core/Choice.lean) pairs a whole term \(e\) with a proof of \(d\simeq_\Delta e\). The caller can keep the same list of candidates and change the cost function. `Candidate.choose` includes \(d\) in the comparison and returns a candidate, its position in that augmented list and a proof that its cost is at most every cost in the list. An empty list or a tie for cheapest with \(d\) retains \(d\). This bound says nothing about realizations outside the list. Generating useful alternatives remains a separate problem.

The [EVM check](Backend/Evm/Checks/Alternatives.lean) imports the two public libraries and constructs a hole immediately before a suffix that stores and returns one word. A filling must finish within eight machine steps with a fixed word, a fixed gas bound and unchanged storage for every calldata and storage input. The stack and memory start empty. The reference program returns \(2^{256}-1\). The observer sees completion, returned words and storage. The scores come from the encoder and the bounded machine.

| Filler | Encoded bytes including suffix | Model gas bound | Result |
| --- | ---: | ---: | --- |
| Push the 32-byte literal | 39 | 16 | Source, selected for gas |
| Push 1, push 0, subtract | 10 | 21 | Certified refill, selected for size |
| Push 0 | 7 | 15 | Admitted by the one-word contract, rejected by the result observer |

Changing the observer changes the proof obligation. `gasVisible` distinguishes the first two programs when the bound is visible. `sixSteps` distinguishes them at a smaller step limit. A step limit counts opcodes. The model reports a gas bound separately and does not enforce a transaction gas budget. These checks concern two already supplied opcode sequences. Verified lowering and the effect of retaining a source factorization on search quality still require separate experiments.

## Intrinsically typed co-contextual bytecode

**Planned backend representation.** The [binding calculus](#from-binding-witnesses-to-wiring) applies again when the compiler represents logical entries as machine code. In [Rouvoet, Krebbers and Visser, §5](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=20), an indexed sequence of code points (`IStar`) tracks stack types at the boundaries. Constructors enforce instruction typing. Each fragment describes its own label obligations, so it can be built before the surrounding bindings and instruction addresses are known. See also [Rouvoet's dissertation](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), ch. 5.

**The choice of binding is part of the realization.** Suppose two branches each jump to a suffix expecting the same stack layout. One candidate has two copies of the suffix. Another routes both jumps to one copy. In the second candidate, composition can contract the two imports into one requirement. The stack types alone cannot tell the assembler which choice was made. Rouvoet and colleagues [compute addresses using the binding witnesses](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=15). Sonatina must retain that information until it has been translated into concrete destinations.

Three obligations connect this representation to the optimizer.

1. **Behavior.** Justify sharing the suffix under the relevant continuation contracts. Two blocks that respectively update a balance and revert could accept the same stack. Type compatibility alone cannot justify exchanging them.
2. **Entry conditions.** Map logical values and exits to target locations and control transfers. Each incoming path must supply the intended values in the required locations, with any necessary rearrangement included in the cost. An exit could become a jump, fall through to the next instruction, or terminate execution. There is no fixed one-to-one correspondence between diagram ports and labels.
3. **Assembly.** For a first EVM fragment with statically bound jumps, close the internal label interface and resolve each binding after layout. Check that the encoded destination fits its immediate, lands at the intended `JUMPDEST`, and receives the promised stack after the branch consumes its operands. The existing [opcode and offset model](Backend/Evm/EvmCode.lean) and [machine](Backend/Evm/EvmMachine.lean) supply the concrete side of this proposed proof.

The reusable idea is an interface of typed control transfers with explicit binding evidence. The EVM instance uses stack layouts. A register target could use requirements on live registers and spill locations at block entry. Each target must justify its own instruction typing and encoding.

## Obligations beyond the checked fragment

**Feedback and interaction.** A body may revisit the same hole, call the environment, fail, or run forever. A proof must reestablish its resource and continuation assumptions on every re-entry. It must account for public events before every exit and on infinite runs. A relation preserved for each pair of completed iterations does not exclude one side taking infinitely many silent steps. The general logic needs an argument about progress and divergence as well as a rule for composing diagrams with feedback. [`Prelude.Loop`](Prelude/Relation.lean) supplies evidence of finite runs. [`Machine`](Prelude/Container/Runtime.lean) models calls with a chosen stop payload. Only information represented in that payload survives a stop in this model.

**EVM realization.** [The local opcode machine](Backend/Evm/EvmMachine.lean) models a subset of opcodes, word-aligned memory, finite runs and an accumulated gas estimate. Sonatina's planned EVM backend must justify its lowering and encoding against [EVMLean](CITATIONS.md#pinned-lean-dependencies). The private-cell theorem grants no general permission to remove an `SSTORE`. A target proof must consider write permissions ([EIP-214](https://eips.ethereum.org/EIPS/eip-214)), remaining gas and refunds ([EIP-2200](https://eips.ethereum.org/EIPS/eip-2200)), and the access set ([EIP-2929](https://eips.ethereum.org/EIPS/eip-2929)). It must also account for calls that can inspect the intermediate state and the rollback policy on failure.

Fix the admissible budgets and observer before ranking candidates. If an allowed context observes gas or can turn a cost difference into a different outcome, the proof must address that difference. An adequate-budget result needs explicit hypotheses covering both runs and a justification that remaining resource differences cannot influence later observations. Search can minimize cost only within the contract it proves.
