# Sonatina compiler architecture

The [core design brief](CHARTER.md#core-design-brief) sets the direction. **Sonatina has one intermediate language.** Start with [the seven sequent rules](docs/architecture/sequents.md#judgments-and-rules) to see how to construct a term. Read [verification](docs/architecture/verification.md) to see what licenses a change to it. The [roadmap](ROADMAP.md) records what Lean checks and which obligations remain.

## Constructing a realization

A **realization** is a finite organization of a computation together with evidence that it implements a program under stated assumptions. For example, these two terms have the same type and the same free occurrences.

```text
⟨(x,y) | κ⟩             ⟨(y,x) | κ⟩
```

In both cases the [context](Sonatina/Sequent.lean#L32) contains two values of type A and a continuation for a pair. The [split at the pair](docs/architecture/sequents.md#how-a-split-routes-occurrences) determines which occurrence supplies each field. The interpreter follows the split to distribute the environment. Substitution follows it to distribute replacements. These decisions are available to an optimizer directly from the syntax.

Formation checks types, binding and linear use. To establish that either term implements a program, we must also say what the caller can supply and what it can observe. For the pure fragment a [dependent specification](docs/architecture/sequents.md#execution-and-verification) relates an environment, its admission evidence and the answer. Deriving behavioral evidence compositionally from each formation rule is an open problem.

## What does sequentialization have to recover?

Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf), University of Cambridge Computer Laboratory, UCAM-CL-TR-705 (2007), §§1.7–1.7.1, §5.3.1 n. 9 and ch. 8, describes a tradeoff. Leaving control order open can expose better schedules. Reconstructing a useful sharing decision, such as an existing short circuit, can be expensive. The [thesis study](docs/vsdg-sequentialization.md) follows both effects through examples.

**Sonatina's hypothesis** is that retaining a feasible source realization and the means to refactor it can make better solutions affordable to find. Let a frontend supply one realization. Have the optimizer construct justified alternatives while retaining the original as a candidate. Compare their whole-program costs under target constraints. The [finite selector](Sonatina/Core/Choice.lean#L60) includes the original and proves minimality within the supplied pool. Whether retaining a factorization improves the pool under a fixed search budget is [an empirical question](ROADMAP.md#3-test-the-sequentialization-hypothesis).

## Contextual equivalence

A [test family](Sonatina/Core/Contextual.lean#L20) \(\Delta\) specifies the admitted ways to close a fragment and observe it. Two realizations agree when every test gives the same observation on both.

$$
d \simeq_\Delta e
\;:=\;
\prod_{t:\Delta.\mathrm{Test}}
  \big(\Delta.\mathrm{observe}(t,d)=\Delta.\mathrm{observe}(t,e)\big).
$$

### What the continuation can distinguish

With every input pair admitted, [the two commands agree](Sonatina/Checks/Hole.lean#L36) for a fixed continuation \(\kappa\) exactly when \(\kappa(x,y)=\kappa(y,x)\) for all \(x,y\). [Addition permits the swap](Sonatina/Checks/Hole.lean#L51). [First projection distinguishes it](Sonatina/Checks/Hole.lean#L45) on 0 and 7. If the [admission requires equal fields](Sonatina/Checks/Hole.lean#L67), even that projection permits it. The test family must come from the program's contract, independently of which transformation the compiler wants to apply.

For effectful languages the observation policy must account for visible state, public interactions, failure and divergence. An operation may have a required order relative to another without having a fixed instruction position. The [two-exit model](Sonatina/Checks/Contextual.lean#L20) shows how an early halt can expose a write that a later operation would otherwise erase. These effects still need a sequent interpretation.

## Factoring a realization

### Pulling observations back through a context

Given a command \(d\), a [factorization](Sonatina/Core/Hole.lean#L23) at a chosen context \(K\) supplies a filler \(x_0\) and a witness that \(K(x_0)=d\). In the [tensor example](Sonatina/Checks/Hole.lean#L24) the hole is the body of `split`. The surrounding cut fixes the producer, the split and the order of the two bound occurrences.

[`Tests.pull`](Sonatina/Core/Contextual.lean#L50) tests a replacement by plugging it into \(K\). At this boundary, the [sufficient](Sonatina/Core/Hole.lean#L36) and [necessary](Sonatina/Core/Hole.lean#L41) conditions coincide.

$$
x_0\simeq_{K^*\Delta}x \quad\Longleftrightarrow\quad d\simeq_\Delta K(x).
$$

The [verified refill rule](docs/architecture/verification.md#refilling-a-command) uses a supplied factorization. Discovering the factorization and computing a smaller sufficient condition from the continuation remain open. A pass can also [change the context and filler together](Sonatina/Core/Hole.lean#L31), provided it establishes agreement of the enclosing realizations.

### Dependent separation at the hole

There are two dependencies. The context can determine the type of filler. The obligation on the result can depend on the actual filler and the witness of composition. In [`PRSA.Conj`](Prelude/Separation.lean#L230), a context \(k:L(r)\), a split \(w:\mathrm{Sep}(r,s,t)\) and a filler \(x:U_k(s)\) form a decomposition of \(t\). For a requirement \(D\) on such decompositions, the [dependent separating implication](Prelude/Separation.lean#L243) at \(k\) is

$$
\prod_{s,t}\prod_{w:\mathrm{Sep}(r,s,t)}\prod_{x:U_k(s)}
D(t,\langle k,w,x\rangle).
$$

Lean checks [currying and uncurrying pointwise](Prelude/Separation.lean#L249). The proposed use in the IR is to derive the requirement on a particular subterm from its enclosing rules. The [one-interaction calculation](docs/notes/resource-polynomials.md) studies how a postcondition indexed by admission evidence can enter this implication. A split of syntactic occurrences alone cannot establish ownership of runtime memory.

## Open diagrams and their interpretation

**Proposed semantics.** Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=19), arXiv:2509.05462v2 (2026), §§3.2–3.3, describe wiring diagrams, nesting and an algebra of partial functions. The goal is to derive the diagram of a sequent from its formation.

At a cut the [occurrence injections](Sonatina/Binding.lean#L30) identify each child's free occurrences in the parent. [Reassociation preserves these injections](Sonatina/Binding.lean#L131). A graphical semantics must also account for the principal connection and the occurrences bound by `mu`, `muTilde` and `split`. It must explain how substitution corresponds to nesting and why interpreting the resulting diagram agrees with [execution](Sonatina/Sequent.lean#L166).

For a hole of interface \(P\), surrounding boxes \(R\) and outer interface \(Q\), compact closure gives
\(\mathcal C(R+P,Q)\cong\mathcal C(R,P^\vee+Q)\)
in \(\mathcal C=\mathrm{Int}(\mathrm{Poly}_\star)\) ([§2.2, eq. 15](https://arxiv.org/pdf/2509.05462v2#page=12)). This describes the wiring of an open context. The dependent implication above describes verification under compatible extensions. Relating the two constructions for the sequent rules is a proof obligation.

## Frontend and backend interfaces

A frontend must give source semantics, a representation of inputs and exits, and an initial realization with evidence of source agreement. An optimizer must justify each replacement under the admitted observations. A backend must map the selected term to target locations, control transfers and instructions, then establish the promised behavior under explicit target assumptions.

The [conditional example](docs/architecture/verification.md#conditional-return-example) exercises all three responsibilities on two literals. Its environment implements selection, and lowering enumerates the two possible flags. The resulting theorem covers the local opcode machine. The [production clients](CHARTER.md#first-application) require richer source and target interfaces.

### Intrinsically typed co-contextual bytecode

**Backend goal.** Two jumps may expect the same stack layout and still require different destinations. The assembler must recover the selected destination after layout. Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://doi.org/10.1145/3434303), POPL 2021, §§4–5 and 7, supply a method for tracking typed label obligations and resolving addresses from binding witnesses. Applying it to EVM bytecode requires an explicit lowering from the sequent's occurrence choices, together with stack, address and encoding proofs. A register target will have different location and calling conventions.
