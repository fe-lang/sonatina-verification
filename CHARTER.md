# Sonatina project charter

Sonatina is a general-purpose, verified optimizing compiler under development in Lean. The goal is **production infrastructure for language and backend authors**, with smart contract compilation to the EVM as its first application.

## Core design brief

**Develop an intrinsically typed sequent calculus for Sonatina, expressed directly in dependent separation logic.** Contexts account for the open ports of a computation. The input context records exactly the values a term uses. Several subterms can share one occurrence. Consumers and commands also have an additive context of alternative exits. The witnesses used to compose terms record which occurrences are connected. An interpreter, optimizer or graphical analysis must be able to recover those decisions from the term.

The [source guide](CITATIONS.md#sources-for-the-proposal) identifies eight primary works behind these seven design choices.

- **Rouvoet supplies the method for defining syntax.** Syntactic categories are predicates over contexts. Constructors are typing rules expressed with the connectives of separation logic. Proof-relevant composition witnesses carry binding information. See the [dissertation](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), §§4.2–4.5, especially p. 82, and Fig. 4.8 on p. 96. Rouvoet, Krebbers and Visser apply the same method to [nameless bytecode labels](https://doi.org/10.1145/3434303), §§3–5.
- **McBride supplies the account of support.** Covers record shared occurrences. Thinnings embed the inputs a term uses into a larger context. See [§§5–6](https://arxiv.org/pdf/1807.04085v1#page=6).
- **Aberlé supplies dependent specifications.** A postcondition can depend on the evidence that admitted a particular input. Our aim is to integrate her polynomial account into the same logic that forms terms, so that verification composes with the computation. See [§§5.1–5.2](https://arxiv.org/pdf/2604.01303v1#page=7).
- **Kondyrev and Spivak supply the proposed graphical interpretation.** Use \(\mathrm{Int}(\mathrm{Poly}_\star)\) to explain the wiring denoted by a sequent and how diagrams compose. We must prove that this interpretation agrees with execution and substitution. See [§§3.2–3.3](https://arxiv.org/pdf/2509.05462v2#page=19).
- **Schuster et al. inspire the sequent calculus.** Producers offer values, consumers receive them, and a cut brings the two together in a command. See [§2.1, Figs. 1–2](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6).
- **Ghalayini and Krishnaswami supply the iteration laws.** A finite execution can finish or abort, while a divergent loop has no finite outcome. See [§§5–6](https://arxiv.org/pdf/2411.09347v2#page=35) and [Sonatina’s models](docs/architecture/sequents.md#execution-and-verification).
- **Lawrence supplies the compiler problem.** Normalization can expose alternatives while making useful choices about sharing and order expensive to recover. Can we keep the frontend's initial IR term available while searching for cheaper implementations within a fixed budget? See the [sequentialization study](docs/vsdg-sequentialization.md), especially [§5.3.1, footnote 9](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=103) and [ch. 8](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=162) of the thesis report.

## Develop the theory and the compiler together

Sonatina has one [IR syntax](docs/architecture/sequents.md), defined in [`Sonatina.Sequent`](Sonatina/Sequent.lean) (beginning with [`Producer`](Sonatina/Sequent.lean)). Extend its judgments directly. **Before committing to a representation**, explain the type former and its indices, derive the constructors as rules in the logic, and show what each witness computes during execution and substitution. Then use a Lean implementation and a compiler client to test the derivation.

For example, two occurrences of the same type can supply different operands. [Exchange their routing](docs/architecture/sequents.md#how-a-split-routes-occurrences) and a continuation that projects the first field can tell the difference. A continuation that adds the two field labels ([`swapped`](Sonatina/Checks/Hole.lean)) accepts either order. This one case tests whether the syntax remembers the choice and whether the logic can justify changing it.

For each proposed construction, answer four questions.

1. **Who needs it?** Identify a compiler operation, its caller and the information the caller must retain. Explain how the operation will work across languages and targets.
2. **What makes it correct?** State the assumptions, the law and a case that would distinguish a broken implementation. Identify which obligations the compiler can discharge locally.
3. **What does it cost?** Describe the representation and algorithm. Account for construction, traversal, updates, memory use and verification. Distinguish evidence needed to generate code from evidence that can be erased.
4. **What would make us revise it?** Exercise the interface from a client. If an ordinary loop demands a termination proof merely to enter the IR, or a local rewrite forces reconstruction of the entire program, revisit the design.

Reserve [`Sonatina.Core`](Sonatina/Core.lean) for reusable operations on the compiler's main path. An experiment can supply a counterexample, a benchmark or a regression test. Retain its general construction only when it has an explicit role in that path. Keep the example itself outside Core.

## Keep compilation useful when search falls short

Our [research hypothesis](ARCHITECTURE.md#what-does-sequentialization-have-to-recover) is that retaining the frontend's IR term and alternative [factorizations](ARCHITECTURE.md#factoring-an-ir-term) can lead to better code under a fixed search budget. Measure the benefit against the cost of retaining and verifying them.

For supported programs, the compiler needs a correct baseline lowering and practical conventional optimizations even if that hypothesis fails. Once a feasible implementation is available, exhausting an optimization budget must leave a valid choice. Correctness cannot depend on finding an optimum.

## First application

Sonatina will implement both sides of its [compiler interfaces](ARCHITECTURE.md#frontend-and-backend-interfaces).

- **Stele** is EquiVM's small specification language. A Sonatina frontend for Stele will exercise the frontend API and let us use **EquiVM** as a development oracle for source behavior and refinement. **Fe** is a planned production language client.
- **EVM** is the first target. Sonatina's backend will choose instructions, lay out code and emit bytecode. **EVMLean** supplies the Lean specification of the machine against which we can develop and check that backend.

The [roadmap](ROADMAP.md) records milestones and evidence. [Source provenance](CITATIONS.md#pinned-lean-dependencies) identifies the reference implementations.
