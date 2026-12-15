# Sonatina project charter

Sonatina's goal is a **production compiler that other language teams can build on**. We are developing a general-purpose, verified optimizing compiler in Lean. Its first application is compiling real smart contract languages to the EVM. A language team should be able to use Sonatina without implementing its own optimizer, and a backend author should be able to add a target without redesigning the IR.

## Develop the theory and the compiler together

The [architecture](ARCHITECTURE.md) proposes a new intermediate language. Its mathematics must tell us what a compiler may construct, what it may change and what evidence justifies each change. Implementing those operations must in turn tell us whether the mathematics supports a practical compiler.

Consider a jump to one of two entries with identical types that return different values. The theory must distinguish the two bindings. The optimizer needs evidence to justify a redirect. The assembler needs an efficient way to recover the destination chosen for each layout. A test that swaps the destinations alone should expose the difference. [Binding and wiring](docs/architecture/binding.md) develops this obligation.

For each proposed construction, answer four questions.

1. **Who needs it?** Identify a compiler operation, its caller and the information the caller must retain. Explain how the operation will work across languages and targets.
2. **What makes it correct?** State the assumptions, the law and a case that would distinguish a broken implementation. Identify which obligations the compiler can discharge locally.
3. **What does it cost?** Describe the representation and algorithm. Account for construction, traversal, updates, memory use and verification. Distinguish evidence needed to generate code from evidence that can be erased.
4. **What would make us revise it?** Exercise the interface from a client. If an ordinary loop demands a termination proof merely to enter the IR, or a local rewrite forces reconstruction of the entire program, revisit the design.

Reserve [`Sonatina.Core`](Sonatina/Core.lean) for reusable operations on the compiler's main path. An experiment can supply a counterexample, a benchmark or a regression test. Retain its general construction only when it has an explicit role in that path. Keep the example itself outside Core.

## Keep compilation useful when search falls short

Our [research hypothesis](ARCHITECTURE.md#what-does-sequentialization-have-to-recover) is that retaining the frontend's realization and alternative factorizations can lead to better code under a fixed search budget. Measure the benefit against the cost of retaining and verifying them.

For supported programs, the compiler needs a correct baseline lowering and practical conventional optimizations even if that hypothesis fails. Once a feasible implementation is available, exhausting an optimization budget must leave a valid choice. Correctness cannot depend on finding an optimum.

## First application

Sonatina will implement both sides of its [compiler interfaces](ARCHITECTURE.md#frontend-and-backend-interfaces).

- **Stele** is EquiVM's small specification language. A Sonatina frontend for Stele will exercise the frontend API and let us use **EquiVM** as a development oracle for source behavior and refinement. **Fe** is a planned production language client.
- **EVM** is the first target. Sonatina's backend will choose instructions, lay out code and emit bytecode. **EVMLean** supplies the Lean specification of the machine against which we can develop and check that backend.

The [roadmap](ROADMAP.md) records milestones and evidence. [Source provenance](CITATIONS.md#pinned-lean-dependencies) identifies the reference implementations.
