# Sonatina compiler architecture

The [core design brief](CHARTER.md#core-design-brief) sets the direction. **Sonatina has one intermediate language.** Start with [the sequent rules](docs/architecture/sequents.md#judgments-and-rules) to see how to construct a term. Read [verification](docs/architecture/verification.md) to see what licenses a change to it. The [roadmap](ROADMAP.md) records what Lean checks and which obligations remain.

## From an IR term to a verified implementation

An IR program is a [`Command`](Sonatina/Sequent.lean) over a [`Sig`](Sonatina/Sequent.lean) of base types, pure generators and effectful generators. Its indices give the free inputs and alternative exits. A [`Model`](Sonatina/Sequent.lean) interprets the signature. Changing models leaves the syntax intact ([`LargeSharing.interpret`](Sonatina/Checks/Universes.lean)). Consider two commands that return a pair, with κ marking the output.

```text
⟨(x,y) | κ⟩             ⟨(y,x) | κ⟩
```

Both have judgment `Command L [A, A] [A ⊗ A]` for signature L. Gentzen order places inputs Γ before exits Δ in `Command L Γ Δ` and `Consumer L A Γ Δ`. The environment supplies the two inputs of type A. The [cover at the pair](docs/architecture/sequents.md#how-a-split-routes-occurrences) determines which occurrence supplies each field. The interpreter follows the cover to distribute the environment. Substitution follows it to distribute replacements. These decisions are available to an optimizer directly from the syntax.

Formation checks types, binding and exact input and exit supports. For a pure, acyclic command, [satisfaction](docs/architecture/sequents.md#what-does-a-pure-caller-verify) \(c \models S\) requires the specified result in every admitted environment. The [pure cut rule](docs/architecture/verification.md#verifying-a-pure-cut) composes a producer proof with a consumer obligation at the same cover as the term. For commands with requests, loops or stops, [`Command.Verify`](Sonatina/Sequent/Verify.lean) follows the syntax to establish a [dependent receipt for each finite run](docs/architecture/verification.md#verifying-loops-and-aborts) on a conforming machine. A [total derivation](docs/architecture/verification.md#what-does-a-finite-run-recover) also constructs the run from a decreasing measure at each loop. Inferring the required join contracts and loop invariants remains open.

A producer contains only data operations. A command can also issue an effect, bind an exit or [iterate a consumer](docs/architecture/sequents.md#how-does-a-loop-bind-its-back-edge). A cut splits its input environment between an initializer and the looping consumer. The body sees the same captured inputs every time. Its head exit carries the next state and its other exits leave the loop. [`Command.relIffFuel`](Sonatina/Sequent/Fuel.lean) relates finite runs to executable outcomes. Pure, acyclic commands admit direct evaluation. For acyclic commands with requests, [`Command.evalFold`](Sonatina/Sequent.lean) identifies evaluation with folding a free tree in the model’s relation.

The [runnable examples](README.md#run-the-proof-of-concept) start from sequent terms. [`Lower.compileTo`](Backend/Evm/Lower/Compile.lean) builds a typed fragment with a specified return convention. For the [EVM target](Backend/Evm/Driver.lean), [`Driver.Target.prepare`](Sonatina/Driver.lean) lowers and [assembles](Backend/Evm/Typed.lean) a source term, recording its code, size, peak stack and gas information. When comparing alternatives, [`Driver.Target.admit`](Sonatina/Driver.lean) connects the source equivalence proof to the assembled artifact. Only successful alternatives reach [`Candidate.choose`](Sonatina/Core/Choice.lean).

- **Arithmetic sharing.** [`Sharing.runSelected`](SonatinaExamples/Sharing.lean) covers four placements of shared arithmetic. For every cost function and calldata input, the winner returns the original command’s word within its own gas bound and leaves storage unchanged.
- **Private storage.** [`Storage.runSelected`](SonatinaExamples/Storage.lean) covers arbitrary certified pools under an [admission contract](docs/architecture/verification.md#when-may-the-evm-compiler-delete-the-first-store) and initial storage matching the caller’s heap. The compiler can eliminate a write when both stores target the same slot and an intervening read uses a different one. The proof connects the selected code to the returned word, updated storage, permissible accesses and the caller’s receipt.
- **Loop unrolling.** [`Triangle.runSelected`](SonatinaExamples/Triangle.lean) covers any certified pool and ranking. The selected code computes the guarded modular sum or reverts, with an empty set of allowed storage accesses.
- **Stateful rollback.** [`StorageLoop.runSelected`](SonatinaExamples/StorageLoop.lean) connects the [framed invariant](docs/architecture/verification.md#what-does-a-selected-storage-loop-certify) to the selected code’s actual return or revert. Permissions constrain the entire prefix, even when rollback hides the final state.
- **ERC-20 transfer.** [`Erc20.transferCorrect`](SonatinaExamples/Erc20.lean) covers dispatch, balance updates, self-transfer, the event and clean reverts. It assumes word-sized balances and [distinct storage slots for distinct participants](SonatinaExamples/Erc20/Compiler.lean). The hash function is a parameter of the target model.

## What does sequentialization have to recover?

Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf), University of Cambridge Computer Laboratory, UCAM-CL-TR-705 (2007), §§1.7–1.7.1, §5.3.1 n. 9 and ch. 8, describes a tradeoff. Leaving control order open can expose better schedules. Reconstructing a useful sharing decision, such as an existing short circuit, can be expensive. The [thesis study](docs/vsdg-sequentialization.md) follows both effects through examples.

**Sonatina's hypothesis** is that an optimizer can find better code within a fixed search budget by retaining the frontend's IR term and the choices it records about order and sharing. A rewrite can change those choices while keeping the original term available. The finite selector ([`Candidate.choose`](Sonatina/Core/Choice.lean)) includes the original and proves minimality within the supplied pool. The [bounded experiment](ROADMAP.md#3-test-the-sequentialization-hypothesis) measures whether keeping the original factorization improves the candidates the optimizer can find.

The calculus expresses two sharing choices directly. Cartesian co-de Bruijn binding uses [`Cover.both`](Sonatina/Binding.lean) to share a value between children. When a rewrite removes the last use of an input, [`Thin`](Sonatina/Binding.lean) embeds the smaller support in the original context. [`Command.join`](Sonatina/Sequent.lean) binds a shared continuation. The [join laws](docs/architecture/sequents.md#rewriting-joins) justify splitting a tail across case arms and reordering local bindings with explicit routing. The [Lawrence example](docs/architecture/sequents.md#recovering-shared-computations) composes those rules with a change in the placement of a shared computation. To [exchange effects](docs/architecture/sequents.md#which-effects-may-exchange-order), a client must also prove commutation in its chosen model. The [two-site EVM comparison](ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) measures the byte, gas and stack costs of each combination. Starting from one duplicated sequent, [`Sharing.alternatives`](SonatinaExamples/Sharing.lean) discovers the choices motivated by Lawrence’s Figure 5.6. Translation between sequents and the VSDG remains open.

## Contextual equivalence

A test family ([`Tests`](Sonatina/Core/Contextual.lean)) \(T\) specifies the admitted ways to close a fragment and observe it. Two terms are [`Equivalent`](Sonatina/Core/Contextual.lean) when every test relates their observations by the family’s equivalence relation. [`Tests.ofEq`](Sonatina/Core/Contextual.lean) compares results by equality. [`Tests.ofModel`](Sonatina/Sequent/Rel.lean) uses the model’s own relation. For a finite-run model, the test compares which outcomes are reachable at each initial state. A term with no finite result still has a well-defined observation.

$$
d \simeq_T e
\;:=\;
\prod_{t:T.\mathrm{Test}}
  T.\mathrm{Rel}\big(T.\mathrm{observe}(t,d),T.\mathrm{observe}(t,e)\big).
$$

An optimizer [`Candidate`](Sonatina/Core/Choice.lean) pairs a proposed replacement with evidence of this equivalence to the original. Satisfying the same specification can be weaker. Suppose the specification permits either ordering of the input pair. Both commands above satisfy it, yet a caller projecting the first field can tell them apart on distinct inputs.

### What the continuation can distinguish

With every input pair admitted, the two commands agree ([`exchange`](Sonatina/Checks/Hole.lean)) for a fixed observer \(f\) exactly when \(f(x,y)=f(y,x)\) for all \(x,y\). Addition permits the swap ([`swapped`](Sonatina/Checks/Hole.lean)). First projection distinguishes it ([`firstDistinguishes`](Sonatina/Checks/Hole.lean)) on the two distinct tags of `1 ⊕ 1`. If admission requires equal fields ([`equalInputs`](Sonatina/Checks/Hole.lean)), even that projection permits it. The test family must come from the program's contract, independently of which transformation the compiler wants to apply.

For effectful languages the observation policy must account for visible state, public interactions, failure and divergence. An operation may have a required order relative to another without having a fixed instruction position. In the [heap checks](docs/architecture/verification.md#private-writes), an early exit ([`Branch.bypass`](Sonatina/Checks/PrivateWrite.lean)) skips the handler that would overwrite a cell. That exit returns the current heap and exposes the first write. Unowned access traps without returning a heap.

## Factoring an IR term

### Pulling observations back through a context

Given a command \(d\), a factorization ([`Factor`](Sonatina/Core/Hole.lean)) at a chosen context \(K\) supplies a filler \(x_0\) and a witness that \(K(x_0)=d\). In the tensor example ([`plug`](Sonatina/Checks/Hole.lean)) the hole is the body of `splitBoth`. The surrounding cut fixes the producer, the cover and the order of the two bound occurrences.

[`Tests.pull`](Sonatina/Core/Contextual.lean) tests a replacement by plugging it into \(K\). After rewriting by [`Factor.rebuild`](Sonatina/Core/Hole.lean), agreement on those tests is definitionally the same proposition as agreement of the two complete commands. [`Factor.refill`](Sonatina/Core/Hole.lean) and [`Factor.necessary`](Sonatina/Core/Hole.lean) transport the proof in either direction.

$$
x_0\simeq_{K^*T}x \quad\Longleftrightarrow\quad d\simeq_T K(x).
$$

A [syntactic context](docs/architecture/sequents.md#rewriting-under-a-binder) supplies such a plug function from its frames. A model law valid for every input lifts through that context. [`Admissible`](Sonatina/Core/Contextual.lean) also allows a pass to supply its own inner tests if agreement at the chosen inner test implies agreement at the corresponding outer test for every pair of occupants.

The [verified refill rule](docs/architecture/verification.md#refilling-a-command) uses a supplied factorization. At a consumer the compiler can [derive obligations from its syntax](docs/architecture/verification.md#deriving-obligations-from-a-consumer). The [exchange pass](docs/architecture/verification.md#eliminating-a-nested-exchange) finds the tensor consumer under nested right arms and derives the condition for returning its input directly. A pass can also change the context and filler together ([`Factor.refactor`](Sonatina/Core/Hole.lean)), provided it establishes agreement of the two complete commands.

### Dependent separation at the hole

There are two dependencies. The context can determine the type of filler. The obligation on the result can depend on the actual filler and the witness of composition. In [`PRSA.Conj`](Prelude/Separation.lean), a context \(k:L(r)\), a split \(w:\mathrm{Sep}(r,s,t)\) and a filler \(x:U_k(s)\) form a decomposition of \(t\). For a requirement \(D\) on such decompositions, the dependent separating implication ([`DWand`](Prelude/Separation.lean)) at \(k\) is

$$
\prod_{s,t}\prod_{w:\mathrm{Sep}(r,s,t)}\prod_{x:U_k(s)}
D(t,\langle k,w,x\rangle).
$$

Currying ([`DWand.curry`](Prelude/Separation.lean)) fixes \(k\) and leaves a function of the compatible extension ([`DWand.At`](Prelude/Separation.lean)) \((w,x)\). Uncurrying applies this function to the remaining fields of the decomposition. Lean checks both round trips pointwise.

The ordinary conjunction ([`Star`](Prelude/Separation.lean)) applies when the filler predicate is independent of \(k\). The ordinary implication ([`Wand`](Prelude/Separation.lean)) applies when the required result type depends only on \(t\). These conditions are independent. At a [pure cut](docs/architecture/verification.md#verifying-a-pure-cut) the consumer judgment is fixed by the types, yet verification mentions the particular producer, cover and consumer.

The consumer and the cover determine [exactly what the producer must guarantee](docs/architecture/verification.md#what-must-a-replacement-producer-prove). Extending this construction to arbitrary holes requires following the enclosing rules through binders. For storage requests, a cover routes address values. The caller supplies a separate [split of the heap](docs/architecture/verification.md#what-does-a-caller-recover) to establish which cells the command may access.

## Open diagrams and their interpretation

**Proposed semantics.** Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=19), arXiv:2509.05462v2 (2026), §§3.2–3.3, describe wiring diagrams, nesting and an algebra of partial functions. The goal is to derive the diagram of a sequent from its formation.

At a cut the occurrence injections ([`Cover.fromLeft`](Sonatina/Binding.lean), [`Cover.fromRight`](Sonatina/Binding.lean)) identify each child’s inputs in the parent. [`LargeSharing.overlap`](Sonatina/Checks/Universes.lean) distinguishes the shared occurrence from its two neighbors of the same type. Reassociation preserves the three projected environments ([`Sep.splitAssoc`](Sonatina/Binding.lean)). A graphical semantics must account for the principal connection, the local exit bound by `join` and the inputs bound by `muTilde` and `split`. In `caseSum` each arm has its own support. A graphical account must explain how substitution corresponds to nesting and why interpreting the resulting diagram agrees with execution ([`Command.eval`](Sonatina/Sequent.lean)).

For a hole of interface \(P\), surrounding boxes \(R\) and outer interface \(Q\), compact closure gives
\(\mathcal C(R+P,Q)\cong\mathcal C(R,P^\vee+Q)\)
in \(\mathcal C=\mathrm{Int}(\mathrm{Poly}_\star)\) ([§2.2, eq. 15](https://arxiv.org/pdf/2509.05462v2#page=12)). This describes the wiring of an open context. The dependent implication above describes verification under compatible extensions. Relating the two constructions for the sequent rules is a proof obligation.

## Frontend and backend interfaces

A frontend must give source semantics, a representation of inputs and exits, and an initial IR term with evidence of source agreement. An optimizer must justify each replacement under the admitted observations. A backend must map the selected term to target locations, control transfers and instructions, then establish the promised behavior under explicit target assumptions.

### How do named locals become sequents?

[`Frontend.Scope.lookup`](Sonatina/Frontend.lean) checks the nearest binding and returns its typed occurrence. A type mismatch stops lookup even if an older binding would match. [`Frontend.Scope.setVar`](Sonatina/Frontend.lean) accepts a right side built in the old scope and extends the continuation with a fresh version. [`Builder.nearest`](Sonatina/Checks/Frontend.lean) and [`Builder.rebind`](Sonatina/Checks/Frontend.lean) check both decisions.

[`Frontend.TProd`](Sonatina/Frontend.lean), [`Frontend.TCons`](Sonatina/Frontend.lean) and [`Frontend.TCmd`](Sonatina/Frontend.lean) pair each sequent judgment with its support inside an ambient context. A [doubly thinned term](docs/architecture/sequents.md#how-does-a-join-bind-an-exit) tracks inputs and exits independently. [`Thin.coprod`](Sonatina/Binding.lean) computes the union by occurrence, so a repeated read shares one input. [`Frontend.bind`](Sonatina/Frontend.lean) chooses a binding or a drop. [`Frontend.letBind`](Sonatina/Frontend.lean) discards an unused pure initializer immediately. [`Frontend.splitPair`](Sonatina/Frontend.lean) chooses the appropriate projection, two-field binder or drop. This follows [McBride, *Everybody’s Got To Be Somewhere*, MSFP 2018, §§5–7](CITATIONS.md#sources-for-the-proposal).

[`Frontend.ifThenElse`](Sonatina/Frontend.lean) routes each arm’s updated frame to one join. [`Frontend.whileLoop`](Sonatina/Frontend.lean) carries the mutable frame around the back edge and captures read-only locals. The caller chooses the frame type and dialect. [`Universes.scopedRequest`](Sonatina/Checks/Universes.lean) checks a pure conversion feeding an effect with independent sort, operation and value levels.

[Stele](docs/architecture/verification.md#what-does-stele-elaboration-establish) chooses scalar representations, mapping indices, event effects and ABI rules in its own library. Its [contract tables](Frontend/Stele/Syntax.lean) resolve named references in both the initializer and runtime. [Tagged names](Frontend/Stele/Syntax.lean) separate local and immutable bindings. [`Table.calls`](Frontend/Stele/Table.lean) exposes verified scalar procedures by finite index to the [shared linker](docs/architecture/verification.md#how-do-internal-calls-return). The [shared builders](Sonatina/Frontend.lean) depend only on the sequent language. A client such as [the cross-target check](Backend/Checks/CrossTarget.lean) chooses the backend.

Three libraries connect compiler results to the [pinned semantics](CITATIONS.md#pinned-lean-dependencies). The default build excludes both oracles. The [checker](scripts/check_axioms.lean) replays the core first and each bridge in dependency order, rejecting cycles and unauthorized imports.

- [EvmBridge](EvmBridge.lean) relates target executions to Cancun frames. [`FullStateRel`](EvmBridge/FullStep.lean) tracks an executable prefix and a byte suffix, persistent and transient storage, balances and logs. It uses the [exact account representation](EvmBridge/Accounts.lean) by default, including absence of the executing account. A live [message session](docs/architecture/verification.md#automatic-scalar-certificates) tracks the current account snapshot and return buffer through calls and callbacks.
- [SteleBridge](SteleBridge.lean) imports that result, the compiled [Stele examples](SonatinaExamples/Stele.lean) and EquiVM’s source declarations. Its [runtime compiler](SteleBridge/Admission.lean) checks the dialect, arithmetic guards and emitted artifact. [`SteleBridge.elaborateABI_sound`](SteleBridge/Compiler.lean) connects finite observations to EquiVM’s big-step relation. For divergence, [`StateProgram.diverges`](Backend/Evm/Lower/Program.lean) supplies arbitrarily costly confined prefixes to the [Cancun gas proof](EvmBridge/Prefix.lean). Both paths meet in the [runtime refinement contract](docs/architecture/verification.md#which-stele-runtimes-refine-the-pinned-specifications).
- [SteleBridgeAuto](SteleBridgeAuto.lean) isolates deployment certificates and fixtures in the final replay worker. [`Creation.build`](SteleBridgeAuto/Constructor/Build.lean) compiles a constructor body and runtime from the same declarations. The [constructor linker](docs/architecture/verification.md#how-does-deployment-link-to-runtime-refinement) loads arguments after the runtime template and publishes that template with the [relocations](SteleBridge/Relocation.lean) supplied by the constructor’s final immutable bindings.

### What can two targets share?

[`Driver.Target`](Sonatina/Driver.lean) lowers, emits and measures. [`Driver.Artifact`](Sonatina/Driver.lean) ties the code and cached metrics to the same successful lowering. [`Driver.failedUnselectable`](Sonatina/Driver.lean) excludes failed artifacts from every certified pool. [`Backend.Compiler`](Sonatina/Backend/Compiler.lean) supplies the missing execution guarantee for each artifact, including its cost ceiling. Both [the EVM adapter](Backend/Evm/Driver.lean) and [the register compiler](Backend/Reg/Lower.lean) meet this contract.

[`TargetMachine`](Sonatina/Backend/Machine.lean) describes confined execution from a target entry and the observations retained on return or abort. [`Backend.Runtime`](Sonatina/Backend/Machine.lean) relates a heterogeneous interpretation of the source sorts and resources to the target world. [`Backend.Program`](Sonatina/Backend/Program.lean) takes an input decoder and an encoder for the selected exit of an arbitrary context. A program with no normal exit needs no return witness. The [verification contract](docs/architecture/verification.md#what-must-a-backend-prove) explains which evidence follows a rewrite to the selected code.

| Target choice | [EVM](Backend/Evm/Lower/Interface.lean) | [Register machine](Backend/Reg/Machine.lean) |
|---|---|---|
| Inputs and values | Calldata and stack words | Register file with tagged values |
| Internal return | Byte offset on the stack | Saved registers, destination and continuation |
| Cost | Gas with an optional static ceiling | Steps of a structured block execution |
| Normal observation | Bytes, storage and logs | Exit index, tagged value and storage |
| Abort | Revert bytes | Natural-number code |

The [cross-target check](Backend/Checks/CrossTarget.lean) shares one typed term and one list of certified edits. Stack occupancy, register allocation, program size and the decision to share code remain local to each target. The compiled [import checks](scripts/check_axioms.lean) separate the two target trees transitively. Only the independent comparison module needs both.

### How does a frontend combine operations?

A dialect supplies operation families over the frontend’s own base sorts. [`Sig.sum`](Sonatina/Dialects/Compose.lean) tags pure and effectful symbols while sharing the same types and supports. [`SigHom`](Sonatina/Dialects/Compose.lean) maps symbols at fixed input and output types. [`Producer.mapSig`](Sonatina/Dialects/Compose.lean), [`Consumer.mapSig`](Sonatina/Dialects/Compose.lean) and [`Command.mapSig`](Sonatina/Dialects/Compose.lean) retain every binding witness, including loop captures. [`Producer.eval_mapSig`](Sonatina/Dialects/Compose.lean) gives equality in any model with iteration. For a raw model, [`Command.eval_mapSig_of_congr`](Sonatina/Dialects/Compose.lean) takes an observation relation that respects resumption, effects and iteration. Every lawful Elgot model supplies these premises for [`Command.eval_mapSig`](Sonatina/Dialects/Compose.lean).

| Slice | Interpretation | EVM compiler |
|---|---|---|
| [`WordArith`](Sonatina/Dialects/WordArith.lean) | [`WordArith.ops`](Sonatina/Dialects/WordArith.lean) uses a numeric interpretation of one sort. Comparisons return a sum of units. | [`Lower.compileWord`](Backend/Evm/Dialects/WordArith.lean) |
| [`KVStorage`](Sonatina/Dialects/KVStorage.lean) | [`KVStorage.verified`](Sonatina/Dialects/KVStorage.lean) translates normalized operations on independently typed keys and values to the owned heap. | [`Lower.compileKV`](Backend/Evm/Dialects/KVStorage.lean) requires a fault distinct from clean reverts and can disable reads. |
| [`Abort`](Sonatina/Dialects/Abort.lean) | [`Abort.spec`](Sonatina/Dialects/Abort.lean) identifies the exact stop. There is no returning reply. | [`Lower.compileAbort`](Backend/Evm/Dialects/Abort.lean) requires empty revert data. |
| [`CallEnv`](Sonatina/Dialects/CallEnv.lean) | [`CallEnv.machineLocal`](Sonatina/Dialects/CallEnv.lean) requires reads to be stable under a frame. | [`Lower.compileCallEnv`](Backend/Evm/Dialects/CallEnv.lean) checks that refined states agree with the executing call. |

[`PureOp.sum`](Sonatina/Dialects/Compose.lean) combines pure interpretations. [`Sig.sumRequests`](Sonatina/Dialects/Compose.lean) moves the effect tag to the index of a container coproduct. [`Sig.sumMachine`](Sonatina/Dialects/Compose.lean), [`Sig.sumSpec`](Sonatina/Dialects/Compose.lean), [`Sig.sumEvidence`](Sonatina/Dialects/Compose.lean) and [`Sig.sumLocal`](Sonatina/Dialects/Compose.lean) use the same dispatch for [Aberlé’s shared runtime](docs/architecture/verification.md#how-do-providers-share-a-runtime). The runtime construction shares effect-symbol and contract universe levels across the two providers. The [syntax embeddings](Sonatina/Checks/Universes.lean) permit independent symbol levels.

[`Lower.PureCompiler.sum`](Backend/Evm/Dialects/Compose.lean) combines primitive compilers. [`Lower.EffectCompiler.sum`](Backend/Evm/Dialects/Compose.lean) gives each compiler the [`Runtime.restrict`](Sonatina/Backend/Machine.lean) projection of the composite runtime to its requests. This keeps one world relation, access policy and definition of clean rollback. The [heterogeneous check](Sonatina/Checks/Dialects.lean) uses Boolean keys, natural-number words and bounded amounts. The current EVM [layout](Backend/Evm/Lower/Layout.lean) still represents every base slot by a word.

### What does the EVM backend supply?

The [`Lower.Input`](Backend/Evm/Lower/Interface.lean) contract connects calldata to the command’s free inputs. [`Lower.wordFlag`](Backend/Evm/Lower/Pure.lean) supplies one word and one Boolean to the sharing example. [`Storage.loader_read`](SonatinaExamples/Storage/Compiler.lean) proves that loading only the address occurrences retained after a rewrite agrees with projecting the full input environment. At the other boundary, [`Lower.encodeReturns`](Backend/Evm/Lower/Interface.lean) selects the encoder of the exit taken. Stele uses [separate unit and word exits](SonatinaExamples/Stele/Link.lean) and an [open constructor exit](SonatinaExamples/Stele/Constructor.lean) to the publisher. [`Lower.compileRel`](Backend/Evm/Lower/Compile.lean) returns one big-endian word and [`Lower.compileUnit`](Backend/Evm/Lower/Compile.lean) ends with `STOP` and empty data.

[`Lower.Runtime`](Backend/Evm/Lower/Interface.lean) relates source resources to calldata and the EVM world of memory, persistent and transient storage, and logs. The [`Lower.Returns`](Backend/Evm/Lower/Interface.lean) contract lets an instruction sequence rely on the precondition of its particular request. [`Lower.StateProgram`](Backend/Evm/Lower/Program.lean) combines source verification, a finite run and successful assembly to justify the target outcome. The [Cancun bridge](docs/architecture/verification.md#which-encoded-programs-refine-a-cancun-frame) carries confined terminating executions through serialization to EVMLean for all emitted instructions. The [production clients](CHARTER.md#first-application) still need source translation and proofs that their entry environments meet the bridge assumptions.

### Intrinsically typed co-contextual bytecode

Two jumps may expect the same stack layout and still require different destinations. The assembler must recover the selected destination after layout. Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://doi.org/10.1145/3434303), POPL 2021, §§4–5 and 7, supply a method for tracking typed label obligations and resolving addresses from binding witnesses. Sonatina instantiates the [interface algebra](Sonatina/Binding/Label.lean) with entry heights. Export composition uses disjoint [`Split`](Sonatina/Binding.lean) witnesses up to permutation. Import composition allows overlapping covers so two references can share a destination. A register target could use register layouts instead.

On EVM, [`Exits.ports`](Backend/Evm/Lower/Exits.lean) orders local jump labels before shared routine entries. Each block selects the ports it uses by occurrence. [`Block.attach`](Backend/Evm/Lower/Attach.lean) appends each selected routine once, even when two sites have different stack depths. [`Fragment.shift`](Backend/Evm/Typed.lean) accounts for the caller’s retained words without changing the bytes. The [call proof](docs/architecture/verification.md#how-do-internal-calls-return) covers ordinary return, rollback and the first forbidden access.

A [permutation](Sonatina/Binding/Bag.lean) selects one remaining source occurrence per output. [`Perm.trans`](Sonatina/Binding/Bag.lean) composes those selections directly. [`Perm.applyInv`](Sonatina/Binding/Bag.lean) routes in reverse without constructing an inverse permutation. The two permutations in [`LabelIntf.Eqv`](Sonatina/Binding/Label.lean) reorder exports and imports independently. [`Labels.swapPublic`](Sonatina/Checks/Universes.lean) checks the addresses after exchanging two exports with the same stack type. [`LabelIntf.prsa`](Sonatina/Binding/Label.lean) uses [cross-splitting](Sonatina/Binding/Cross.lean) to regroup a composition. The outer export vector and all three child import vectors stay equal ([`Comp.exportsAssoc`](Sonatina/Binding/Label.lean), [`Comp.importsAssoc`](Sonatina/Binding/Label.lean)). [`assemble_seqAssoc`](Backend/Evm/Typed.lean) lifts this result to exact assembly, including rejection.

The [sequent compiler](docs/architecture/verification.md#lowering-pure-sequents-to-typed-bytecode) converts input occurrences into stack operations and exit occurrences into label references. [`Lower.enc`](Backend/Evm/Lower/Layout.lean) concatenates tuple components and puts a tag and any padding before a sum’s payload. Each type has a fixed word count ([`Lower.width`](Backend/Evm/Lower/Layout.lean)) and [`Lower.encInj`](Backend/Evm/Lower/Layout.lean) proves that its encoding distinguishes values.

The [lowering traversal](Backend/Evm/Lower/Compile.lean) uses the same [exit descriptors](Backend/Evm/Lower/Exits.lean) for compact stacks, mixed placement and fully spilled values. A case contracts common label references and a join binds one exit to a handler. An [open loop](docs/architecture/sequents.md#how-does-a-loop-bind-its-back-edge) keeps its captures beneath the changing state. [`Lower.transfer`](Backend/Evm/Lower/Transfer.lean) releases the difference between the physical stack height and the target height beneath the payload. The placement proof connects these choices to instruction indices in the emitted program. The [storage path](docs/architecture/verification.md#from-storage-requests-to-evm-execution) uses the same traversal. It threads resource and storage changes through each request and checks the selected program’s accesses against the caller’s frame.
